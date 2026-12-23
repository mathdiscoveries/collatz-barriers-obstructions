/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers.Defs
public import CollatzBarriers.RecordOffsets
public import CollatzBarriers.TailCutoff
public import CollatzBarriers.Thm1Transport

import CollatzBarriers.OriginalReductions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1 End-to-End Reductions (Parts 1(a), 1(b), and 1(c))

Pure-kernel Lean 4 formalization of the complete original reductions in Paper 4, Theorem 1
(*Uniform First-Landing Transport on `T_10`*):

1. `thm1a_end_to_end_finite_scale_bound`: finite-scale bound for residue-class affine maps `T x = (a x * x + c x) / b`
   with `b ∣ L`, `L`-periodic `a`, `c`, nonzero multipliers `a x` coprime to `b` that factor over fixed bases `P s ≥ 2`,
   and a positive spectral test vector `M_t v ≤ R v` (`e^{t λ} R ≤ b^{-σ}`); all hypotheses are listed in claim C69 of
   `fidelity.json`. Proves `L b^ℓ`-periodicity, matrix-moment decay, affine record offsets and record-fiber cardinality
   for integers `|m| ≥ 2 H_λ + 2`, and all-`Y ≥ 1` exceptional bounds.
2. `thm1b_complete_conditional_transport`: conditional transport under all hypotheses of Theorem 1(a) above (including
   `b ∣ L` and nonzero multipliers coprime to `b`) and one-sided `(T)`, composing Theorem 1(a) with the signed scale
   tower, deriving both `hFinShell` and `hBaseS` over signed smooth supports `u^α ≤ |n| ≤ u^{α^2}` with no `hYZ` size
   guard, for all real `X, Y ≥ 1`.
3. `thm1c_decimal_polylog_trajectory_and_clock`: for decimal `T_10`, under the assumed maximal-Azuma bound `hAzuma` and the parameter conditions
   in its docstring, for all large natural `X` and `N = log X`: (i) an earliest minimizer `1 ≤ i* ≤ ⌊log_2 m⌋` with
   `log(T_10^[i*] m) ≤ (1 - c_0) log m` for each `m ≥ N^F` whose `S10` path obeys the deviation bound; (ii) outside a counted exceptional set of
   starts `n ∈ [X, 2X)`, first passage `τ` to `≤ N^B` with trajectory law `|log(T_10^[j] n) - (log n + μ j)| ≤ C_traj √(N log N)` for `j ≤ τ`
   and clock `|τ - (1 / |μ|) log n| ≤ C_clk √(N log N)`. Proof steps, not conclusions: the split at the first exceptional record above or below
   `N^F` and the exponent box on the first failure, whose `(2 W + 1)^3` count is part of `decimal_polylog_window_and_prime_fiber_reduction`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace CollatzBarriers

/-! ## 1. Theorem 1(a): Periodicity, Matrix-Moment Induction, and Signed Finite-Scale Bound -/

private theorem affine_step_mod_congr
    {T a c : ℤ → ℤ} {b L : ℕ} (hb : 2 ≤ b) (hL : 1 ≤ L)
    (ha_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y)
    (hc_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y)
    (hT_aff : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x)
    (k : ℕ) {m1 m2 : ℤ} (hmod : m1 % ((L * b ^ (k + 1) : ℕ) : ℤ) = m2 % ((L * b ^ (k + 1) : ℕ) : ℤ)) :
    m1 % (L : ℤ) = m2 % (L : ℤ) ∧
    T m1 % ((L * b ^ k : ℕ) : ℤ) = T m2 % ((L * b ^ k : ℕ) : ℤ) := by
  have hsub_dvd : ((L * b ^ (k + 1) : ℕ) : ℤ) ∣ (m1 - m2) :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
  have hL_dvd : (L : ℤ) ∣ ((L * b ^ (k + 1) : ℕ) : ℤ) := by
    refine ⟨((b ^ (k + 1) : ℕ) : ℤ), by push_cast; ring⟩
  have hmodL : m1 % (L : ℤ) = m2 % (L : ℤ) :=
    Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd (dvd_trans hL_dvd hsub_dvd))
  refine ⟨hmodL, ?_⟩
  have ha_eq : a m1 = a m2 := ha_per m1 m2 hmodL
  have hc_eq : c m1 = c m2 := hc_per m1 m2 hmodL
  rcases hsub_dvd with ⟨q, hq⟩
  have hdiff : (T m1 - T m2) * (b : ℤ) = (a m1 * q * ((L * b ^ k : ℕ) : ℤ)) * (b : ℤ) := by
    have h1 := hT_aff m1
    have h2 := hT_aff m2
    have hpow : ((L * b ^ (k + 1) : ℕ) : ℤ) = ((L * b ^ k : ℕ) : ℤ) * (b : ℤ) := by
      rw [pow_succ]; push_cast; ring
    rw [ha_eq, hc_eq] at h1
    have hm12 : m1 - m2 = ((L * b ^ k : ℕ) : ℤ) * (b : ℤ) * q := by rw [← hpow]; exact hq
    calc (T m1 - T m2) * (b : ℤ) = T m1 * (b : ℤ) - T m2 * (b : ℤ) := by ring
      _ = a m2 * (m1 - m2) := by linarith
      _ = a m1 * (((L * b ^ k : ℕ) : ℤ) * (b : ℤ) * q) := by rw [ha_eq, hm12]
      _ = (a m1 * q * ((L * b ^ k : ℕ) : ℤ)) * (b : ℤ) := by ring
  have hb_ne : (b : ℤ) ≠ 0 := by omega
  have hTdvd : ((L * b ^ k : ℕ) : ℤ) ∣ (T m1 - T m2) :=
    ⟨a m1 * q, by
      have := mul_right_cancel₀ hb_ne hdiff
      linarith⟩
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hTdvd)

private theorem affine_iter_periodicity
    {T a c : ℤ → ℤ} {b L : ℕ} (hb : 2 ≤ b) (hL : 1 ≤ L)
    (ha_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y)
    (hc_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y)
    (hT_aff : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x) :
    ∀ (ℓ : ℕ) (m1 m2 : ℤ),
      m1 % ((L * b ^ ℓ : ℕ) : ℤ) = m2 % ((L * b ^ ℓ : ℕ) : ℤ) →
      T^[ℓ] m1 % (L : ℤ) = T^[ℓ] m2 % (L : ℤ) ∧
      ∀ i < ℓ, a (T^[i] m1) = a (T^[i] m2) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro m1 m2 hmod
    simp only [pow_zero, mul_one, Function.iterate_zero_apply] at hmod ⊢
    exact ⟨hmod, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | succ ℓ ih =>
    intro m1 m2 hmod
    obtain ⟨hmodL, hTmod⟩ := affine_step_mod_congr hb hL ha_per hc_per hT_aff ℓ hmod
    obtain ⟨hiterL, hstep⟩ := ih (T m1) (T m2) hTmod
    refine ⟨by simpa only [Function.iterate_succ_apply] using hiterL, fun i hi => ?_⟩
    cases i with
    | zero => simpa only [Function.iterate_zero_apply] using ha_per m1 m2 hmodL
    | succ i' =>
      simp only [Function.iterate_succ_apply]
      exact hstep i' (by omega)

private theorem affine_matrix_moment_bound
    (T a c : ℤ → ℤ) {b L : ℕ} (hb : 2 ≤ b) (hL : 1 ≤ L)
    (ha_ne : ∀ x : ℤ, a x ≠ 0) (ha_cop : ∀ x : ℤ, Nat.gcd (a x).natAbs b = 1)
    (ha_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y)
    (hc_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y)
    (hT_aff : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x)
    {t R vmin vmax : ℝ} (hR : 0 < R) (hvmin : 0 < vmin) (hvmax : vmin ≤ vmax)
    (v : Fin L → ℝ) (hv_bd : ∀ q : Fin L, vmin ≤ v q ∧ v q ≤ vmax)
    (hMv : ∀ q : Fin L, ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
      ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        v ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩ ≤ R * v q) :
    ∀ ℓ : ℕ,
      let S : ℤ → ℕ → ℝ := fun n j => ∑ i ∈ Finset.range j, Real.log (|(a (T^[i] n) : ℝ)| / (b : ℝ))
      ((1 : ℝ) / ((L * b ^ ℓ : ℕ) : ℝ)) * ∑ x : Fin (L * b ^ ℓ), Real.exp (t * S (x.val : ℤ) ℓ) ≤
        (vmax / vmin) * R ^ ℓ := by
  have hL_pos : 0 < L := by omega
  have hb_pos : 0 < b := by omega
  have hb_r_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hL_r_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL_pos
  let S : ℤ → ℕ → ℝ := fun n j => ∑ i ∈ Finset.range j, Real.log (|(a (T^[i] n) : ℝ)| / (b : ℝ))
  let modL : ℤ → Fin L := fun x => ⟨(x % (L : ℤ)).toNat % L, Nat.mod_lt _ hL_pos⟩
  have hmodL_val : ∀ x : ℤ, ((modL x).val : ℤ) = x % (L : ℤ) := by
    intro x
    have hnn : 0 ≤ x % (L : ℤ) := Int.emod_nonneg x (by omega)
    have hlt : x % (L : ℤ) < (L : ℤ) := Int.emod_lt_of_pos x (by omega)
    have hto_lt : (x % (L : ℤ)).toNat < L := by omega
    dsimp only [modL]
    rw [Nat.mod_eq_of_lt hto_lt, Int.toNat_of_nonneg hnn]
  have hS_per : ∀ (ℓ : ℕ) (m1 m2 : ℤ),
      m1 % ((L * b ^ ℓ : ℕ) : ℤ) = m2 % ((L * b ^ ℓ : ℕ) : ℤ) →
      S m1 ℓ = S m2 ℓ ∧ modL (T^[ℓ] m1) = modL (T^[ℓ] m2) := by
    intro ℓ m1 m2 hmod
    obtain ⟨hT, ha⟩ := affine_iter_periodicity hb hL ha_per hc_per hT_aff ℓ m1 m2 hmod
    constructor
    · dsimp only [S]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [ha i (Finset.mem_range.mp hi)]
    · apply Fin.ext
      have h1 := hmodL_val (T^[ℓ] m1)
      have h2 := hmodL_val (T^[ℓ] m2)
      omega
  have hS_succ : ∀ (m : ℤ) (ℓ : ℕ),
      Real.exp (t * S m (ℓ + 1)) =
        (|(a m : ℝ)| / (b : ℝ)) ^ t * Real.exp (t * S (T m) ℓ) := by
    intro m ℓ
    have hsum : S m (ℓ + 1) = Real.log (|(a m : ℝ)| / (b : ℝ)) + S (T m) ℓ := by
      dsimp only [S]
      rw [Finset.sum_range_succ']
      simp only [Function.iterate_zero_apply, Function.iterate_succ_apply, add_comm]
    have ha_pos : (0 : ℝ) < |(a m : ℝ)| / (b : ℝ) :=
      div_pos (abs_pos.mpr (by exact_mod_cast ha_ne m)) hb_r_pos
    rw [hsum, mul_add, Real.exp_add, mul_comm t (Real.log _), ← Real.rpow_def_of_pos ha_pos]
  let F : ℕ → Fin L → ℝ := fun ℓ q =>
    ((1 : ℝ) / ((b ^ ℓ : ℕ) : ℝ)) *
      ∑ y : Fin (b ^ ℓ),
        Real.exp (t * S ((q.val : ℤ) + (y.val : ℤ) * (L : ℤ)) ℓ) *
          v (modL (T^[ℓ] ((q.val : ℤ) + (y.val : ℤ) * (L : ℤ))))
  have hF_le : ∀ (ℓ : ℕ) (q : Fin L), F ℓ q ≤ R ^ ℓ * v q := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro q
      dsimp only [F, S]
      simp only [pow_zero, Nat.cast_one, div_one, one_mul, Finset.sum_range_zero, mul_zero,
        Real.exp_zero, Function.iterate_zero_apply]
      have h0uniq : ∀ y : Fin (b ^ 0), y = ⟨0, by simp⟩ := fun y =>
        Fin.ext (by have h : y.val < b ^ 0 := y.isLt; have h1 : b ^ 0 = 1 := pow_zero b; omega)
      rw [Fintype.sum_eq_single ⟨0, by simp⟩ (fun y hy => absurd (h0uniq y) hy)]
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
      have hq : modL (q.val : ℤ) = q := by
        apply Fin.ext
        have h1 := hmodL_val (q.val : ℤ)
        have h2 : (q.val : ℤ) % (L : ℤ) = (q.val : ℤ) :=
          Int.emod_eq_of_lt (by positivity) (by exact_mod_cast q.isLt)
        omega
      rw [hq]
    | succ ℓ ih =>
      intro q
      have hbl_pos : 0 < b ^ ℓ := Nat.pow_pos hb_pos
      have hbl_r_pos : (0 : ℝ) < ((b ^ ℓ : ℕ) : ℝ) := by exact_mod_cast hbl_pos
      let eSplit : Fin b × Fin (b ^ ℓ) ≃ Fin (b ^ (ℓ + 1)) :=
        { toFun := fun p => ⟨p.1.val + b * p.2.val, by
            rw [pow_succ']
            have h1 := p.1.isLt
            have h2 := p.2.isLt
            nlinarith⟩
          invFun := fun y => (⟨y.val % b, Nat.mod_lt _ hb_pos⟩,
            ⟨y.val / b, by
              have hy : y.val < b * b ^ ℓ := by rw [← pow_succ']; exact y.isLt
              exact Nat.div_lt_of_lt_mul hy⟩)
          left_inv := fun p => by
            ext
            · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt]
            · simp only [Nat.add_mul_div_left _ _ hb_pos, Nat.div_eq_of_lt p.1.isLt, zero_add]
          right_inv := fun y => by
            ext; dsimp only; exact Nat.mod_add_div y.val b }
      have hF_step : F (ℓ + 1) q =
          ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
            ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
              F ℓ (modL (T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)))) := by
        dsimp only [F]
        rw [← Equiv.sum_comp eSplit, Fintype.sum_prod_type]
        have hpow_div : ((1 : ℝ) / ((b ^ (ℓ + 1) : ℕ) : ℝ)) =
            ((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / ((b ^ ℓ : ℕ) : ℝ)) := by
          rw [pow_succ']; push_cast; ring
        rw [hpow_div, mul_assoc, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        let m0 : ℤ := (q.val : ℤ) + (k.val : ℤ) * (L : ℤ)
        let q' : Fin L := modL (T m0)
        let d : ℤ := T m0 / (L : ℤ)
        have hTm0_eq : T m0 = (q'.val : ℤ) + d * (L : ℤ) := by
          have h1 := hmodL_val (T m0)
          have h2 := Int.emod_add_mul_ediv (T m0) (L : ℤ)
          dsimp only [q', d]; linarith
        have ha_m0 : a m0 = a (q.val : ℤ) := ha_per m0 (q.val : ℤ) (by
          dsimp only [m0]; rw [Int.add_mul_emod_self_right])
        have hc_m0 : c m0 = c (q.val : ℤ) := hc_per m0 (q.val : ℤ) (by
          dsimp only [m0]; rw [Int.add_mul_emod_self_right])
        have hbl_z_pos : (0 : ℤ) < ((b ^ ℓ : ℕ) : ℤ) := by exact_mod_cast hbl_pos
        let perm : Fin (b ^ ℓ) → Fin (b ^ ℓ) := fun z =>
          ⟨((d + a (q.val : ℤ) * (z.val : ℤ)) % ((b ^ ℓ : ℕ) : ℤ)).toNat, by
            have hnn := Int.emod_nonneg (d + a (q.val : ℤ) * (z.val : ℤ)) hbl_z_pos.ne'
            have hlt := Int.emod_lt_of_pos (d + a (q.val : ℤ) * (z.val : ℤ)) hbl_z_pos
            omega⟩
        have hperm_val : ∀ z : Fin (b ^ ℓ),
            ((perm z).val : ℤ) = (d + a (q.val : ℤ) * (z.val : ℤ)) % ((b ^ ℓ : ℕ) : ℤ) := fun z =>
          Int.toNat_of_nonneg (Int.emod_nonneg _ hbl_z_pos.ne')
        have hperm_bij : Function.Bijective perm := by
          rw [← Finite.injective_iff_bijective]
          intro z1 z2 heq
          have hmod_z : (d + a (q.val : ℤ) * (z1.val : ℤ)) % ((b ^ ℓ : ℕ) : ℤ) =
              (d + a (q.val : ℤ) * (z2.val : ℤ)) % ((b ^ ℓ : ℕ) : ℤ) := by
            rw [← hperm_val z1, ← hperm_val z2, heq]
          have hdvd_z : ((b ^ ℓ : ℕ) : ℤ) ∣ a (q.val : ℤ) * ((z1.val : ℤ) - (z2.val : ℤ)) := by
            have h1 := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod_z)
            have h2 : d + a (q.val : ℤ) * (z1.val : ℤ) - (d + a (q.val : ℤ) * (z2.val : ℤ)) =
                a (q.val : ℤ) * ((z1.val : ℤ) - (z2.val : ℤ)) := by ring
            rwa [h2] at h1
          have hdvd_nat : b ^ ℓ ∣ (a (q.val : ℤ)).natAbs * ((z1.val : ℤ) - (z2.val : ℤ)).natAbs := by
            rw [← Int.natAbs_mul]
            exact Int.ofNat_dvd_left.mp hdvd_z
          have hcop : Nat.Coprime (b ^ ℓ) (a (q.val : ℤ)).natAbs :=
            (Nat.Coprime.pow_right ℓ (ha_cop (q.val : ℤ))).symm
          have hdvd_diff : b ^ ℓ ∣ ((z1.val : ℤ) - (z2.val : ℤ)).natAbs :=
            hcop.dvd_of_dvd_mul_left hdvd_nat
          have hlt_diff : ((z1.val : ℤ) - (z2.val : ℤ)).natAbs < b ^ ℓ := by
            have hz1 := z1.isLt; have hz2 := z2.isLt; omega
          have hzero : ((z1.val : ℤ) - (z2.val : ℤ)).natAbs = 0 :=
            Nat.eq_zero_of_dvd_of_lt hdvd_diff hlt_diff
          apply Fin.ext; omega
        have hterm : ∀ z : Fin (b ^ ℓ),
            Real.exp (t * S ((q.val : ℤ) + ((eSplit (k, z)).val : ℤ) * (L : ℤ)) (ℓ + 1)) *
              v (modL (T^[ℓ + 1] ((q.val : ℤ) + ((eSplit (k, z)).val : ℤ) * (L : ℤ)))) =
            ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
              (Real.exp (t * S ((q'.val : ℤ) + ((perm z).val : ℤ) * (L : ℤ)) ℓ) *
                v (modL (T^[ℓ] ((q'.val : ℤ) + ((perm z).val : ℤ) * (L : ℤ))))) := by
          intro z
          set m : ℤ := (q.val : ℤ) + ((eSplit (k, z)).val : ℤ) * (L : ℤ)
          have hm_eq : m = m0 + (z.val : ℤ) * (L : ℤ) * (b : ℤ) := by
            have he : ((eSplit (k, z)).val : ℤ) = (k.val : ℤ) + (b : ℤ) * (z.val : ℤ) := by
              change ((k.val + b * z.val : ℕ) : ℤ) = _; push_cast; ring
            dsimp only [m, m0]; rw [he]; ring
          have hm_modL : m % (L : ℤ) = (q.val : ℤ) % (L : ℤ) := by
            dsimp only [m]; rw [Int.add_mul_emod_self_right]
          have ha_m : a m = a (q.val : ℤ) := ha_per m (q.val : ℤ) hm_modL
          have hc_m : c m = c (q.val : ℤ) := hc_per m (q.val : ℤ) hm_modL
          have hTm_eq : T m = T m0 + a (q.val : ℤ) * (z.val : ℤ) * (L : ℤ) := by
            have hb_ne : (b : ℤ) ≠ 0 := by omega
            apply mul_right_cancel₀ hb_ne
            calc T m * (b : ℤ) = a m * m + c m := hT_aff m
              _ = a (q.val : ℤ) * (m0 + (z.val : ℤ) * (L : ℤ) * (b : ℤ)) + c (q.val : ℤ) := by
                  rw [ha_m, hc_m, hm_eq]
              _ = (a m0 * m0 + c m0) + a (q.val : ℤ) * (z.val : ℤ) * (L : ℤ) * (b : ℤ) := by
                  rw [ha_m0, hc_m0]; ring
              _ = T m0 * (b : ℤ) + a (q.val : ℤ) * (z.val : ℤ) * (L : ℤ) * (b : ℤ) := by
                  rw [← hT_aff m0]
              _ = (T m0 + a (q.val : ℤ) * (z.val : ℤ) * (L : ℤ)) * (b : ℤ) := by ring
          have hTm_congr : T m % ((L * b ^ ℓ : ℕ) : ℤ) =
              ((q'.val : ℤ) + ((perm z).val : ℤ) * (L : ℤ)) % ((L * b ^ ℓ : ℕ) : ℤ) := by
            rw [hTm_eq, hTm0_eq]
            have hdiff : ((q'.val : ℤ) + d * (L : ℤ) + a (q.val : ℤ) * (z.val : ℤ) * (L : ℤ)) -
                ((q'.val : ℤ) + ((perm z).val : ℤ) * (L : ℤ)) =
                ((d + a (q.val : ℤ) * (z.val : ℤ)) - ((perm z).val : ℤ)) * (L : ℤ) := by ring
            have hbl_dvd : ((b ^ ℓ : ℕ) : ℤ) ∣ ((d + a (q.val : ℤ) * (z.val : ℤ)) - ((perm z).val : ℤ)) := by
              rw [hperm_val z]
              exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (Int.emod_emod _ _).symm)
            rcases hbl_dvd with ⟨r0, hr0⟩
            have hM_dvd : ((L * b ^ ℓ : ℕ) : ℤ) ∣
                ((q'.val : ℤ) + d * (L : ℤ) + a (q.val : ℤ) * (z.val : ℤ) * (L : ℤ)) -
                ((q'.val : ℤ) + ((perm z).val : ℤ) * (L : ℤ)) := by
              refine ⟨r0, ?_⟩
              rw [hdiff, hr0]; push_cast; ring
            exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hM_dvd)
          obtain ⟨hSeq, hTeq⟩ := hS_per ℓ (T m) ((q'.val : ℤ) + ((perm z).val : ℤ) * (L : ℤ)) hTm_congr
          rw [hS_succ m ℓ, ha_m, Function.iterate_succ_apply, hSeq, hTeq, mul_assoc]
        have hsum_eq : ∑ z : Fin (b ^ ℓ),
            Real.exp (t * S ((q.val : ℤ) + ((eSplit (k, z)).val : ℤ) * (L : ℤ)) (ℓ + 1)) *
              v (modL (T^[ℓ + 1] ((q.val : ℤ) + ((eSplit (k, z)).val : ℤ) * (L : ℤ)))) =
            ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
              ∑ w : Fin (b ^ ℓ),
                Real.exp (t * S ((q'.val : ℤ) + (w.val : ℤ) * (L : ℤ)) ℓ) *
                  v (modL (T^[ℓ] ((q'.val : ℤ) + (w.val : ℤ) * (L : ℤ)))) := by
          rw [Finset.sum_congr rfl fun z _ => hterm z, ← Finset.mul_sum]
          congr 1
          exact Fintype.sum_bijective perm hperm_bij _ _ (fun _ => rfl)
        rw [hsum_eq]; ring
      rw [hF_step]
      have hsum_le : ∑ k : Fin b,
          ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
            F ℓ (modL (T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)))) ≤
          ∑ k : Fin b,
            ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
              (R ^ ℓ * v (modL (T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ))))) := by
        refine Finset.sum_le_sum fun k _ => ?_
        have ha_pos : (0 : ℝ) < |(a (q.val : ℤ) : ℝ)| / (b : ℝ) :=
          div_pos (abs_pos.mpr (by exact_mod_cast ha_ne (q.val : ℤ))) hb_r_pos
        exact mul_le_mul_of_nonneg_left (ih _) (Real.rpow_pos_of_pos ha_pos t).le
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ (1 : ℝ) / (b : ℝ))
      have hpull : ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
          ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
            (R ^ ℓ * v (modL (T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ))))) =
          R ^ ℓ * (((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
            ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
              v (modL (T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ))))) := by
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by ring
      have hstep_mv := mul_le_mul_of_nonneg_left (hMv q) (pow_nonneg hR.le ℓ)
      calc ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
            ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
              F ℓ (modL (T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ))))
          ≤ R ^ ℓ * (((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
              ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
                v (modL (T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ))))) := by rwa [← hpull]
        _ ≤ R ^ ℓ * (R * v q) := hstep_mv
        _ = R ^ (ℓ + 1) * v q := by rw [pow_succ]; ring
  intro ℓ
  have hbl_pos : 0 < b ^ ℓ := Nat.pow_pos hb_pos
  let eProd : Fin L × Fin (b ^ ℓ) ≃ Fin (L * b ^ ℓ) :=
    { toFun := fun p => ⟨p.1.val + p.2.val * L, by
        have h1 := p.1.isLt; have h2 := p.2.isLt; nlinarith⟩
      invFun := fun x => (⟨x.val % L, Nat.mod_lt _ hL_pos⟩,
        ⟨x.val / L, Nat.div_lt_of_lt_mul x.isLt⟩)
      left_inv := fun p => by
        ext
        · simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.1.isLt]
        · simp only [Nat.add_mul_div_right _ _ hL_pos, Nat.div_eq_of_lt p.1.isLt, zero_add]
      right_inv := fun x => by
        ext; dsimp only; rw [mul_comm (x.val / L) L]; exact Nat.mod_add_div x.val L }
  have hlow : vmin * (((1 : ℝ) / ((L * b ^ ℓ : ℕ) : ℝ)) *
        ∑ x : Fin (L * b ^ ℓ), Real.exp (t * S (x.val : ℤ) ℓ)) ≤
      ((1 : ℝ) / (L : ℝ)) * ∑ q : Fin L, F ℓ q := by
    rw [← Equiv.sum_comp eProd, Fintype.sum_prod_type]
    dsimp only [F]
    have hdiv : ((1 : ℝ) / ((L * b ^ ℓ : ℕ) : ℝ)) =
        ((1 : ℝ) / (L : ℝ)) * ((1 : ℝ) / ((b ^ ℓ : ℕ) : ℝ)) := by push_cast; ring
    rw [hdiv, mul_left_comm vmin, mul_assoc ((1 : ℝ) / (L : ℝ))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_left_comm ((1 : ℝ) / ((b ^ ℓ : ℕ) : ℝ)), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun q _ => ?_
    rw [mul_left_comm vmin]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have hve : ((eProd (q, y)).val : ℤ) = (q.val : ℤ) + (y.val : ℤ) * (L : ℤ) := by
      change ((q.val + y.val * L : ℕ) : ℤ) = _; push_cast; ring
    rw [hve, mul_comm vmin]
    exact mul_le_mul_of_nonneg_left (hv_bd _).1 (Real.exp_pos _).le
  have hhigh : ((1 : ℝ) / (L : ℝ)) * ∑ q : Fin L, F ℓ q ≤ vmax * R ^ ℓ := by
    calc ((1 : ℝ) / (L : ℝ)) * ∑ q : Fin L, F ℓ q
        ≤ ((1 : ℝ) / (L : ℝ)) * ∑ q : Fin L, (R ^ ℓ * v q) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hF_le ℓ q) (by positivity)
      _ ≤ ((1 : ℝ) / (L : ℝ)) * ∑ _q : Fin L, (R ^ ℓ * vmax) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ =>
            mul_le_mul_of_nonneg_left (hv_bd q).2 (pow_nonneg hR.le ℓ)) (by positivity)
      _ = ((1 : ℝ) / (L : ℝ)) * ((L : ℝ) * (R ^ ℓ * vmax)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = vmax * R ^ ℓ := by field_simp [hL_r_pos.ne']
  have hcomb : vmin * (((1 : ℝ) / ((L * b ^ ℓ : ℕ) : ℝ)) *
      ∑ x : Fin (L * b ^ ℓ), Real.exp (t * S (x.val : ℤ) ℓ)) ≤ vmax * R ^ ℓ :=
    hlow.trans hhigh
  rw [show (vmax / vmin) * R ^ ℓ = (vmax * R ^ ℓ) / vmin by ring, le_div_iff₀ hvmin]
  linarith

/-- Theorem 1(a) end-to-end finite-scale bound for residue-class affine maps `T x = (a x * x + c x) / b` on `ℤ` with
`b ≥ 2`, `b ∣ L`, `L`-periodic `a`, `c`, `|c x| ≤ C`, and nonzero multipliers `a x` coprime to `b` with `|a x| ≤ Amax` a
product of powers of `P s ≥ 2` (`s : Fin r`), given a positive test vector `M_t v ≤ R v` for `(M_t w)(q) = (1/b) ∑_{k<b} (|a q|/b)^t w(T(q + k L) mod L)` with
`e^{t λ} R ≤ b^{-σ}` (`0 < λ < log b`; all hypotheses: claim C69 of `fidelity.json`). Proves `L b^ℓ`-periodicity,
matrix-moment bound `≤ (vmax / vmin) b^{-σ ℓ}`, for integers `|m| ≥ 2 H_λ + 2` affine record offset `H_λ = (C/b) / (1 - e^{-λ})` and signed record-fiber bound
`≤ 12 (8 H_λ + 4) (E_X + 1)^r X / |m|` with `E_X = ⌊λ⁻¹ log(4X) log_2 Amax⌋`, and signed-shell exceptional bound `≤ K_{1a} (1 + log X)^r X Y^{-σ}` (explicit
`K_{1a}` depending on the fixed affine and spectral data `L, b, C, Amax, λ, σ, vmin, vmax, r`, uniform in natural
`X ≥ 1` and real `Y ≥ 1`). -/
theorem thm1a_end_to_end_finite_scale_bound
    (T : ℤ → ℤ) (b L : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) (hbL : b ∣ L)
    (a c : ℤ → ℤ) (ha_ne : ∀ x : ℤ, a x ≠ 0) (ha_cop : ∀ x : ℤ, Nat.gcd (a x).natAbs b = 1)
    (ha_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y)
    (hc_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y)
    (hT_aff : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x)
    {C : ℝ} (hC : 0 ≤ C) (hc_bd : ∀ x : ℤ, |(c x : ℝ)| ≤ C)
    (r : ℕ) (P : Fin r → ℕ) (hP : ∀ s : Fin r, 2 ≤ P s) (Amax : ℕ) (hAmax : 2 ≤ Amax)
    (ha_bd : ∀ x : ℤ, (a x).natAbs ≤ Amax)
    (ha_supp : ∀ x : ℤ, ∃ e : Fin r → ℕ, (a x).natAbs = ∏ s : Fin r, (P s) ^ (e s))
    {lam t σ R vmin vmax : ℝ} (hlam : 0 < lam) (hlam_lt : lam < Real.log (b : ℝ))
    (ht : 0 < t) (hσ : 0 < σ) (hR : 0 < R) (hvmin : 0 < vmin) (hvmax : vmin ≤ vmax)
    (v : Fin L → ℝ) (hv_bd : ∀ q : Fin L, vmin ≤ v q ∧ v q ≤ vmax)
    (hMv : ∀ q : Fin L, ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
      ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        v ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩ ≤ R * v q)
    (hSpec : Real.exp (t * lam) * R ≤ (b : ℝ) ^ (-σ)) :
    let H_lam : ℝ := (C / (b : ℝ)) / (1 - Real.exp (-lam))
    let S : ℤ → ℕ → ℝ := fun n j => ∑ i ∈ Finset.range j, Real.log (|(a (T^[i] n) : ℝ)| / (b : ℝ))
    let U : ℤ → ℕ → ℝ := fun n j => S n j + lam * (j : ℝ)
    let isRec : ℤ → ℕ → Prop := fun n j => ∀ i < j, U n j ≤ U n i
    let D : ℤ → ℕ → ℤ := fun n j => ∏ i ∈ Finset.range j, a (T^[i] n)
    let C_E : ℝ := 1 + lam⁻¹ * Real.logb 2 (Amax : ℝ) * (1 + Real.log 4)
    let C_1a : ℝ := 24 * (L : ℝ) * (vmax / vmin) * (8 * H_lam + 4) * C_E ^ r * ((b : ℝ) ^ σ / (1 - (b : ℝ) ^ (-σ)))
    let K_1a : ℝ := max C_1a (2 * (2 * H_lam + 2) ^ σ)
    (∀ ℓ : ℕ,
      (∀ m1 m2 : ℤ, m1 % ((L * b ^ ℓ : ℕ) : ℤ) = m2 % ((L * b ^ ℓ : ℕ) : ℤ) → ∀ i ≤ ℓ, U m1 i = U m2 i) ∧
      ((1 : ℝ) / ((L * b ^ ℓ : ℕ) : ℝ)) * ∑ x : Fin (L * b ^ ℓ), Real.exp (t * U (x.val : ℤ) ℓ) ≤
        (vmax / vmin) * (b : ℝ) ^ (-σ * (ℓ : ℝ))) ∧
    (∀ (X : ℕ), 1 ≤ X → ∀ (m : ℤ), 2 * H_lam + 2 ≤ (|m| : ℝ) →
      let Shell : Finset ℤ := Finset.Ico (X : ℤ) (2 * (X : ℤ)) ∪ Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))
      let E_X : ℕ := ⌊lam⁻¹ * Real.log (4 * (X : ℝ)) * Real.logb 2 (Amax : ℝ)⌋₊
      (∀ n ∈ Shell, ∀ j : ℕ, isRec n j → T^[j] n = m →
        |(m : ℝ) - (n : ℝ) * ((D n j : ℝ) / (b : ℝ) ^ j)| ≤ H_lam ∧
        (j : ℝ) ≤ lam⁻¹ * Real.log (4 * (X : ℝ) / (|m| : ℝ))) ∧
      (((@Finset.filter ℤ (fun n => ∃ j : ℕ, isRec n j ∧ T^[j] n = m) (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤
        12 * (8 * H_lam + 4) * ((E_X + 1 : ℕ) : ℝ) ^ r * (X : ℝ) / (|m| : ℝ)) ∧
    (∀ (X : ℕ), 1 ≤ X → ∀ (Y : ℝ), 2 * H_lam + 2 ≤ Y →
      let Shell : Finset ℤ := Finset.Ico (X : ℤ) (2 * (X : ℤ)) ∪ Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))
      (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊) (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤
        C_1a * (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * Y ^ (-σ)) ∧
    (∀ (X : ℕ), 1 ≤ X → ∀ (Y : ℝ), 1 ≤ Y →
      let Shell : Finset ℤ := Finset.Ico (X : ℤ) (2 * (X : ℤ)) ∪ Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))
      (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊) (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤
        K_1a * (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * Y ^ (-σ)) := by
  intro H_lam S U isRec D C_E C_1a K_1a
  have hb_pos : 0 < b := by omega
  have hb_r_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb_pos
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have h1mexp_pos : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hH_nn : 0 ≤ H_lam := div_nonneg (div_nonneg hC hb_r_pos.le) h1mexp_pos.le
  have hS_add : ∀ (n : ℤ) (j i : ℕ), S n (j + i) = S n j + S (T^[j] n) i := by
    intro n j i
    dsimp only [S]
    rw [Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [add_comm j k, Function.iterate_add_apply]
  have hU_add : ∀ (n : ℤ) (j i : ℕ), U n (j + i) = U n j + U (T^[j] n) i := by
    intro n j i
    dsimp only [U]
    rw [hS_add, Nat.cast_add]; ring
  have hS_exp : ∀ (n : ℤ) (j : ℕ), Real.exp (S n j) = |(D n j : ℝ)| / (b : ℝ) ^ j := by
    intro n j
    dsimp only [S, D]
    rw [Real.exp_sum]
    have hprod : ∏ i ∈ Finset.range j, Real.exp (Real.log (|(a (T^[i] n) : ℝ)| / (b : ℝ))) =
        ∏ i ∈ Finset.range j, (|(a (T^[i] n) : ℝ)| / (b : ℝ)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      exact Real.exp_log (div_pos (abs_pos.mpr (by exact_mod_cast ha_ne _)) hb_r_pos)
    rw [hprod, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range,
      ← Finset.abs_prod, Int.cast_prod]
  -- Part 1: Periodicity and matrix-moment bound
  have hPart1 : ∀ ℓ : ℕ,
      (∀ m1 m2 : ℤ, m1 % ((L * b ^ ℓ : ℕ) : ℤ) = m2 % ((L * b ^ ℓ : ℕ) : ℤ) → ∀ i ≤ ℓ, U m1 i = U m2 i) ∧
      ((1 : ℝ) / ((L * b ^ ℓ : ℕ) : ℝ)) * ∑ x : Fin (L * b ^ ℓ), Real.exp (t * U (x.val : ℤ) ℓ) ≤
        (vmax / vmin) * (b : ℝ) ^ (-σ * (ℓ : ℝ)) := by
    intro ℓ
    constructor
    · intro m1 m2 hmod i hi
      obtain ⟨_, ha⟩ := affine_iter_periodicity hb hL ha_per hc_per hT_aff ℓ m1 m2 hmod
      dsimp only [U, S]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [ha k (lt_of_lt_of_le (Finset.mem_range.mp hk) hi)]
    · have hmom := affine_matrix_moment_bound T a c hb hL ha_ne ha_cop ha_per hc_per hT_aff
        hR hvmin hvmax v hv_bd hMv ℓ
      have hpull : ∑ x : Fin (L * b ^ ℓ), Real.exp (t * U (x.val : ℤ) ℓ) =
          (Real.exp (t * lam)) ^ ℓ * ∑ x : Fin (L * b ^ ℓ), Real.exp (t * S (x.val : ℤ) ℓ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [U]
        rw [mul_add, Real.exp_add, mul_comm (Real.exp (t * S (x.val : ℤ) ℓ)), ← Real.exp_nat_mul]
        congr 2; ring
      have hpow_le : (Real.exp (t * lam) * R) ^ ℓ ≤ (b : ℝ) ^ (-σ * (ℓ : ℝ)) := by
        calc (Real.exp (t * lam) * R) ^ ℓ
            ≤ ((b : ℝ) ^ (-σ)) ^ ℓ := pow_le_pow_left₀ (by positivity) hSpec ℓ
          _ = (b : ℝ) ^ (-σ * (ℓ : ℝ)) := by
              rw [← Real.rpow_natCast ((b : ℝ) ^ (-σ)) ℓ, ← Real.rpow_mul hb_r_pos.le]
      rw [hpull, mul_left_comm ((1 : ℝ) / _)]
      calc (Real.exp (t * lam)) ^ ℓ * (((1 : ℝ) / ((L * b ^ ℓ : ℕ) : ℝ)) *
              ∑ x : Fin (L * b ^ ℓ), Real.exp (t * S (x.val : ℤ) ℓ))
          ≤ (Real.exp (t * lam)) ^ ℓ * ((vmax / vmin) * R ^ ℓ) :=
            mul_le_mul_of_nonneg_left hmom (pow_nonneg (Real.exp_pos _).le ℓ)
        _ = (vmax / vmin) * (Real.exp (t * lam) * R) ^ ℓ := by rw [mul_pow]; ring
        _ ≤ (vmax / vmin) * (b : ℝ) ^ (-σ * (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow_le (div_nonneg (by linarith) hvmin.le)
  -- Helper: record offset bound for ANY `(n, j)` with `isRec n j`
  have hrec_off : ∀ (n : ℤ) (j : ℕ), isRec n j →
      |((T^[j] n : ℤ) : ℝ) - (n : ℝ) * ((D n j : ℝ) / (b : ℝ) ^ j)| ≤ H_lam := by
    intro n j hjrec
    have hstep_r : ∀ i : ℕ, ((T^[i + 1] n : ℤ) : ℝ) =
        ((a (T^[i] n) : ℝ) / (b : ℝ)) * ((T^[i] n : ℤ) : ℝ) + (c (T^[i] n) : ℝ) / (b : ℝ) := by
      intro i
      rw [Function.iterate_succ_apply']
      have haff : (T (T^[i] n) : ℝ) * (b : ℝ) =
          (a (T^[i] n) : ℝ) * ((T^[i] n : ℤ) : ℝ) + (c (T^[i] n) : ℝ) := by
        exact_mod_cast hT_aff (T^[i] n)
      field_simp [hb_r_pos.ne']; linarith
    have hsuf : ∀ i < j,
        |∏ k ∈ Finset.Ico (i + 1) j, ((a (T^[k] n) : ℝ) / (b : ℝ))| ≤
          Real.exp (-lam * ((j - 1 - i : ℕ) : ℝ)) := by
      intro i hij
      have hprod_eq : |∏ k ∈ Finset.Ico (i + 1) j, ((a (T^[k] n) : ℝ) / (b : ℝ))| =
          Real.exp (S n j - S n (i + 1)) := by
        rw [Finset.abs_prod, Real.exp_sub]
        have hS_split : S n j - S n (i + 1) =
            ∑ k ∈ Finset.Ico (i + 1) j, Real.log (|(a (T^[k] n) : ℝ)| / (b : ℝ)) := by
          dsimp only [S]
          have h := Finset.sum_range_add_sum_Ico
            (fun k => Real.log (|(a (T^[k] n) : ℝ)| / (b : ℝ))) (by omega : i + 1 ≤ j)
          linarith
        rw [← Real.exp_sub, hS_split, Real.exp_sum]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [abs_div, abs_of_pos hb_r_pos,
          Real.exp_log (div_pos (abs_pos.mpr (by exact_mod_cast ha_ne _)) hb_r_pos)]
      rw [hprod_eq]
      apply Real.exp_le_exp.mpr
      have hU_le : U n j ≤ U n (i + 1) := by
        by_cases heq : i + 1 = j
        · rw [heq]
        · exact hjrec (i + 1) (by omega)
      dsimp only [U] at hU_le
      have hcast : ((j - 1 - i : ℕ) : ℝ) = (j : ℝ) - ((i + 1 : ℕ) : ℝ) := by
        rw [show j - 1 - i = j - (i + 1) by omega, Nat.cast_sub (by omega : i + 1 ≤ j)]
      rw [hcast]; linarith
    have hbd := record_time_geometric_offset_bound hb_r_pos hC hlam
      (fun i => (a (T^[i] n) : ℝ)) (fun i => (c (T^[i] n) : ℝ))
      (fun i => ((T^[i] n : ℤ) : ℝ)) hstep_r (fun i => hc_bd (T^[i] n)) j hsuf
    have hprod_eq : ∏ i ∈ Finset.range j, ((a (T^[i] n) : ℝ) / (b : ℝ)) =
        (D n j : ℝ) / (b : ℝ) ^ j := by
      dsimp only [D]
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, Int.cast_prod]
    simpa only [Function.iterate_zero_apply, hprod_eq] using hbd
  -- Part 2: Record offset, time bound, and signed record-fiber bound
  have hPart2 : ∀ (X : ℕ), 1 ≤ X → ∀ (m : ℤ), 2 * H_lam + 2 ≤ (|m| : ℝ) →
      let Shell : Finset ℤ := Finset.Ico (X : ℤ) (2 * (X : ℤ)) ∪ Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))
      let E_X : ℕ := ⌊lam⁻¹ * Real.log (4 * (X : ℝ)) * Real.logb 2 (Amax : ℝ)⌋₊
      (∀ n ∈ Shell, ∀ j : ℕ, isRec n j → T^[j] n = m →
        |(m : ℝ) - (n : ℝ) * ((D n j : ℝ) / (b : ℝ) ^ j)| ≤ H_lam ∧
        (j : ℝ) ≤ lam⁻¹ * Real.log (4 * (X : ℝ) / (|m| : ℝ))) ∧
      (((@Finset.filter ℤ (fun n => ∃ j : ℕ, isRec n j ∧ T^[j] n = m) (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤
        12 * (8 * H_lam + 4) * ((E_X + 1 : ℕ) : ℝ) ^ r * (X : ℝ) / (|m| : ℝ) := by
    intro X hX m hm Shell E_X
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hm_pos : (0 : ℝ) < (|m| : ℝ) := by linarith
    have hm_eq_abs : |(m : ℝ)| = (|m| : ℝ) := by exact_mod_cast rfl
    have hShell_abs : ∀ n ∈ Shell, (X : ℝ) ≤ |(n : ℝ)| ∧ |(n : ℝ)| ≤ 2 * (X : ℝ) := by
      intro n hn
      rcases Finset.mem_union.mp hn with hp | hng
      · have h1 := (Finset.mem_Ico.mp hp).1
        have h2 := (Finset.mem_Ico.mp hp).2
        have hnn : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
        rw [abs_of_nonneg hnn]
        exact ⟨by exact_mod_cast h1, by exact_mod_cast h2.le⟩
      · have h1 := (Finset.mem_Ioc.mp hng).1
        have h2 := (Finset.mem_Ioc.mp hng).2
        have hnp : (n : ℝ) ≤ 0 := by exact_mod_cast (by omega : n ≤ 0)
        rw [abs_of_nonpos hnp]
        have h1r : -(2 * (X : ℝ)) < (n : ℝ) := by exact_mod_cast h1
        have h2r : (n : ℝ) ≤ -(X : ℝ) := by exact_mod_cast h2
        exact ⟨by linarith, by linarith⟩
    have htime : ∀ n ∈ Shell, ∀ j : ℕ, isRec n j → T^[j] n = m →
        |(m : ℝ) - (n : ℝ) * ((D n j : ℝ) / (b : ℝ) ^ j)| ≤ H_lam ∧
        (j : ℝ) ≤ lam⁻¹ * Real.log (4 * (X : ℝ) / (|m| : ℝ)) := by
      intro n hn j hjrec hTm
      have hoff := hrec_off n j hjrec; rw [hTm] at hoff
      refine ⟨hoff, ?_⟩
      have hU0 : U n j ≤ 0 := by
        by_cases hj0 : j = 0
        · subst hj0; simp [U, S]
        · have h := hjrec 0 (by omega)
          simpa [U, S] using h
      have hD_le : |(D n j : ℝ)| / (b : ℝ) ^ j ≤ Real.exp (-lam * (j : ℝ)) := by
        rw [← hS_exp n j]
        apply Real.exp_le_exp.mpr
        dsimp only [U] at hU0; linarith
      have htri := abs_sub_abs_le_abs_sub (m : ℝ) ((n : ℝ) * ((D n j : ℝ) / (b : ℝ) ^ j))
      rw [hm_eq_abs, abs_mul, abs_div, abs_of_pos (pow_pos hb_r_pos j)] at htri
      have hn_hi := (hShell_abs n hn).2
      have hm_le_exp : (|m| : ℝ) ≤ 4 * (X : ℝ) * Real.exp (-lam * (j : ℝ)) := by
        have h1 : |(n : ℝ)| * (|(D n j : ℝ)| / (b : ℝ) ^ j) ≤
            2 * (X : ℝ) * Real.exp (-lam * (j : ℝ)) :=
          mul_le_mul hn_hi hD_le (by positivity) (by positivity)
        linarith
      have hexp_le : Real.exp (lam * (j : ℝ)) ≤ 4 * (X : ℝ) / (|m| : ℝ) := by
        rw [le_div_iff₀ hm_pos]
        have hmul := mul_le_mul_of_nonneg_right hm_le_exp (Real.exp_pos (lam * (j : ℝ))).le
        rw [mul_assoc, ← Real.exp_add, show -lam * (j : ℝ) + lam * (j : ℝ) = 0 by ring,
          Real.exp_zero, mul_one] at hmul
        linarith
      have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
      rw [Real.log_exp] at hlog
      have := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hlam.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at this
    refine ⟨htime, ?_⟩
    classical
    let Jmax : ℕ := ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊
    let ShellPos : Finset ℤ := Finset.Ico (X : ℤ) (2 * (X : ℤ))
    let ShellNeg : Finset ℤ := Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))
    let halfBound : Bool → Bool → (Fin r → Fin (E_X + 1)) → Finset ℤ := fun sgnN sgnD e =>
      let A_val : ℤ := (if sgnD then (1 : ℤ) else -1) * ((∏ s : Fin r, (P s) ^ (e s).val : ℕ) : ℤ)
      @Finset.filter ℤ
        (fun n => ∃ j ≤ Jmax, isRec n j ∧ T^[j] n = m ∧ D n j = A_val)
        (Classical.decPred _) (if sgnN then ShellPos else ShellNeg)
    have hcover : @Finset.filter ℤ (fun n => ∃ j : ℕ, isRec n j ∧ T^[j] n = m) (Classical.decPred _) Shell ⊆
        (Finset.univ : Finset (Bool × Bool × (Fin r → Fin (E_X + 1)))).biUnion
          (fun idx => halfBound idx.1 idx.2.1 idx.2.2) := by
      intro n hn
      simp only [Finset.mem_filter] at hn
      obtain ⟨hnS, j, hjrec, hTm⟩ := hn
      have hj_le_r : (j : ℝ) ≤ lam⁻¹ * Real.log (4 * (X : ℝ)) := by
        have h1 := (htime n hnS j hjrec hTm).2
        have h2 : Real.log (4 * (X : ℝ) / (|m| : ℝ)) ≤ Real.log (4 * (X : ℝ)) :=
          Real.log_le_log (by positivity) (div_le_self (by positivity) (by linarith))
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hlam.le))
      have hjJ : j ≤ Jmax := Nat.le_floor hj_le_r
      -- Factor `|D n j|` over `P : Fin r → ℕ`
      have hD_fac_all : ∀ k : ℕ, ∃ e : Fin r → ℕ, (D n k).natAbs = ∏ s : Fin r, (P s) ^ (e s) := by
        intro k
        dsimp only [D]
        induction k with
        | zero => exact ⟨fun _ => 0, by simp⟩
        | succ k' ih =>
          obtain ⟨e1, he1⟩ := ih
          obtain ⟨e2, he2⟩ := ha_supp (T^[k'] n)
          refine ⟨fun s => e1 s + e2 s, ?_⟩
          rw [Finset.prod_range_succ, Int.natAbs_mul, he1, he2, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun s _ => by rw [pow_add]
      obtain ⟨e_nat, he_prod⟩ := hD_fac_all j
      have hD_le_Amax_all : ∀ k : ℕ, (D n k).natAbs ≤ Amax ^ k := by
        intro k
        dsimp only [D]
        induction k with
        | zero => simp
        | succ k' ih =>
          rw [Finset.prod_range_succ, Int.natAbs_mul, pow_succ]
          exact Nat.mul_le_mul ih (ha_bd _)
      have hD_le_Amax : (D n j).natAbs ≤ Amax ^ j := hD_le_Amax_all j
      have he_le : ∀ s : Fin r, e_nat s ≤ E_X := by
        intro s
        have h2e_le : 2 ^ (e_nat s) ≤ Amax ^ j := by
          have h1 : 2 ^ (e_nat s) ≤ (P s) ^ (e_nat s) := Nat.pow_le_pow_left (hP s) _
          have h2 : (P s) ^ (e_nat s) ≤ ∏ s' : Fin r, (P s') ^ (e_nat s') := by
            have hpos : ∀ s' : Fin r, 1 ≤ (P s') ^ (e_nat s') := fun s' =>
              Nat.one_le_pow _ _ (by have := hP s'; omega)
            have hsplit : (P s) ^ (e_nat s) * ∏ s' ∈ Finset.univ.erase s, (P s') ^ (e_nat s') =
                ∏ s' : Fin r, (P s') ^ (e_nat s') :=
              Finset.mul_prod_erase Finset.univ (fun s' => (P s') ^ (e_nat s')) (Finset.mem_univ s)
            have hrem1 : 1 ≤ ∏ s' ∈ Finset.univ.erase s, (P s') ^ (e_nat s') :=
              Finset.one_le_prod' fun s' _ => hpos s'
            calc (P s) ^ (e_nat s) = (P s) ^ (e_nat s) * 1 := (mul_one _).symm
              _ ≤ (P s) ^ (e_nat s) * ∏ s' ∈ Finset.univ.erase s, (P s') ^ (e_nat s') :=
                  Nat.mul_le_mul_left _ hrem1
              _ = ∏ s' : Fin r, (P s') ^ (e_nat s') := hsplit
          exact le_trans h1 (le_trans h2 (he_prod ▸ hD_le_Amax))
        have h2e_r : (2 : ℝ) ^ (e_nat s) ≤ (Amax : ℝ) ^ j := by exact_mod_cast h2e_le
        have hlog2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2e_r
        rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one, Real.logb_pow] at hlog2
        have hlogA_nn : 0 ≤ Real.logb 2 (Amax : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ Amax))
        have he_r : (e_nat s : ℝ) ≤ lam⁻¹ * Real.log (4 * (X : ℝ)) * Real.logb 2 (Amax : ℝ) :=
          hlog2.trans (mul_le_mul_of_nonneg_right hj_le_r hlogA_nn)
        exact Nat.le_floor he_r
      let e_fin : Fin r → Fin (E_X + 1) := fun s => ⟨e_nat s, Nat.lt_succ_of_le (he_le s)⟩
      let sgnD : Bool := decide (0 ≤ D n j)
      have hD_eq : D n j = (if sgnD then (1 : ℤ) else -1) * ((∏ s : Fin r, (P s) ^ (e_fin s).val : ℕ) : ℤ) := by
        have hprod_eq : ((∏ s : Fin r, (P s) ^ (e_fin s).val : ℕ) : ℤ) = ((D n j).natAbs : ℤ) := by
          exact_mod_cast he_prod.symm
        rw [hprod_eq]
        by_cases hnn : 0 ≤ D n j
        · simp only [sgnD, decide_eq_true_eq, hnn, ↓reduceIte, one_mul, Int.natAbs_of_nonneg hnn]
        · simp only [sgnD, decide_eq_true_eq, hnn, ↓reduceIte, neg_one_mul]
          have hlt : D n j < 0 := lt_of_not_ge hnn
          omega
      rcases Finset.mem_union.mp hnS with hp | hng
      · refine Finset.mem_biUnion.mpr ⟨(true, sgnD, e_fin), Finset.mem_univ _, ?_⟩
        simp only [halfBound, ↓reduceIte, Finset.mem_filter]
        exact ⟨hp, j, hjJ, hjrec, hTm, hD_eq⟩
      · refine Finset.mem_biUnion.mpr ⟨(false, sgnD, e_fin), Finset.mem_univ _, ?_⟩
        simp only [halfBound, Bool.false_eq_true, ↓reduceIte, Finset.mem_filter]
        exact ⟨hng, j, hjJ, hjrec, hTm, hD_eq⟩
    have hcell_bd : ∀ (sgnN sgnD : Bool) (e : Fin r → Fin (E_X + 1)),
        ((halfBound sgnN sgnD e).card : ℝ) ≤ 3 * (8 * H_lam + 4) * (X : ℝ) / (|m| : ℝ) := by
      intro sgnN sgnD e
      let A_val : ℤ := (if sgnD then (1 : ℤ) else -1) * ((∏ s : Fin r, (P s) ^ (e s).val : ℕ) : ℤ)
      have hA_pos : (0 : ℝ) < |(A_val : ℝ)| := by
        have hprod_pos : 0 < ∏ s : Fin r, (P s) ^ (e s).val :=
          Finset.prod_pos fun s _ => pow_pos (by have := hP s; omega) _
        have hA_ne : A_val ≠ 0 := by
          dsimp only [A_val]; split_ifs <;> omega
        exact abs_pos.mpr (by exact_mod_cast hA_ne)
      by_cases hne : (halfBound sgnN sgnD e).Nonempty
      · let baseS : Finset ℤ := if sgnN then ShellPos else ShellNeg
        let Jset : Finset ℕ := @Finset.filter ℕ
          (fun j => ∃ n ∈ baseS, isRec n j ∧ T^[j] n = m ∧ D n j = A_val)
          (Classical.decPred _) (Finset.range (Jmax + 1))
        have hJ_ne : Jset.Nonempty := by
          obtain ⟨n0, hn0⟩ := hne
          simp only [halfBound, Finset.mem_filter] at hn0
          obtain ⟨hn0S, j0, hj0J, hj0r, hj0m, hj0D⟩ := hn0
          refine ⟨j0, ?_⟩
          simp only [Jset, Finset.mem_filter, Finset.mem_range]
          exact ⟨by omega, n0, hn0S, hj0r, hj0m, hj0D⟩
        -- For fixed `(sgnN, A_val)`, `record_fiber_power_bracket` works with `|n| ∈ [X, 2X]`
        -- by replacing `(m, n)` with `(-m, -n)` when `sgnN = false`.
        have hbr_of : ∀ (n : ℤ) (j : ℕ), n ∈ baseS → isRec n j → T^[j] n = m → D n j = A_val →
            (X : ℝ) * |(A_val : ℝ)| / (|(m : ℝ)| + H_lam) ≤ (b : ℝ) ^ j ∧
            (b : ℝ) ^ j ≤ 2 * (X : ℝ) * |(A_val : ℝ)| / (|(m : ℝ)| - H_lam) ∧
            (2 * (X : ℝ) * |(A_val : ℝ)| / (|(m : ℝ)| - H_lam)) /
              ((X : ℝ) * |(A_val : ℝ)| / (|(m : ℝ)| + H_lam)) < 6 := by
          intro n j hnS hjr hjm hjD
          have hoff := hrec_off n j hjr; rw [hjm, hjD] at hoff
          cases sgnN with
          | true =>
            simp only [baseS, ↓reduceIte, ShellPos, Finset.mem_Ico] at hnS
            exact record_fiber_power_bracket hb_r_pos hH_nn hX_pos hA_pos
              (by exact_mod_cast hnS.1) (by exact_mod_cast hnS.2.le) (hm_eq_abs.symm ▸ hm) hoff
          | false =>
            simp only [baseS, Bool.false_eq_true, ↓reduceIte, ShellNeg, Finset.mem_Ioc] at hnS
            have hoff_neg : |(-(m : ℝ)) - (-(n : ℝ)) * ((A_val : ℝ) / (b : ℝ) ^ j)| ≤ H_lam := by
              rw [show -(m : ℝ) - -(n : ℝ) * ((A_val : ℝ) / (b : ℝ) ^ j) =
                -((m : ℝ) - (n : ℝ) * ((A_val : ℝ) / (b : ℝ) ^ j)) by ring, abs_neg]
              exact hoff
            have hn_lo_r : (X : ℝ) ≤ -(n : ℝ) := by
              have hle : (n : ℝ) ≤ (-(X : ℤ) : ℝ) := by exact_mod_cast hnS.2
              push_cast at hle; linarith
            have hn_hi_r : -(n : ℝ) ≤ 2 * (X : ℝ) := by
              have hlt : (-(2 * (X : ℤ)) : ℝ) < (n : ℝ) := by exact_mod_cast hnS.1
              push_cast at hlt; linarith
            have h1 := record_fiber_power_bracket hb_r_pos hH_nn hX_pos hA_pos
              hn_lo_r hn_hi_r (by rw [abs_neg, hm_eq_abs]; exact hm) hoff_neg
            simpa only [abs_neg] using h1
        have hJ_card : Jset.card ≤ 3 := by
          let jmin := Jset.min' hJ_ne
          let jmax := Jset.max' hJ_ne
          have h1m := Jset.min'_mem hJ_ne; have h2m := Jset.max'_mem hJ_ne
          have hj_le : jmin ≤ jmax := Finset.min'_le Jset jmax h2m
          simp only [Jset, Finset.mem_filter] at h1m h2m
          obtain ⟨n1, hn1S, h1r, h1m', h1D⟩ := h1m.2
          obtain ⟨n2, hn2S, h2r, h2m', h2D⟩ := h2m.2
          have hbr1 := hbr_of n1 jmin hn1S h1r h1m' h1D
          have hbr2 := hbr_of n2 jmax hn2S h2r h2m' h2D
          have hgap := record_fiber_exponent_gap_le_two (b := (b : ℝ)) (by exact_mod_cast hb)
            (div_pos (mul_pos hX_pos hA_pos) (by rw [hm_eq_abs]; linarith))
            hj_le hbr1.1 hbr2.2.1 hbr1.2.2
          have hsub : Jset ⊆ Finset.Icc jmin (jmin + 2) := fun j hj =>
            Finset.mem_Icc.mpr ⟨Finset.min'_le Jset j hj, by
              have := Finset.le_max' Jset j hj; omega⟩
          calc Jset.card ≤ (Finset.Icc jmin (jmin + 2)).card := Finset.card_le_card hsub
            _ = 3 := by rw [Nat.card_Icc]; omega
        let sliceJ : ℕ → Finset ℤ := fun j =>
          @Finset.filter ℤ (fun n => isRec n j ∧ T^[j] n = m ∧ D n j = A_val)
            (Classical.decPred _) baseS
        have hsub_u : halfBound sgnN sgnD e ⊆ Jset.biUnion sliceJ := by
          intro n hn
          simp only [halfBound, Finset.mem_filter] at hn
          obtain ⟨hnS, j, hjJ, hjr, hjm, hjD⟩ := hn
          refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
          · simp only [Jset, Finset.mem_filter, Finset.mem_range]
            exact ⟨by omega, n, hnS, hjr, hjm, hjD⟩
          · simp only [sliceJ, Finset.mem_filter]
            exact ⟨hnS, hjr, hjm, hjD⟩
        have hslice_bd : ∀ j ∈ Jset, ((sliceJ j).card : ℝ) ≤ (8 * H_lam + 4) * (X : ℝ) / (|m| : ℝ) := by
          intro j _
          by_cases hsne : (sliceJ j).Nonempty
          · let nlo := (sliceJ j).min' hsne
            let nhi := (sliceJ j).max' hsne
            have hlo_m := Finset.min'_mem (sliceJ j) hsne
            have hhi_m := Finset.max'_mem (sliceJ j) hsne
            have hlo_le : nlo ≤ nhi := Finset.min'_le _ nhi hhi_m
            simp only [sliceJ, Finset.mem_filter] at hlo_m hhi_m
            obtain ⟨hnloS, hlor, hlom, hloD⟩ := hlo_m
            obtain ⟨hnhiS, hhir, hhim, hhiD⟩ := hhi_m
            have hoff1 := hrec_off nlo j hlor; rw [hlom, hloD] at hoff1
            have hoff2 := hrec_off nhi j hhir; rw [hhim, hhiD] at hoff2
            have hbr := hbr_of nlo j hnloS hlor hlom hloD
            have hwid := record_fiber_start_interval_width hb_r_pos hH_nn hA_pos
              (hm_eq_abs.symm ▸ hm) hbr.2.1 hoff1 hoff2
            have hdiff_le : ((nhi - nlo : ℤ) : ℝ) ≤ 8 * H_lam * (X : ℝ) / (|m| : ℝ) := by
              have h1 := hwid.1.trans hwid.2
              have habs : |(nlo : ℝ) - (nhi : ℝ)| = ((nhi - nlo : ℤ) : ℝ) := by
                rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hlo_le)), Int.cast_sub]
              rw [habs, hm_eq_abs] at h1
              exact h1
            have hsub_Icc : sliceJ j ⊆ Finset.Icc nlo nhi := fun n hn =>
              Finset.mem_Icc.mpr ⟨Finset.min'_le _ n hn, Finset.le_max' _ n hn⟩
            have hcard_le : ((sliceJ j).card : ℝ) ≤ ((nhi - nlo : ℤ) : ℝ) + 1 := by
              have h1 : (sliceJ j).card ≤ (nhi + 1 - nlo).toNat := by
                simpa [Int.card_Icc] using Finset.card_le_card hsub_Icc
              have h2 : (((nhi + 1 - nlo).toNat : ℕ) : ℝ) = ((nhi - nlo : ℤ) : ℝ) + 1 := by
                have hz : ((nhi + 1 - nlo).toNat : ℤ) = (nhi - nlo) + 1 := by omega
                exact_mod_cast hz
              calc ((sliceJ j).card : ℝ) ≤ (((nhi + 1 - nlo).toNat : ℕ) : ℝ) := by exact_mod_cast h1
                _ = ((nhi - nlo : ℤ) : ℝ) + 1 := h2
            have hm_le_4X : (|m| : ℝ) ≤ 4 * (X : ℝ) := by
              have hnlo_in : nlo ∈ Shell := by
                cases sgnN with
                | true => exact Finset.mem_union_left _ hnloS
                | false => exact Finset.mem_union_right _ hnloS
              have hU0 : U nlo j ≤ 0 := by
                by_cases hj0 : j = 0
                · subst hj0; simp [U, S]
                · simpa [U, S] using hlor 0 (by omega)
              have hD_le1 : |(A_val : ℝ)| / (b : ℝ) ^ j ≤ 1 := by
                rw [← hloD, ← hS_exp nlo j]
                apply Real.exp_le_one_iff.mpr
                dsimp only [U] at hU0; have : 0 ≤ lam * (j : ℝ) := by positivity
                linarith
              have htri := abs_sub_abs_le_abs_sub (m : ℝ) ((nlo : ℝ) * ((A_val : ℝ) / (b : ℝ) ^ j))
              rw [hm_eq_abs, abs_mul, abs_div, abs_of_pos (pow_pos hb_r_pos j)] at htri
              have hnlo_hi := (hShell_abs nlo hnlo_in).2
              have : |(nlo : ℝ)| * (|(A_val : ℝ)| / (b : ℝ) ^ j) ≤ 2 * (X : ℝ) := by
                calc |(nlo : ℝ)| * (|(A_val : ℝ)| / (b : ℝ) ^ j)
                    ≤ |(nlo : ℝ)| * 1 := mul_le_mul_of_nonneg_left hD_le1 (abs_nonneg _)
                  _ = |(nlo : ℝ)| := mul_one _
                  _ ≤ 2 * (X : ℝ) := hnlo_hi
              linarith
            have hone_le : (1 : ℝ) ≤ 4 * (X : ℝ) / (|m| : ℝ) := (one_le_div hm_pos).mpr hm_le_4X
            have halg : 8 * H_lam * (X : ℝ) / (|m| : ℝ) + 4 * (X : ℝ) / (|m| : ℝ) =
                (8 * H_lam + 4) * (X : ℝ) / (|m| : ℝ) := by ring
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hsne, Finset.card_empty, Nat.cast_zero]; positivity
        calc ((halfBound sgnN sgnD e).card : ℝ)
            ≤ ∑ j ∈ Jset, ((sliceJ j).card : ℝ) := by
              exact_mod_cast (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
          _ ≤ ∑ _j ∈ Jset, ((8 * H_lam + 4) * (X : ℝ) / (|m| : ℝ)) := Finset.sum_le_sum hslice_bd
          _ = (Jset.card : ℝ) * ((8 * H_lam + 4) * (X : ℝ) / (|m| : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 3 * ((8 * H_lam + 4) * (X : ℝ) / (|m| : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hJ_card) (by positivity)
          _ = 3 * (8 * H_lam + 4) * (X : ℝ) / (|m| : ℝ) := by ring
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
    have huniv_card : (Finset.univ : Finset (Bool × Bool × (Fin r → Fin (E_X + 1)))).card =
        4 * (E_X + 1) ^ r := by
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun,
        Fintype.card_fin]
      ring
    calc (((@Finset.filter ℤ (fun n => ∃ j : ℕ, isRec n j ∧ T^[j] n = m) (Classical.decPred _) Shell).card : ℕ) : ℝ)
        ≤ ∑ idx : Bool × Bool × (Fin r → Fin (E_X + 1)), ((halfBound idx.1 idx.2.1 idx.2.2).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      _ ≤ ∑ _idx : Bool × Bool × (Fin r → Fin (E_X + 1)), (3 * (8 * H_lam + 4) * (X : ℝ) / (|m| : ℝ)) :=
          Finset.sum_le_sum fun idx _ => hcell_bd idx.1 idx.2.1 idx.2.2
      _ = ((Finset.univ : Finset (Bool × Bool × (Fin r → Fin (E_X + 1)))).card : ℝ) *
            (3 * (8 * H_lam + 4) * (X : ℝ) / (|m| : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = 12 * (8 * H_lam + 4) * ((E_X + 1 : ℕ) : ℝ) ^ r * (X : ℝ) / (|m| : ℝ) := by
          rw [huniv_card]; push_cast; ring
  -- Part 3: Signed-shell finite-scale bound for `Y ≥ 2 H_lam + 2`
  have hPart3 : ∀ (X : ℕ), 1 ≤ X → ∀ (Y : ℝ), 2 * H_lam + 2 ≤ Y →
      let Shell : Finset ℤ := Finset.Ico (X : ℤ) (2 * (X : ℤ)) ∪ Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))
      (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊) (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤
        C_1a * (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * Y ^ (-σ) := by
    intro X hX Y hY Shell
    classical
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hY_pos : 0 < Y := by linarith
    have hY_ge2 : 2 ≤ Y := by linarith
    let E_X : ℕ := ⌊lam⁻¹ * Real.log (4 * (X : ℝ)) * Real.logb 2 (Amax : ℝ)⌋₊
    let ℓ0 : ℕ := Nat.log b ⌊Y⌋₊
    let Lmax : ℕ := Nat.log b (4 * X) + 1
    let Exc : ℕ → ℤ → Prop := fun ℓ m => ∀ i : ℕ, 1 ≤ i → i ≤ ℓ → 0 < U m i
    let ExcShell : ℕ → Finset ℤ := fun ℓ =>
      let Z := b ^ ℓ
      @Finset.filter ℤ (fun m => Exc ℓ m ∧ Y < (|m| : ℝ)) (Classical.decPred _)
        (Finset.Ico (Z : ℤ) ((b * Z : ℕ) : ℤ) ∪ Finset.Ioc (-((b * Z : ℕ) : ℤ)) (-(Z : ℤ)))
    let FibOf : ℤ → Finset ℤ := fun m =>
      @Finset.filter ℤ (fun n => ∃ j : ℕ, isRec n j ∧ T^[j] n = m) (Classical.decPred _) Shell
    have hcover : @Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊)
          (Classical.decPred _) Shell ⊆
        (Finset.Icc ℓ0 Lmax).biUnion fun ℓ => (ExcShell ℓ).biUnion FibOf := by
      intro n hn
      simp only [Finset.mem_filter] at hn
      obtain ⟨hnS, hstay⟩ := hn
      by_contra hnot
      -- If `n` hits no `m ∈ ExcShell ℓ` (`ℓ0 ≤ ℓ ≤ Lmax`) at a record time, stopping forces `|T^[j] n| ≤ Y`
      have hstep : ∀ j : ℕ, isRec n j → Y < (|T^[j] n| : ℝ) →
          (j : ℝ) ≤ lam⁻¹ * Real.log (4 * (X : ℝ) / (|T^[j] n| : ℝ)) ∧
          ∃ j' : ℕ, j < j' ∧ isRec n j' ∧ (j' : ℝ) ≤ (j : ℝ) + Real.logb (b : ℝ) (|T^[j] n| : ℝ) := by
        intro j hjrec hmY
        set m : ℤ := T^[j] n
        have hm_ge2H : 2 * H_lam + 2 ≤ (|m| : ℝ) := le_trans hY hmY.le
        have htm := (hPart2 X hX m hm_ge2H).1 n hnS j hjrec rfl
        refine ⟨htm.2, ?_⟩
        have hm_nat_pos : 1 ≤ m.natAbs := by
          have : (2 : ℝ) ≤ (|m| : ℝ) := by linarith
          have h2 : (2 : ℤ) ≤ |m| := by exact_mod_cast this
          have h3 : (m.natAbs : ℤ) = |m| := Int.natCast_natAbs m
          omega
        have hm_le_4X : m.natAbs ≤ 4 * X := by
          have h1 := htm.2
          have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ) / (|m| : ℝ)) := by
            have hlj : 0 ≤ lam * (j : ℝ) := mul_nonneg hlam.le (Nat.cast_nonneg j)
            have hmul := mul_le_mul_of_nonneg_left h1 hlam.le
            rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at hmul
            linarith
          have hdiv_ge1 : (1 : ℝ) ≤ 4 * (X : ℝ) / (|m| : ℝ) := by
            by_contra hlt; push Not at hlt
            have := Real.log_neg (div_pos (by positivity) (by linarith)) hlt; linarith
          have hm_r : (|m| : ℝ) ≤ 4 * (X : ℝ) := (one_le_div (by linarith)).mp hdiv_ge1
          have hm_abs_eq : (m.natAbs : ℝ) = (|m| : ℝ) := by
            have h : ((m.natAbs : ℤ) : ℝ) = ((|m| : ℤ) : ℝ) :=
              congrArg (Int.cast : ℤ → ℝ) (Int.natCast_natAbs m)
            simpa using h
          exact_mod_cast (hm_abs_eq.symm ▸ hm_r)
        let ℓ : ℕ := Nat.log b m.natAbs
        have hℓ_lo : ℓ0 ≤ ℓ := by
          apply Nat.log_mono_right
          have hfl : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hY_pos.le
          have hm_abs_eq : (m.natAbs : ℝ) = (|m| : ℝ) := by
            have h : ((m.natAbs : ℤ) : ℝ) = ((|m| : ℤ) : ℝ) :=
              congrArg (Int.cast : ℤ → ℝ) (Int.natCast_natAbs m)
            simpa using h
          have : (⌊Y⌋₊ : ℝ) < (m.natAbs : ℝ) := lt_of_le_of_lt hfl (hm_abs_eq.symm ▸ hmY)
          exact_mod_cast this.le
        have hℓ_hi : ℓ ≤ Lmax := le_trans (Nat.log_mono_right hm_le_4X) (Nat.le_succ _)
        have hbl_le : b ^ ℓ ≤ m.natAbs := Nat.pow_log_le_self b (by omega)
        have hm_lt_bl1 : m.natAbs < b * b ^ ℓ := by
          rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by omega) m.natAbs
        have hm_in_shell : m ∈ Finset.Ico ((b ^ ℓ : ℕ) : ℤ) ((b * b ^ ℓ : ℕ) : ℤ) ∪
            Finset.Ioc (-((b * b ^ ℓ : ℕ) : ℤ)) (-((b ^ ℓ : ℕ) : ℤ)) := by
          by_cases hm0 : 0 ≤ m
          · apply Finset.mem_union_left
            rw [Finset.mem_Ico]; omega
          · apply Finset.mem_union_right
            rw [Finset.mem_Ioc]; omega
        have hnot_exc : ¬ Exc ℓ m := by
          intro hexc
          apply hnot
          refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_Icc.mpr ⟨hℓ_lo, hℓ_hi⟩, ?_⟩
          refine Finset.mem_biUnion.mpr ⟨m, ?_, ?_⟩
          · simp only [ExcShell, Finset.mem_filter]; exact ⟨hm_in_shell, hexc, hmY⟩
          · simp only [FibOf, Finset.mem_filter]; exact ⟨hnS, j, hjrec, rfl⟩
        -- Since `¬ Exc ℓ m`, choose a minimizer `i_star ∈ Finset.Icc 1 ℓ` of `U m i`
        simp only [Exc, not_forall, not_lt] at hnot_exc
        obtain ⟨i0, hi0_1, hi0_le, hi0_U⟩ := hnot_exc
        have hIcc_ne : (Finset.Icc 1 ℓ).Nonempty := ⟨i0, Finset.mem_Icc.mpr ⟨hi0_1, hi0_le⟩⟩
        obtain ⟨i_star, hi_mem, hi_min⟩ := Finset.exists_min_image (Finset.Icc 1 ℓ) (U m) hIcc_ne
        have hi1 : 1 ≤ i_star := (Finset.mem_Icc.mp hi_mem).1
        have hiℓ : i_star ≤ ℓ := (Finset.mem_Icc.mp hi_mem).2
        have hU_star_le0 : U m i_star ≤ 0 :=
          (hi_min i0 (Finset.mem_Icc.mpr ⟨hi0_1, hi0_le⟩)).trans hi0_U
        refine ⟨j + i_star, by omega, ?_, ?_⟩
        · intro k hk
          by_cases hkj : k < j
          · rw [hU_add n j i_star]
            linarith [hjrec k hkj]
          · have hk_eq : k = j + (k - j) := by omega
            rw [hk_eq, hU_add n j i_star, hU_add n j (k - j)]
            by_cases h0 : k - j = 0
            · rw [h0]; simp only [U, S, Finset.sum_range_zero, Nat.cast_zero, mul_zero, add_zero]
              linarith
            · have := hi_min (k - j) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
              linarith
        · have hℓ_log : (ℓ : ℝ) ≤ Real.logb (b : ℝ) (|m| : ℝ) := by
            have h1 : (b : ℝ) ^ (ℓ : ℝ) ≤ (|m| : ℝ) := by
              rw [Real.rpow_natCast]
              have hm_abs_eq : (m.natAbs : ℝ) = (|m| : ℝ) := by
                have h : ((m.natAbs : ℤ) : ℝ) = ((|m| : ℤ) : ℝ) :=
                  congrArg (Int.cast : ℤ → ℝ) (Int.natCast_natAbs m)
                simpa using h
              rw [← hm_abs_eq]; exact_mod_cast hbl_le
            have h2 := Real.logb_le_logb_of_le hb_gt1 (by positivity) h1
            rwa [Real.logb_rpow hb_r_pos hb_gt1.ne'] at h2
          push_cast
          have : (i_star : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hiℓ
          linarith
      obtain ⟨j, _, hjN, hjY⟩ := signed_shell_exceptional_count_and_record_stopping.2
        b hb (by linarith : (1 / 4 : ℝ) ≤ (X : ℝ)) (by linarith : (1 : ℝ) ≤ Y) hlam hlam_lt
        (fun k => T^[k] n) (isRec n) (fun _ hi => absurd hi (Nat.not_lt_zero _)) hstep
      have hgt : ⌊Y⌋ < |T^[j] n| := hstay j hjN
      have hgt_r : Y < (|T^[j] n| : ℝ) := by
        have h1 : (⌊Y⌋ : ℝ) + 1 ≤ (|T^[j] n| : ℝ) := by exact_mod_cast (by omega : ⌊Y⌋ + 1 ≤ |T^[j] n|)
        linarith [Int.lt_floor_add_one Y]
      linarith
    have hExc_card : ∀ ℓ : ℕ, ((ExcShell ℓ).card : ℝ) ≤
        2 * (L : ℝ) * (vmax / vmin) * ((b ^ ℓ : ℕ) : ℝ) ^ (1 - σ) := by
      intro ℓ
      have hsub : ExcShell ℓ ⊆ @Finset.filter ℤ (Exc ℓ) (Classical.decPred _)
          (Finset.Ico ((b ^ ℓ : ℕ) : ℤ) ((b * b ^ ℓ : ℕ) : ℤ) ∪
            Finset.Ioc (-((b * b ^ ℓ : ℕ) : ℤ)) (-((b ^ ℓ : ℕ) : ℤ))) := by
        intro m hm
        simp only [ExcShell, Finset.mem_filter] at hm ⊢
        exact ⟨hm.1, hm.2.1⟩
      have hper : ∀ m1 m2 : ℤ,
          m1 % ((L * b ^ ℓ : ℕ) : ℤ) = m2 % ((L * b ^ ℓ : ℕ) : ℤ) → (Exc ℓ m1 ↔ Exc ℓ m2) := by
        intro m1 m2 hmod
        have hU := (hPart1 ℓ).1 m1 m2 hmod
        constructor <;> intro h i hi1 hiℓ
        · rw [← hU i hiℓ]; exact h i hi1 hiℓ
        · rw [hU i hiℓ]; exact h i hi1 hiℓ
      have hmark : ∀ x : Fin (L * b ^ ℓ), Exc ℓ (x.val : ℤ) → 1 ≤ Real.exp (t * U (x.val : ℤ) ℓ) := by
        intro x hx
        apply Real.one_le_exp
        by_cases hℓ0 : ℓ = 0
        · subst hℓ0; simp [U, S]
        · exact mul_nonneg ht.le (hx ℓ (by omega) le_rfl).le
      have hcnt := signed_shell_exceptional_count_and_record_stopping.1 b L ℓ hb hL hbL
        (Exc ℓ) (fun x => U (x.val : ℤ) ℓ) ht (div_nonneg (by linarith) hvmin.le)
        hper hmark (hPart1 ℓ).2
      exact le_trans (by exact_mod_cast Finset.card_le_card hsub) hcnt
    have hEX_le : ((E_X + 1 : ℕ) : ℝ) ≤ C_E * (1 + Real.log (X : ℝ)) := by
      have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
      have hlogA_nn : 0 ≤ Real.logb 2 (Amax : ℝ) :=
        Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ Amax))
      have hE_le : (E_X : ℝ) ≤ lam⁻¹ * Real.log (4 * (X : ℝ)) * Real.logb 2 (Amax : ℝ) :=
        Nat.floor_le (mul_nonneg (mul_nonneg (inv_nonneg.mpr hlam.le)
          (Real.log_nonneg (by linarith))) hlogA_nn)
      have hlog4X : Real.log (4 * (X : ℝ)) ≤ (1 + Real.log 4) * (1 + Real.log (X : ℝ)) := by
        rw [Real.log_mul (by norm_num) hX_pos.ne']
        have hln4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left hlog4X (mul_nonneg (inv_nonneg.mpr hlam.le) hlogA_nn)
      have h1 : lam⁻¹ * Real.log (4 * (X : ℝ)) * Real.logb 2 (Amax : ℝ) ≤
          (lam⁻¹ * Real.logb 2 (Amax : ℝ) * (1 + Real.log 4)) * (1 + Real.log (X : ℝ)) := by
        linarith [show lam⁻¹ * Real.logb 2 (Amax : ℝ) * Real.log (4 * (X : ℝ)) =
          lam⁻¹ * Real.log (4 * (X : ℝ)) * Real.logb 2 (Amax : ℝ) by ring,
          show lam⁻¹ * Real.logb 2 (Amax : ℝ) * ((1 + Real.log 4) * (1 + Real.log (X : ℝ))) =
          (lam⁻¹ * Real.logb 2 (Amax : ℝ) * (1 + Real.log 4)) * (1 + Real.log (X : ℝ)) by ring]
      push_cast; dsimp only [C_E]; nlinarith
    have hEX_pow : ((E_X + 1 : ℕ) : ℝ) ^ r ≤ C_E ^ r * (1 + Real.log (X : ℝ)) ^ r := by
      calc ((E_X + 1 : ℕ) : ℝ) ^ r ≤ (C_E * (1 + Real.log (X : ℝ))) ^ r :=
            pow_le_pow_left₀ (by positivity) hEX_le r
        _ = C_E ^ r * (1 + Real.log (X : ℝ)) ^ r := mul_pow _ _ _
    have hshell_ℓ : ∀ ℓ : ℕ,
        (((ExcShell ℓ).biUnion FibOf).card : ℝ) ≤
          24 * (L : ℝ) * (vmax / vmin) * (8 * H_lam + 4) * C_E ^ r *
            (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * ((b : ℝ) ^ (-σ)) ^ ℓ := by
      intro ℓ
      have hCE_nn : 0 ≤ C_E := by
        dsimp only [C_E]
        have h1 : 0 ≤ Real.logb 2 (Amax : ℝ) :=
          Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ Amax))
        have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        positivity
      have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
      have hbl_pos : (0 : ℝ) < ((b ^ ℓ : ℕ) : ℝ) := by positivity
      have hfib_m : ∀ m ∈ ExcShell ℓ,
          ((FibOf m).card : ℝ) ≤
            12 * (8 * H_lam + 4) * C_E ^ r * (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) / ((b ^ ℓ : ℕ) : ℝ) := by
        intro m hm
        simp only [ExcShell, Finset.mem_filter] at hm
        have hm_ge2H : 2 * H_lam + 2 ≤ (|m| : ℝ) := le_trans hY hm.2.2.le
        have hbl_le_m : ((b ^ ℓ : ℕ) : ℝ) ≤ (|m| : ℝ) := by
          rcases Finset.mem_union.mp hm.1 with hp | hng
          · have h1 := (Finset.mem_Ico.mp hp).1
            have : ((b ^ ℓ : ℕ) : ℤ) ≤ |m| := le_trans h1 (le_abs_self m)
            exact_mod_cast this
          · have h2 := (Finset.mem_Ioc.mp hng).2
            have : ((b ^ ℓ : ℕ) : ℤ) ≤ |m| := by
              have : ((b ^ ℓ : ℕ) : ℤ) ≤ -m := by omega
              exact le_trans this (neg_le_abs m)
            exact_mod_cast this
        have hm_abs_pos : (0 : ℝ) < (|m| : ℝ) := lt_of_lt_of_le hbl_pos hbl_le_m
        have h2 := (hPart2 X hX m hm_ge2H).2
        have hdiv : (X : ℝ) / (|m| : ℝ) ≤ (X : ℝ) / ((b ^ ℓ : ℕ) : ℝ) :=
          div_le_div_of_nonneg_left hX_pos.le hbl_pos hbl_le_m
        calc ((FibOf m).card : ℝ)
            ≤ 12 * (8 * H_lam + 4) * ((E_X + 1 : ℕ) : ℝ) ^ r * (X : ℝ) / (|m| : ℝ) := h2
          _ = (12 * (8 * H_lam + 4) * ((E_X + 1 : ℕ) : ℝ) ^ r) * ((X : ℝ) / (|m| : ℝ)) := by ring
          _ ≤ (12 * (8 * H_lam + 4) * (C_E ^ r * (1 + Real.log (X : ℝ)) ^ r)) *
                ((X : ℝ) / ((b ^ ℓ : ℕ) : ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hEX_pow (by positivity)) hdiv
                (div_nonneg hX_pos.le hm_abs_pos.le) (by positivity)
          _ = 12 * (8 * H_lam + 4) * C_E ^ r * (1 + Real.log (X : ℝ)) ^ r *
                (X : ℝ) / ((b ^ ℓ : ℕ) : ℝ) := by ring
      have hpow_cancel : ((b ^ ℓ : ℕ) : ℝ) ^ (1 - σ) / ((b ^ ℓ : ℕ) : ℝ) = ((b : ℝ) ^ (-σ)) ^ ℓ := by
        rw [Real.rpow_sub hbl_pos, Real.rpow_one, div_div_cancel_left' hbl_pos.ne',
          Nat.cast_pow, ← Real.rpow_natCast (b : ℝ) ℓ, ← Real.rpow_mul hb_r_pos.le,
          ← Real.rpow_neg hb_r_pos.le, ← Real.rpow_natCast ((b : ℝ) ^ (-σ)) ℓ,
          ← Real.rpow_mul hb_r_pos.le]
        congr 1; ring
      calc (((ExcShell ℓ).biUnion FibOf).card : ℝ)
          ≤ ∑ m ∈ ExcShell ℓ, ((FibOf m).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
        _ ≤ ∑ _m ∈ ExcShell ℓ, (12 * (8 * H_lam + 4) * C_E ^ r * (1 + Real.log (X : ℝ)) ^ r *
              (X : ℝ) / ((b ^ ℓ : ℕ) : ℝ)) := Finset.sum_le_sum hfib_m
        _ = ((ExcShell ℓ).card : ℝ) * (12 * (8 * H_lam + 4) * C_E ^ r * (1 + Real.log (X : ℝ)) ^ r *
              (X : ℝ) / ((b ^ ℓ : ℕ) : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * (L : ℝ) * (vmax / vmin) * ((b ^ ℓ : ℕ) : ℝ) ^ (1 - σ)) *
              (12 * (8 * H_lam + 4) * C_E ^ r * (1 + Real.log (X : ℝ)) ^ r *
                (X : ℝ) / ((b ^ ℓ : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right (hExc_card ℓ) (by positivity)
        _ = 24 * (L : ℝ) * (vmax / vmin) * (8 * H_lam + 4) * C_E ^ r *
              (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * (((b ^ ℓ : ℕ) : ℝ) ^ (1 - σ) / ((b ^ ℓ : ℕ) : ℝ)) := by ring
        _ = 24 * (L : ℝ) * (vmax / vmin) * (8 * H_lam + 4) * C_E ^ r *
              (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * ((b : ℝ) ^ (-σ)) ^ ℓ := by rw [hpow_cancel]
    have hgeom_sum : ∑ ℓ ∈ Finset.Icc ℓ0 Lmax, ((b : ℝ) ^ (-σ)) ^ ℓ ≤
        ((b : ℝ) ^ σ / (1 - (b : ℝ) ^ (-σ))) * Y ^ (-σ) := by
      have hq_pos : 0 < (b : ℝ) ^ (-σ) := Real.rpow_pos_of_pos hb_r_pos _
      have hq_lt1 : (b : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hb_gt1 (by linarith)
      have h1m_pos : 0 < 1 - (b : ℝ) ^ (-σ) := by linarith
      have hIco : Finset.Icc ℓ0 Lmax = Finset.Ico ℓ0 (Lmax + 1) := by ext n; simp
      have hsum_le : ∑ ℓ ∈ Finset.Icc ℓ0 Lmax, ((b : ℝ) ^ (-σ)) ^ ℓ ≤
          ((b : ℝ) ^ (-σ)) ^ ℓ0 / (1 - (b : ℝ) ^ (-σ)) := by
        rw [hIco]; exact geom_sum_Ico_le_of_lt_one hq_pos.le hq_lt1
      have hY_lt : Y < (b : ℝ) * ((b ^ ℓ0 : ℕ) : ℝ) := by
        have h1 : Y < (⌊Y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one Y
        have h2 : ⌊Y⌋₊ + 1 ≤ b ^ (ℓ0 + 1) := Nat.lt_pow_succ_log_self (by omega) ⌊Y⌋₊
        have h3 : (⌊Y⌋₊ : ℝ) + 1 ≤ ((b ^ (ℓ0 + 1) : ℕ) : ℝ) := by exact_mod_cast h2
        rw [pow_succ', Nat.cast_mul] at h3; linarith
      have hpow_ℓ0 : ((b : ℝ) ^ (-σ)) ^ ℓ0 ≤ (b : ℝ) ^ σ * Y ^ (-σ) := by
        have h1 : ((b : ℝ) * ((b ^ ℓ0 : ℕ) : ℝ)) ^ (-σ) ≤ Y ^ (-σ) :=
          Real.rpow_le_rpow_of_nonpos hY_pos hY_lt.le (by linarith)
        rw [Real.mul_rpow hb_r_pos.le (by positivity), Nat.cast_pow,
          ← Real.rpow_natCast (b : ℝ) ℓ0, ← Real.rpow_mul hb_r_pos.le,
          show (ℓ0 : ℝ) * (-σ) = (-σ) * (ℓ0 : ℝ) by ring, Real.rpow_mul hb_r_pos.le,
          Real.rpow_natCast] at h1
        have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos hb_r_pos σ).le
        rw [← mul_assoc, ← Real.rpow_add hb_r_pos, add_neg_cancel, Real.rpow_zero, one_mul] at hmul
        exact hmul
      calc ∑ ℓ ∈ Finset.Icc ℓ0 Lmax, ((b : ℝ) ^ (-σ)) ^ ℓ
          ≤ ((b : ℝ) ^ (-σ)) ^ ℓ0 / (1 - (b : ℝ) ^ (-σ)) := hsum_le
        _ ≤ ((b : ℝ) ^ σ * Y ^ (-σ)) / (1 - (b : ℝ) ^ (-σ)) :=
            div_le_div_of_nonneg_right hpow_ℓ0 h1m_pos.le
        _ = ((b : ℝ) ^ σ / (1 - (b : ℝ) ^ (-σ))) * Y ^ (-σ) := by ring
    calc (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊)
            (Classical.decPred _) Shell).card : ℕ) : ℝ)
        ≤ ∑ ℓ ∈ Finset.Icc ℓ0 Lmax, (((ExcShell ℓ).biUnion FibOf).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le
      _ ≤ ∑ ℓ ∈ Finset.Icc ℓ0 Lmax,
            (24 * (L : ℝ) * (vmax / vmin) * (8 * H_lam + 4) * C_E ^ r *
              (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * ((b : ℝ) ^ (-σ)) ^ ℓ) :=
          Finset.sum_le_sum fun ℓ _ => hshell_ℓ ℓ
      _ = (24 * (L : ℝ) * (vmax / vmin) * (8 * H_lam + 4) * C_E ^ r *
            (1 + Real.log (X : ℝ)) ^ r * (X : ℝ)) *
            ∑ ℓ ∈ Finset.Icc ℓ0 Lmax, ((b : ℝ) ^ (-σ)) ^ ℓ := (Finset.mul_sum _ _ _).symm
      _ ≤ (24 * (L : ℝ) * (vmax / vmin) * (8 * H_lam + 4) * C_E ^ r *
            (1 + Real.log (X : ℝ)) ^ r * (X : ℝ)) *
            (((b : ℝ) ^ σ / (1 - (b : ℝ) ^ (-σ))) * Y ^ (-σ)) :=
          mul_le_mul_of_nonneg_left hgeom_sum (by
            have hlogX_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX_ge1
            have hCE_nn : 0 ≤ C_E := by
              dsimp only [C_E]
              have h1 : 0 ≤ Real.logb 2 (Amax : ℝ) :=
                Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ Amax))
              have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
              positivity
            have hvmax_pos : 0 < vmax := lt_of_lt_of_le hvmin hvmax
            positivity)
      _ = C_1a * (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * Y ^ (-σ) := by dsimp only [C_1a]; ring
  -- Part 4: Small-Y extension for all `Y ≥ 1`
  refine ⟨hPart1, hPart2, hPart3, fun X hX Y hY1 => ?_⟩
  intro Shell
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hX_ge1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hY_pos : 0 < Y := by linarith
  have hlog_ge1 : (1 : ℝ) ≤ (1 + Real.log (X : ℝ)) ^ r :=
    one_le_pow₀ (by linarith [Real.log_nonneg hX_ge1])
  by_cases hY_ge : 2 * H_lam + 2 ≤ Y
  · exact (hPart3 X hX Y hY_ge).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) hX_pos.le)
        (Real.rpow_pos_of_pos hY_pos (-σ)).le)
  · push Not at hY_ge
    have hcard_le : (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊)
          (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
      have h1 := Finset.card_le_card (@Finset.filter_subset ℤ
        (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊) (Classical.decPred _) Shell)
      have h2 : Shell.card ≤ (Finset.Ico (X : ℤ) (2 * (X : ℤ))).card +
          (Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))).card := Finset.card_union_le _ _
      have h3 : (Finset.Ico (X : ℤ) (2 * (X : ℤ))).card = X := by rw [Int.card_Ico]; omega
      have h4 : (Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))).card = X := by rw [Int.card_Ioc]; omega
      have h5 : Shell.card ≤ 2 * X := by omega
      exact_mod_cast h1.trans h5
    have h1_le : (1 : ℝ) ≤ (2 * H_lam + 2) ^ σ * Y ^ (-σ) := by
      rw [Real.rpow_neg hY_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hY_pos σ)]
      exact Real.rpow_le_rpow hY_pos.le hY_ge.le hσ.le
    calc (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊)
            (Classical.decPred _) Shell).card : ℕ) : ℝ)
        ≤ 2 * (X : ℝ) := hcard_le
      _ ≤ 2 * (X : ℝ) * ((2 * H_lam + 2) ^ σ * Y ^ (-σ)) := by nlinarith
      _ = (2 * (2 * H_lam + 2) ^ σ) * 1 * (X : ℝ) * Y ^ (-σ) := by ring
      _ ≤ K_1a * (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * Y ^ (-σ) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul (le_max_right _ _) hlog_ge1 zero_le_one (le_trans (by positivity) (le_max_right _ _)))
              hX_pos.le)
            (Real.rpow_pos_of_pos hY_pos (-σ)).le

/-! ## 2. Theorem 1(b): Complete Signed Conditional Transport -/

private theorem signedHarmonic_nonneg_and_dominates {X' : ℕ} (hX' : 1 ≤ X') (P : ℤ → Prop) :
    let Shell : Finset ℤ := Finset.Ico (X' : ℤ) (2 * (X' : ℤ)) ∪ Finset.Ioc (-(2 * (X' : ℤ))) (-(X' : ℤ))
    let wH : ℤ → ℝ := fun n => (1 / (|n| : ℝ)) / (∑ m ∈ Shell, (1 / (|m| : ℝ)))
    (∀ n ∈ Shell, 0 ≤ wH n) ∧
    (((@Finset.filter ℤ P (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤
      4 * (X' : ℝ) * ∑ n ∈ Shell, @ite ℝ (P n) (Classical.propDecidable _) (wH n) 0 := by
  intro Shell wH
  have hX'_pos : (0 : ℝ) < (X' : ℝ) := by exact_mod_cast hX'
  have hmem_abs : ∀ m ∈ Shell, (X' : ℝ) ≤ (|m| : ℝ) ∧ (|m| : ℝ) ≤ 2 * (X' : ℝ) := by
    intro m hm
    rcases Finset.mem_union.mp hm with hp | hng
    · have h1 := (Finset.mem_Ico.mp hp).1; have h2 := (Finset.mem_Ico.mp hp).2
      have habs : (|m| : ℝ) = (m : ℝ) := by
        have : (0 : ℤ) ≤ m := by omega
        exact_mod_cast abs_of_nonneg this
      rw [habs]; exact ⟨by exact_mod_cast h1, by exact_mod_cast h2.le⟩
    · have h1 := (Finset.mem_Ioc.mp hng).1; have h2 := (Finset.mem_Ioc.mp hng).2
      have habs : (|m| : ℝ) = -(m : ℝ) := by
        have : m ≤ 0 := by omega
        exact_mod_cast abs_of_nonpos this
      rw [habs]
      have h1r : -(2 * (X' : ℝ)) < (m : ℝ) := by exact_mod_cast h1
      have h2r : (m : ℝ) ≤ -(X' : ℝ) := by exact_mod_cast h2
      exact ⟨by linarith, by linarith⟩
  have hZ_pos : 0 < ∑ m ∈ Shell, (1 / (|m| : ℝ)) := by
    refine Finset.sum_pos (fun m hm => one_div_pos.mpr (lt_of_lt_of_le hX'_pos (hmem_abs m hm).1))
      ⟨(X' : ℤ), Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)⟩
  have hShell_card : Shell.card ≤ 2 * X' := by
    have h1 : Shell.card ≤ (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))).card +
        (Finset.Ioc (-(2 * (X' : ℤ))) (-(X' : ℤ))).card := Finset.card_union_le _ _
    have h2 : (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))).card = X' := by rw [Int.card_Ico]; omega
    have h3 : (Finset.Ioc (-(2 * (X' : ℤ))) (-(X' : ℤ))).card = X' := by rw [Int.card_Ioc]; omega
    omega
  have hZ_le_2 : ∑ m ∈ Shell, (1 / (|m| : ℝ)) ≤ 2 := by
    calc ∑ m ∈ Shell, (1 / (|m| : ℝ))
        ≤ ∑ _m ∈ Shell, (1 / (X' : ℝ)) :=
          Finset.sum_le_sum fun m hm => one_div_le_one_div_of_le hX'_pos (hmem_abs m hm).1
      _ = (Shell.card : ℝ) * (1 / (X' : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 * (X' : ℝ)) * (1 / (X' : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hShell_card) (by positivity)
      _ = 2 := by field_simp [hX'_pos.ne']
  have hw_ge : ∀ n ∈ Shell, 1 / (4 * (X' : ℝ)) ≤ wH n := by
    intro n hn
    have h1 : 1 / (2 * (X' : ℝ)) ≤ 1 / (|n| : ℝ) :=
      one_div_le_one_div_of_le (lt_of_lt_of_le hX'_pos (hmem_abs n hn).1) (hmem_abs n hn).2
    dsimp only [wH]
    calc 1 / (4 * (X' : ℝ)) = (1 / (2 * (X' : ℝ))) / 2 := by ring
      _ ≤ (1 / (|n| : ℝ)) / 2 := div_le_div_of_nonneg_right h1 (by norm_num)
      _ ≤ (1 / (|n| : ℝ)) / (∑ m ∈ Shell, (1 / (|m| : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) hZ_pos hZ_le_2
  refine ⟨fun n hn => le_trans (by positivity) (hw_ge n hn), ?_⟩
  rw [Finset.mul_sum]
  have hcard_eq : (((@Finset.filter ℤ P (Classical.decPred _) Shell).card : ℕ) : ℝ) =
      ∑ n ∈ Shell, @ite ℝ (P n) (Classical.propDecidable _) 1 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => by by_cases h : P n <;> simp [h]
  rw [hcard_eq]
  refine Finset.sum_le_sum fun n hn => ?_
  by_cases h : P n
  · simp only [h, ↓reduceIte]
    have hmul := mul_le_mul_of_nonneg_left (hw_ge n hn) (by positivity : (0 : ℝ) ≤ 4 * (X' : ℝ))
    have hcan : 4 * (X' : ℝ) * (1 / (4 * (X' : ℝ))) = 1 := mul_one_div_cancel (by positivity)
    linarith
  · simp [h]

private theorem signed_one_step_transfer (T : ℤ → ℤ) {Y v : ℤ} (hYv : Y ≤ v)
    (k t : ℕ) (suppA suppB : Finset ℤ) (wA wB : ℤ → ℝ)
    (hwA : ∀ n ∈ suppA, 0 ≤ wA n) (hwB : ∀ n ∈ suppB, 0 ≤ wB n)
    {C_dom err_TV err_late : ℝ} (hC : 0 ≤ C_dom)
    (hTV : pushforwardProb T v suppA wA
        {o : Option ℤ | match o with | none => True | some m => staysAbove T Y t m} ≤
      C_dom * pushforwardProb T v suppB wB
        {o : Option ℤ | match o with | none => True | some m => staysAbove T Y t m} + err_TV)
    (hLate : ∑ n ∈ suppA, @ite ℝ (staysAbove T v k n) (Classical.propDecidable _) (wA n) 0 ≤
      err_late) :
    ∑ n ∈ suppA, @ite ℝ (staysAbove T Y (k + t) n) (Classical.propDecidable _) (wA n) 0 ≤
      C_dom * (∑ n ∈ suppB, @ite ℝ (staysAbove T Y t n) (Classical.propDecidable _) (wB n) 0) +
        err_TV + err_late := by
  let E : Set (Option ℤ) := {o | match o with | none => True | some m => staysAbove T Y t m}
  have hA_le : ∑ n ∈ suppA, @ite ℝ (staysAbove T Y (k + t) n) (Classical.propDecidable _) (wA n) 0 ≤
      pushforwardProb T v suppA wA E +
        ∑ n ∈ suppA, @ite ℝ (staysAbove T v k n) (Classical.propDecidable _) (wA n) 0 := by
    unfold pushforwardProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    have hwn := hwA n hn
    by_cases hstay : staysAbove T Y (k + t) n
    · rw [if_pos hstay]
      by_cases hex : ∃ j : ℕ, |T^[j] n| ≤ v
      · let L : ℕ := @Nat.find (fun j : ℕ => |T^[j] n| ≤ v) (Classical.decPred _) hex
        have hfl : firstLanding T v n = some (T^[L] n) := by unfold firstLanding; rw [dif_pos hex]
        by_cases hLk : L ≤ k
        · have hmem : firstLanding T v n ∈ E := by
            rw [hfl]
            exact (transport_landing_event_and_tower_bound.1 T Y v k t L n hYv).1 hLk hstay
          rw [if_pos hmem]; split_ifs <;> linarith
        · have hlate_n : staysAbove T v k n := fun j hj => by
            have hnot := @Nat.find_min (fun j : ℕ => |T^[j] n| ≤ v) (Classical.decPred _) hex j (by omega)
            linarith
          rw [if_pos hlate_n]; split_ifs <;> linarith
      · have hfl : firstLanding T v n = none := by unfold firstLanding; rw [dif_neg hex]
        have hmem : firstLanding T v n ∈ E := by rw [hfl]; trivial
        rw [if_pos hmem]; split_ifs <;> linarith
    · rw [if_neg hstay]; split_ifs <;> linarith
  have hB_le : pushforwardProb T v suppB wB E ≤
      ∑ n ∈ suppB, @ite ℝ (staysAbove T Y t n) (Classical.propDecidable _) (wB n) 0 := by
    unfold pushforwardProb
    refine Finset.sum_le_sum fun n hn => ?_
    have hwn := hwB n hn
    by_cases hmem : firstLanding T v n ∈ E
    · rw [if_pos hmem]
      have hstayB : staysAbove T Y t n := by
        by_cases hex : ∃ j : ℕ, |T^[j] n| ≤ v
        · let L : ℕ := @Nat.find (fun j : ℕ => |T^[j] n| ≤ v) (Classical.decPred _) hex
          have hfl : firstLanding T v n = some (T^[L] n) := by unfold firstLanding; rw [dif_pos hex]
          rw [hfl] at hmem
          have hpre : ∀ i < L, v < |T^[i] n| := fun i hi => by
            have hnot := @Nat.find_min (fun j : ℕ => |T^[j] n| ≤ v) (Classical.decPred _) hex i hi
            linarith
          exact (transport_landing_event_and_tower_bound.1 T Y v k t L n hYv).2 hpre hmem
        · intro j _
          have hnot : ¬ |T^[j] n| ≤ v := fun hj => hex ⟨j, hj⟩
          linarith
      rw [if_pos hstayB]
    · rw [if_neg hmem]; split_ifs <;> linarith
  linarith [mul_le_mul_of_nonneg_left hB_le hC]

private theorem bernoulli_ge_one_add_ext {α : ℝ} (hα : 1 < α) (n : ℕ) :
    1 + (n : ℝ) * (α - 1) ≤ α ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]; push_cast
    have h1 := mul_le_mul_of_nonneg_right ih (by linarith : 0 ≤ α)
    have h2 : 0 ≤ (n : ℝ) * ((α - 1) * (α - 1)) := by positivity
    linarith

private theorem rpow_neg_late_bound_ext {Y : ℤ} (hY : 1 ≤ Y)
    {α c_late δ η v : ℝ} (hα : 1 < α) (hc_late : 0 < c_late) (hδ : 0 < δ) (hη : 0 < η)
    (hv : (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) ≤ v) :
    let m_late : ℕ := ⌈δ / η⌉₊
    v ^ (-c_late) ≤ ((m_late.factorial : ℝ) * (α / c_late) ^ m_late) * (Y : ℝ) ^ (-δ) := by
  intro m_late
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hα_pos : 0 < α := by linarith
  have hB_pos : (0 : ℝ) < (Y : ℝ) ^ η := Real.rpow_pos_of_pos hY_pos η
  have hZinv_pos : 0 < (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) :=
    Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hv_pos : 0 < v := lt_of_lt_of_le hZinv_pos hv
  let t : ℝ := (c_late / α) * (Y : ℝ) ^ η
  have ht_pos : 0 < t := mul_pos (div_pos hc_late hα_pos) hB_pos
  have hlogv_ge : (Y : ℝ) ^ η / α ≤ Real.log v := by
    have h1 := Real.log_le_log hZinv_pos hv
    rw [Real.log_rpow (Real.exp_pos _), Real.log_exp] at h1
    linarith [show (1 / α) * (Y : ℝ) ^ η = (Y : ℝ) ^ η / α by ring]
  have hcl_ge : t ≤ c_late * Real.log v := by
    have h1 := mul_le_mul_of_nonneg_left hlogv_ge hc_late.le
    dsimp only [t]; linarith [show c_late * ((Y : ℝ) ^ η / α) = (c_late / α) * (Y : ℝ) ^ η by ring]
  have hv_exp : v ^ (-c_late) ≤ (Real.exp t)⁻¹ := by
    rw [Real.rpow_def_of_pos hv_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hfact_pos : (0 : ℝ) < (m_late.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m_late)
  have hpow_exp : t ^ m_late / (m_late.factorial : ℝ) ≤ Real.exp t := by
    have h1 : t ^ m_late / (m_late.factorial : ℝ) ≤ ∑ k ∈ Finset.range (m_late + 1), t ^ k / (k.factorial : ℝ) :=
      Finset.single_le_sum (f := fun k => t ^ k / (k.factorial : ℝ))
        (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m_late))
    exact h1.trans (Real.sum_le_exp_of_nonneg ht_pos.le (m_late + 1))
  have hinv_exp : (Real.exp t)⁻¹ ≤ (m_late.factorial : ℝ) / t ^ m_late := by
    have h3 := inv_anti₀ (div_pos (pow_pos ht_pos m_late) hfact_pos) hpow_exp
    rwa [inv_div] at h3
  have hm_eta : δ ≤ (m_late : ℝ) * η := (div_le_iff₀ hη).mp (Nat.le_ceil (δ / η))
  have hY_pow : ((Y : ℝ) ^ η) ^ (-(m_late : ℝ)) ≤ (Y : ℝ) ^ (-δ) := by
    rw [← Real.rpow_mul hY_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith)
  have halg : (m_late.factorial : ℝ) / t ^ m_late =
      ((m_late.factorial : ℝ) * (α / c_late) ^ m_late) * ((Y : ℝ) ^ η) ^ (-(m_late : ℝ)) := by
    dsimp only [t]
    rw [mul_pow, Real.rpow_neg hB_pos.le, Real.rpow_natCast, div_pow, ← div_eq_mul_inv]
    have hca : c_late ^ m_late ≠ 0 := pow_ne_zero m_late hc_late.ne'
    have hαm : α ^ m_late ≠ 0 := pow_ne_zero m_late hα_pos.ne'
    have hBm : ((Y : ℝ) ^ η) ^ m_late ≠ 0 := pow_ne_zero m_late hB_pos.ne'
    field_simp [hca, hαm, hBm]
    rw [← mul_pow, mul_div_cancel₀ _ hc_late.ne']
  calc v ^ (-c_late) ≤ (Real.exp t)⁻¹ := hv_exp
    _ ≤ (m_late.factorial : ℝ) / t ^ m_late := hinv_exp
    _ = ((m_late.factorial : ℝ) * (α / c_late) ^ m_late) * ((Y : ℝ) ^ η) ^ (-(m_late : ℝ)) := halg
    _ ≤ ((m_late.factorial : ℝ) * (α / c_late) ^ m_late) * (Y : ℝ) ^ (-δ) :=
        mul_le_mul_of_nonneg_left hY_pow (by positivity)

private theorem tower_guard_threshold_ext {α η y : ℝ} (hα : 1 < α) (hη : 0 < η)
    (hy : max 2 ((2 * α / η) ^ (2 / η)) ≤ y) :
    y ≤ (Real.exp (y ^ η)) ^ (1 / α) := by
  have hy2 : 2 ≤ y := le_trans (le_max_left _ _) hy
  have hy_pos : 0 < y := by linarith
  have hα_pos : 0 < α := by linarith
  have hlog_le : Real.log y ≤ y ^ η / α := by
    have hhalf_ge : 2 * α / η ≤ y ^ (η / 2) := by
      have h1 : (2 * α / η) ^ (2 / η) ≤ y := le_trans (le_max_right _ _) hy
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ η / 2)
      rw [← Real.rpow_mul (by positivity),
        show (2 / η) * (η / 2) = 1 by field_simp [hη.ne'], Real.rpow_one] at h2
      exact h2
    have hlog_half : Real.log (y ^ (η / 2)) ≤ y ^ (η / 2) :=
      le_trans (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hy_pos _)) (by linarith)
    rw [Real.log_rpow hy_pos] at hlog_half
    have hlog_y : Real.log y ≤ (2 / η) * y ^ (η / 2) := by
      have h2 := mul_le_mul_of_nonneg_left hlog_half (by positivity : 0 ≤ 2 / η)
      have hl : (2 / η) * (η / 2 * Real.log y) = Real.log y := by field_simp [hη.ne']
      linarith
    have hmul : (2 / η) * y ^ (η / 2) ≤ (y ^ (η / 2) / α) * y ^ (η / 2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hy_pos _).le
      rw [le_div_iff₀ hα_pos]; linarith [show (2 / η) * α = 2 * α / η by ring]
    have hsq : (y ^ (η / 2) / α) * y ^ (η / 2) = y ^ η / α := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hy_pos, show η / 2 + η / 2 = η by ring]
    linarith
  rw [← Real.exp_mul, mul_one_div]
  calc y = Real.exp (Real.log y) := (Real.exp_log hy_pos).symm
    _ ≤ Real.exp (y ^ η / α) := Real.exp_le_exp.mpr hlog_le

set_option maxHeartbeats 800000 in
/-- Theorem 1(b) (U1) conditional transport under all hypotheses of Theorem 1(a) (including `b ∣ L` and nonzero
multipliers coprime to `b`) and one-sided `(T)`, with NO `hFinShell`, `hBaseS` or `hYZ` size guard, signed smooth
support `u^α ≤ |n| ≤ u^{α^2}`, signed harmonic shells, exponent gaps `δ + r η ≤ σ` and `0 < δ ≤ η D`, and the bound `K_δ X Y^{-δ}` for all real `X, Y ≥ 1` (all hypotheses: claim C70 of `fidelity.json`). -/
theorem thm1b_complete_conditional_transport
    (T : ℤ → ℤ) (b L : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) (hbL : b ∣ L)
    (a c : ℤ → ℤ) (ha_ne : ∀ x : ℤ, a x ≠ 0) (ha_cop : ∀ x : ℤ, Nat.gcd (a x).natAbs b = 1)
    (ha_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y)
    (hc_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y)
    (hT_aff : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x)
    {C : ℝ} (hC : 0 ≤ C) (hc_bd : ∀ x : ℤ, |(c x : ℝ)| ≤ C)
    (r : ℕ) (P : Fin r → ℕ) (hP : ∀ s : Fin r, 2 ≤ P s) (Amax : ℕ) (hAmax : 2 ≤ Amax)
    (ha_bd : ∀ x : ℤ, (a x).natAbs ≤ Amax)
    (ha_supp : ∀ x : ℤ, ∃ e : Fin r → ℕ, (a x).natAbs = ∏ s : Fin r, (P s) ^ (e s))
    {lam t σ R vmin vmax : ℝ} (hlam : 0 < lam) (hlam_lt : lam < Real.log (b : ℝ))
    (ht : 0 < t) (hσ : 0 < σ) (hR : 0 < R) (hvmin : 0 < vmin) (hvmax : vmin ≤ vmax)
    (v : Fin L → ℝ) (hv_bd : ∀ q : Fin L, vmin ≤ v q ∧ v q ≤ vmax)
    (hMv : ∀ q : Fin L, ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
      ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        v ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩ ≤ R * v q)
    (hSpec : Real.exp (t * lam) * R ≤ (b : ℝ) ^ (-σ))
    {α D C_step C_TV C_late C_H C_w c_late δ η : ℝ}
    (hα : 1 < α) (hD : 0 < D) (hC_step : 0 < C_step) (hC_TV : 0 ≤ C_TV) (hC_late : 0 ≤ C_late)
    (hC_H : 1 ≤ C_H) (hC_w : 0 ≤ C_w) (hc_late : 0 < c_late) (hδ : 0 < δ) (hη : 0 < η)
    (hδ_gap : δ + (r : ℝ) * η ≤ σ) (hδD : δ ≤ η * D)
    (suppS : ℝ → Finset ℤ) (wS : ℝ → ℤ → ℝ) (hwS_nn : ∀ (z : ℝ) (n : ℤ), 0 ≤ wS z n)
    (hSuppS_range : ∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), u ^ α ≤ (|n| : ℝ) ∧ (|n| : ℝ) ≤ u ^ (α ^ (2 : ℕ)))
    (hwS_bound : ∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), wS (u ^ α) n ≤ C_w / ((|n| : ℝ) * Real.log u))
    (hTV : ∀ v : ℝ, 2 ≤ v → ∀ E : Set (Option ℤ),
      pushforwardProb T ⌊v⌋ (suppS (v ^ (α ^ (2 : ℕ)))) (wS (v ^ (α ^ (2 : ℕ)))) E ≤
        pushforwardProb T ⌊v⌋ (suppS (v ^ α)) (wS (v ^ α)) E + C_TV * (Real.log v) ^ (-D))
    (hNarrowSigned : ∀ X' : ℕ, 2 ≤ X' → ∀ E : Set (Option ℤ),
      let x : ℝ := (X' : ℝ) ^ (1 / α)
      let Shell : Finset ℤ := Finset.Ico (X' : ℤ) (2 * (X' : ℤ)) ∪ Finset.Ioc (-(2 * (X' : ℤ))) (-(X' : ℤ))
      let wH : ℤ → ℝ := fun n => (1 / (|n| : ℝ)) / (∑ m ∈ Shell, (1 / (|m| : ℝ)))
      pushforwardProb T ⌊x⌋ Shell wH E ≤
        C_H * pushforwardProb T ⌊x⌋ (suppS (x ^ α)) (wS (x ^ α)) E + C_TV * (Real.log x) ^ (-D))
    (hLateS : ∀ v : ℝ, 2 ≤ v → ∑ n ∈ suppS (v ^ (α ^ (2 : ℕ))),
      @ite ℝ (staysAbove T ⌊v⌋ ⌈C_step * Real.log v⌉₊ n) (Classical.propDecidable _)
        (wS (v ^ (α ^ (2 : ℕ))) n) 0 ≤ C_late * v ^ (-c_late))
    (hLateHSigned : ∀ X' : ℕ, 2 ≤ X' →
      let x : ℝ := (X' : ℝ) ^ (1 / α)
      let Shell : Finset ℤ := Finset.Ico (X' : ℤ) (2 * (X' : ℤ)) ∪ Finset.Ioc (-(2 * (X' : ℤ))) (-(X' : ℤ))
      let wH : ℤ → ℝ := fun n => (1 / (|n| : ℝ)) / (∑ m ∈ Shell, (1 / (|m| : ℝ)))
      ∑ n ∈ Shell, @ite ℝ (staysAbove T ⌊x⌋ ⌈C_step * Real.log x⌉₊ n) (Classical.propDecidable _)
        (wH n) 0 ≤ C_late * x ^ (-c_late)) :
    let C_dead : ℝ := max 2 (α ^ (2 : ℕ)) * lam⁻¹ + (Real.log 2)⁻¹ + (C_step + α) / (α - 1)
    ∃ K_δ : ℝ, 0 < K_δ ∧
      (∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y →
        (((@Finset.filter ℤ (fun n => n ≠ 0 ∧ staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊ n)
          (Classical.decPred _) (Finset.Icc (-⌊X⌋) ⌊X⌋)).card : ℕ) : ℝ) ≤ K_δ * X * Y ^ (-δ)) ∧
      (∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y →
        (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊)
          (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋)).card : ℕ) : ℝ) ≤ K_δ * X * Y ^ (-δ)) := by
  intro C_dead
  have h1a := (thm1a_end_to_end_finite_scale_bound T b L hb hL hbL a c ha_ne ha_cop ha_per hc_per
    hT_aff hC hc_bd r P hP Amax hAmax ha_bd ha_supp hlam hlam_lt ht hσ hR hvmin hvmax v hv_bd
    hMv hSpec).2.2.2
  let H_lam : ℝ := (C / (b : ℝ)) / (1 - Real.exp (-lam))
  let C_E : ℝ := 1 + lam⁻¹ * Real.logb 2 (Amax : ℝ) * (1 + Real.log 4)
  let C_1a : ℝ := 24 * (L : ℝ) * (vmax / vmin) * (8 * H_lam + 4) * C_E ^ r * ((b : ℝ) ^ σ / (1 - (b : ℝ) ^ (-σ)))
  let K_1a : ℝ := max C_1a (2 * (2 * H_lam + 2) ^ σ)
  have hH_nn : 0 ≤ H_lam := div_nonneg (div_nonneg hC (by positivity))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).le
  have hK1a_nn : 0 ≤ K_1a := le_trans (by positivity) (le_max_right _ _)
  have hα_pos : 0 < α := by linarith
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_fin : ℝ := max 2 (α ^ (2 : ℕ)) * lam⁻¹
  have hCfin_pos : 0 < C_fin := mul_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (inv_pos.mpr hlam)
  have hCdead_ge_fin : C_fin ≤ C_dead := by
    dsimp only [C_dead, C_fin]
    have h1 : 0 < (Real.log 2)⁻¹ := inv_pos.mpr hln2_pos
    have h2 : 0 < (C_step + α) / (α - 1) := div_pos (by linarith) (by linarith)
    linarith
  let C_base : ℝ := max (K_1a * (2 : ℝ) ^ r)
    (C_w * ((α ^ (2 : ℕ) - α) / Real.log 2 + 2 * α) * K_1a * (1 + α ^ (2 : ℕ)) ^ r)
  have hCbase_nn : 0 ≤ C_base := le_trans (by positivity) (le_max_left _ _)
  let m_late : ℕ := ⌈δ / η⌉₊
  let K_late : ℝ := (m_late.factorial : ℝ) * (α / c_late) ^ m_late
  have hKlate_nn : 0 ≤ K_late := by dsimp only [K_late]; positivity
  let rLate : ℝ := Real.exp (-(c_late * (α - 1) / α))
  have hrLate_pos : 0 < rLate := Real.exp_pos _
  have hrLate_lt1 : rLate < 1 := by
    dsimp only [rLate]; rw [Real.exp_lt_one_iff]
    have : 0 < c_late * (α - 1) / α := div_pos (mul_pos hc_late (by linarith)) hα_pos
    linarith
  let K_shell : ℝ := max C_base
    (4 * (C_H * (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - rLate)) +
      C_TV * α ^ D + C_late * K_late))
  have hKshell_nn : 0 ≤ K_shell := le_trans hCbase_nn (le_max_left _ _)
  let Y0 : ℝ := max 3 ((2 * α / η) ^ (2 / η) + 1)
  have hY0_ge3 : 3 ≤ Y0 := le_max_left _ _
  have hY0_pos : 0 < Y0 := by linarith
  let K_δ : ℝ := max (2 * K_shell * (2 : ℝ) ^ δ) (2 * Y0 ^ δ) + 1
  have hKδ_pos : 0 < K_δ := by
    have : 0 ≤ max (2 * K_shell * (2 : ℝ) ^ δ) (2 * Y0 ^ δ) := le_trans (by positivity) (le_max_right _ _)
    linarith
  have hmain : ∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y →
      (((@Finset.filter ℤ (fun n => n ≠ 0 ∧ staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊ n)
        (Classical.decPred _) (Finset.Icc (-⌊X⌋) ⌊X⌋)).card : ℕ) : ℝ) ≤ K_δ * X * Y ^ (-δ) := by
    intro X Y hX1 hY1
    have hX_pos : 0 < X := by linarith
    have hY_pos : 0 < Y := by linarith
    by_cases hY_small : Y < Y0
    · have hcard_le : (((@Finset.filter ℤ (fun n => n ≠ 0 ∧ staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊ n)
            (Classical.decPred _) (Finset.Icc (-⌊X⌋) ⌊X⌋)).card : ℕ) : ℝ) ≤ 2 * X := by
        have hsub : @Finset.filter ℤ (fun n => n ≠ 0 ∧ staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊ n)
              (Classical.decPred _) (Finset.Icc (-⌊X⌋) ⌊X⌋) ⊆
            Finset.Icc (1 : ℤ) ⌊X⌋ ∪ Finset.Icc (-⌊X⌋) (-1) := by
          intro n hn
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union] at hn ⊢
          omega
        have h1 : (Finset.Icc (1 : ℤ) ⌊X⌋ ∪ Finset.Icc (-⌊X⌋) (-1)).card ≤
            (Finset.Icc (1 : ℤ) ⌊X⌋).card + (Finset.Icc (-⌊X⌋) (-1)).card := Finset.card_union_le _ _
        have hfl_nn : (0 : ℤ) ≤ ⌊X⌋ := Int.floor_nonneg.mpr hX_pos.le
        have h2 : ((Finset.Icc (1 : ℤ) ⌊X⌋).card : ℝ) ≤ X := by
          rw [Int.card_Icc]
          have : ((⌊X⌋ + 1 - 1).toNat : ℤ) = ⌊X⌋ := by omega
          have hr : (((⌊X⌋ + 1 - 1).toNat : ℕ) : ℝ) = (⌊X⌋ : ℝ) := by exact_mod_cast this
          rw [hr]; exact Int.floor_le X
        have h3 : ((Finset.Icc (-⌊X⌋) (-1)).card : ℝ) ≤ X := by
          rw [Int.card_Icc]
          have : ((-1 + 1 - (-⌊X⌋)).toNat : ℤ) = ⌊X⌋ := by omega
          have hr : (((-1 + 1 - (-⌊X⌋)).toNat : ℕ) : ℝ) = (⌊X⌋ : ℝ) := by exact_mod_cast this
          rw [hr]; exact Int.floor_le X
        have h4 : (((@Finset.filter ℤ (fun n => n ≠ 0 ∧ staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊ n)
              (Classical.decPred _) (Finset.Icc (-⌊X⌋) ⌊X⌋)).card : ℕ) : ℝ) ≤
            ((Finset.Icc (1 : ℤ) ⌊X⌋).card : ℝ) + ((Finset.Icc (-⌊X⌋) (-1)).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub).trans h1
        linarith
      have h1_le : (1 : ℝ) ≤ Y0 ^ δ * Y ^ (-δ) := by
        rw [Real.rpow_neg hY_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hY_pos δ)]
        exact Real.rpow_le_rpow hY_pos.le hY_small.le hδ.le
      have h2Y0 : 2 * Y0 ^ δ ≤ K_δ := le_trans (le_max_right _ _) (by dsimp only [K_δ]; linarith)
      calc (((@Finset.filter ℤ (fun n => n ≠ 0 ∧ staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊ n)
              (Classical.decPred _) (Finset.Icc (-⌊X⌋) ⌊X⌋)).card : ℕ) : ℝ)
          ≤ 2 * X := hcard_le
        _ ≤ 2 * X * (Y0 ^ δ * Y ^ (-δ)) := by nlinarith
        _ = (2 * Y0 ^ δ) * X * Y ^ (-δ) := by ring
        _ ≤ K_δ * X * Y ^ (-δ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2Y0 hX_pos.le)
              (Real.rpow_pos_of_pos hY_pos (-δ)).le
    · push Not at hY_small
      let Y_int : ℤ := ⌊Y⌋
      have hYint_ge2 : (2 : ℝ) ≤ (Y_int : ℝ) := by
        have h1 : Y - 1 ≤ (Y_int : ℝ) := (Int.sub_one_lt_floor Y).le
        linarith [le_trans hY0_ge3 hY_small]
      have hYint_ge1_z : (1 : ℤ) ≤ Y_int := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (Y_int : ℝ))
      have hYint_pos : (0 : ℝ) < (Y_int : ℝ) := by linarith
      have hYint_ge1 : (1 : ℝ) ≤ (Y_int : ℝ) := by linarith
      have hYint_guard : (Y_int : ℝ) ≤ (Real.exp ((Y_int : ℝ) ^ η)) ^ (1 / α) := by
        apply tower_guard_threshold_ext hα hη
        refine max_le hYint_ge2 ?_
        have h1 : (2 * α / η) ^ (2 / η) + 1 ≤ Y := le_trans (le_max_right _ _) hY_small
        have h2 : Y - 1 ≤ (Y_int : ℝ) := (Int.sub_one_lt_floor Y).le
        linarith
      let Z : ℝ := Real.exp ((Y_int : ℝ) ^ η)
      have hB_ge1 : (1 : ℝ) ≤ (Y_int : ℝ) ^ η := Real.one_le_rpow hYint_ge1 hη.le
      have hB_pos : (0 : ℝ) < (Y_int : ℝ) ^ η := by linarith
      have hZ_pos : 0 < Z := Real.exp_pos _
      have hlogZ : Real.log Z = (Y_int : ℝ) ^ η := Real.log_exp _
      have hZ_inv_pos : 0 < Z ^ (1 / α) := Real.rpow_pos_of_pos hZ_pos _
      have hZ_inv_ge2 : (2 : ℝ) ≤ Z ^ (1 / α) := le_trans hYint_ge2 hYint_guard
      have hY_pow_D : ((Y_int : ℝ) ^ η) ^ (-D) ≤ (Y_int : ℝ) ^ (-δ) := by
        rw [← Real.rpow_mul hYint_pos.le]
        exact Real.rpow_le_rpow_of_exponent_le hYint_ge1 (by linarith)
      have hY_pow_sig : (Y_int : ℝ) ^ ((r : ℝ) * η) * (Y_int : ℝ) ^ (-σ) ≤ (Y_int : ℝ) ^ (-δ) := by
        rw [← Real.rpow_add hYint_pos]
        exact Real.rpow_le_rpow_of_exponent_le hYint_ge1 (by linarith)
      -- Derived finite-range bound `hFinShell` on signed shell from Theorem 1(a)
      have hFinShell : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ Z →
          let Shell : Finset ℤ := Finset.Ico (X' : ℤ) (2 * (X' : ℤ)) ∪ Finset.Ioc (-(2 * (X' : ℤ))) (-(X' : ℤ))
          (((@Finset.filter ℤ (staysAbove T Y_int ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊)
            (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤ C_base * (X' : ℝ) * (Y_int : ℝ) ^ (-δ) := by
        intro X' hX' hX'Z Shell
        have hX'_ge1 : (1 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'
        have hX'_pos : (0 : ℝ) < (X' : ℝ) := by linarith
        have hdead : ⌊lam⁻¹ * Real.log (4 * (X' : ℝ))⌋₊ ≤ ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊ := by
          have hlog4 : Real.log (4 * (X' : ℝ)) ≤ 2 * Real.log (2 * (X' : ℝ)) := by
            have h1 : 4 * (X' : ℝ) ≤ (2 * (X' : ℝ)) ^ (2 : ℕ) := by nlinarith
            have h2 := Real.log_le_log (by positivity) h1
            rwa [Real.log_pow, Nat.cast_ofNat] at h2
          have h2le : (2 : ℝ) * lam⁻¹ ≤ C_fin := mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr hlam.le)
          have hr : lam⁻¹ * Real.log (4 * (X' : ℝ)) ≤ C_fin * Real.log (2 * (X' : ℝ)) := by
            calc lam⁻¹ * Real.log (4 * (X' : ℝ)) ≤ lam⁻¹ * (2 * Real.log (2 * (X' : ℝ))) :=
                  mul_le_mul_of_nonneg_left hlog4 (inv_nonneg.mpr hlam.le)
              _ = (2 * lam⁻¹) * Real.log (2 * (X' : ℝ)) := by ring
              _ ≤ C_fin * Real.log (2 * (X' : ℝ)) :=
                  mul_le_mul_of_nonneg_right h2le (Real.log_nonneg (by linarith))
          exact le_trans (Nat.floor_mono hr) (Nat.floor_le_ceil _)
        have hsub : @Finset.filter ℤ (staysAbove T Y_int ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊) (Classical.decPred _) Shell ⊆
            @Finset.filter ℤ (staysAbove T ⌊(Y_int : ℝ)⌋ ⌊lam⁻¹ * Real.log (4 * (X' : ℝ))⌋₊) (Classical.decPred _) Shell := by
          intro n hn
          simp only [Finset.mem_filter, Int.floor_intCast] at hn ⊢
          exact ⟨hn.1, fun j hj => hn.2 j (le_trans hj hdead)⟩
        have h1aX := h1a X' hX' (Y_int : ℝ) hYint_ge1
        have hlog_le : 1 + Real.log (X' : ℝ) ≤ 2 * (Y_int : ℝ) ^ η := by
          have h1 : Real.log (X' : ℝ) ≤ (Y_int : ℝ) ^ η := by
            rw [← hlogZ]; exact Real.log_le_log hX'_pos hX'Z
          linarith
        have hpow_r : (1 + Real.log (X' : ℝ)) ^ r ≤ (2 : ℝ) ^ r * (Y_int : ℝ) ^ ((r : ℝ) * η) := by
          calc (1 + Real.log (X' : ℝ)) ^ r ≤ (2 * (Y_int : ℝ) ^ η) ^ r :=
                pow_le_pow_left₀ (by linarith [Real.log_nonneg hX'_ge1]) hlog_le r
            _ = (2 : ℝ) ^ r * ((Y_int : ℝ) ^ η) ^ r := mul_pow _ _ _
            _ = (2 : ℝ) ^ r * (Y_int : ℝ) ^ ((r : ℝ) * η) := by
                rw [← Real.rpow_natCast ((Y_int : ℝ) ^ η) r, ← Real.rpow_mul hYint_pos.le, mul_comm η (r : ℝ)]
        calc (((@Finset.filter ℤ (staysAbove T Y_int ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊)
                (Classical.decPred _) Shell).card : ℕ) : ℝ)
            ≤ K_1a * (1 + Real.log (X' : ℝ)) ^ r * (X' : ℝ) * (Y_int : ℝ) ^ (-σ) :=
              le_trans (by exact_mod_cast Finset.card_le_card hsub) h1aX
          _ ≤ K_1a * ((2 : ℝ) ^ r * (Y_int : ℝ) ^ ((r : ℝ) * η)) * (X' : ℝ) * (Y_int : ℝ) ^ (-σ) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_r hK1a_nn) hX'_pos.le)
                (by positivity)
          _ = (K_1a * (2 : ℝ) ^ r) * (X' : ℝ) * ((Y_int : ℝ) ^ ((r : ℝ) * η) * (Y_int : ℝ) ^ (-σ)) := by ring
          _ ≤ C_base * (X' : ℝ) * (Y_int : ℝ) ^ (-δ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hX'_pos.le)
                hY_pow_sig (by positivity) (by positivity)
      -- Derived smooth-support base bound `hBaseS` on `suppS (u ^ α)` from Theorem 1(a)
      have hBaseS : ∀ u : ℝ, Z ^ (1 / α) < u → u ≤ Z →
          ∑ n ∈ suppS (u ^ α),
            @ite ℝ (staysAbove T Y_int ⌈C_fin * Real.log (2 * u)⌉₊ n) (Classical.propDecidable _)
              (wS (u ^ α) n) 0 ≤ C_base * (Y_int : ℝ) ^ (-δ) := by
        intro u hu_lo hu_hi
        have hu_gt2 : (2 : ℝ) < u := lt_of_le_of_lt hZ_inv_ge2 hu_lo
        have hu_gt1 : (1 : ℝ) < u := by linarith
        have hu_pos : 0 < u := by linarith
        have hlogu_gt : (Y_int : ℝ) ^ η / α < Real.log u := by
          have h1 := Real.log_lt_log hZ_inv_pos hu_lo
          rw [Real.log_rpow hZ_pos, hlogZ] at h1
          linarith [show (1 / α) * (Y_int : ℝ) ^ η = (Y_int : ℝ) ^ η / α by ring]
        have hlogu_pos : 0 < Real.log u := lt_trans (div_pos hB_pos hα_pos) hlogu_gt
        have hlogu_le : Real.log u ≤ (Y_int : ℝ) ^ η := by
          rw [← hlogZ]; exact Real.log_le_log hu_pos hu_hi
        let klo : ℕ := Nat.log 2 ⌊u ^ α⌋₊
        let khi : ℕ := Nat.log 2 ⌊u ^ (α ^ (2 : ℕ))⌋₊
        have hshell_cov : ∀ n ∈ suppS (u ^ α), ∃ k ∈ Finset.Icc klo khi,
            n ∈ Finset.Ico ((2 ^ k : ℕ) : ℤ) (2 * ((2 ^ k : ℕ) : ℤ)) ∪
                Finset.Ioc (-(2 * ((2 ^ k : ℕ) : ℤ))) (-((2 ^ k : ℕ) : ℤ)) := by
          intro n hn
          obtain ⟨hn_lo, hn_hi⟩ := hSuppS_range u hu_gt1 n hn
          have hna_pos : 1 ≤ n.natAbs := by
            have h1 : (1 : ℝ) ≤ u ^ α := Real.one_le_rpow hu_gt1.le hα_pos.le
            have h2 : (n.natAbs : ℝ) = (|n| : ℝ) := by
              have h : ((n.natAbs : ℤ) : ℝ) = ((|n| : ℤ) : ℝ) :=
                congrArg (Int.cast : ℤ → ℝ) (Int.natCast_natAbs n)
              simpa using h
            have : (1 : ℝ) ≤ (n.natAbs : ℝ) := h2.symm ▸ (h1.trans hn_lo)
            exact_mod_cast this
          let k : ℕ := Nat.log 2 n.natAbs
          have hk_lo : klo ≤ k := by
            apply Nat.log_mono_right
            have h1 : (⌊u ^ α⌋₊ : ℝ) ≤ u ^ α := Nat.floor_le (by positivity)
            have h2 : (n.natAbs : ℝ) = (|n| : ℝ) := by
              have h : ((n.natAbs : ℤ) : ℝ) = ((|n| : ℤ) : ℝ) :=
                congrArg (Int.cast : ℤ → ℝ) (Int.natCast_natAbs n)
              simpa using h
            exact_mod_cast (h1.trans (h2 ▸ hn_lo))
          have hk_hi : k ≤ khi := by
            apply Nat.log_mono_right
            have h2 : (n.natAbs : ℝ) = (|n| : ℝ) := by
              have h : ((n.natAbs : ℤ) : ℝ) = ((|n| : ℤ) : ℝ) :=
                congrArg (Int.cast : ℤ → ℝ) (Int.natCast_natAbs n)
              simpa using h
            exact Nat.le_floor (h2.symm ▸ hn_hi)
          refine ⟨k, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩, ?_⟩
          have h2k_le : 2 ^ k ≤ n.natAbs := Nat.pow_log_le_self 2 (by omega)
          have hlt2k : n.natAbs < 2 * 2 ^ k := by
            rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) n.natAbs
          by_cases hn0 : 0 ≤ n
          · apply Finset.mem_union_left; rw [Finset.mem_Ico]; omega
          · apply Finset.mem_union_right; rw [Finset.mem_Ioc]; omega
        -- Bound the sum by summing over dyadic shells `k ∈ Icc klo khi`
        let BadS : Finset ℤ := @Finset.filter ℤ (staysAbove T Y_int ⌈C_fin * Real.log (2 * u)⌉₊)
          (Classical.decPred _) (suppS (u ^ α))
        have hsum_eq : ∑ n ∈ suppS (u ^ α),
            @ite ℝ (staysAbove T Y_int ⌈C_fin * Real.log (2 * u)⌉₊ n) (Classical.propDecidable _)
              (wS (u ^ α) n) 0 = ∑ n ∈ BadS, wS (u ^ α) n := by
          dsimp only [BadS]; rw [Finset.sum_filter]
        let sliceK : ℕ → Finset ℤ := fun k =>
          @Finset.filter ℤ (staysAbove T ⌊(Y_int : ℝ)⌋ ⌊lam⁻¹ * Real.log (4 * ((2 ^ k : ℕ) : ℝ))⌋₊)
            (Classical.decPred _)
            (Finset.Ico ((2 ^ k : ℕ) : ℤ) (2 * ((2 ^ k : ℕ) : ℤ)) ∪
              Finset.Ioc (-(2 * ((2 ^ k : ℕ) : ℤ))) (-((2 ^ k : ℕ) : ℤ)))
        have hsum_shells : ∑ n ∈ BadS, wS (u ^ α) n ≤
            ∑ k ∈ Finset.Icc klo khi, (C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u)) * ((sliceK k).card : ℝ) := by
          have hterm_le : ∀ n ∈ BadS, wS (u ^ α) n ≤
              ∑ k ∈ Finset.Icc klo khi,
                if n ∈ sliceK k then C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u) else 0 := by
            intro n hn
            simp only [BadS, Finset.mem_filter] at hn
            obtain ⟨hnS, hstay⟩ := hn
            obtain ⟨k, hkI, hnk⟩ := hshell_cov n hnS
            have h2k_le_n : ((2 ^ k : ℕ) : ℝ) ≤ (|n| : ℝ) := by
              rcases Finset.mem_union.mp hnk with hp | hng
              · have h1 := (Finset.mem_Ico.mp hp).1
                have : ((2 ^ k : ℕ) : ℤ) ≤ |n| := le_trans h1 (le_abs_self n)
                exact_mod_cast this
              · have h2 := (Finset.mem_Ioc.mp hng).2
                have : ((2 ^ k : ℕ) : ℤ) ≤ |n| := le_trans (by omega : ((2 ^ k : ℕ) : ℤ) ≤ -n) (neg_le_abs n)
                exact_mod_cast this
            have h2k_le_u2 : ((2 ^ k : ℕ) : ℝ) ≤ u ^ (α ^ (2 : ℕ)) :=
              h2k_le_n.trans (hSuppS_range u hu_gt1 n hnS).2
            have hdead_k : ⌊lam⁻¹ * Real.log (4 * ((2 ^ k : ℕ) : ℝ))⌋₊ ≤ ⌈C_fin * Real.log (2 * u)⌉₊ := by
              let M : ℝ := max 2 (α ^ (2 : ℕ))
              have h4_le : 4 * ((2 ^ k : ℕ) : ℝ) ≤ (2 * u) ^ M := by
                have h2M : (4 : ℝ) ≤ (2 : ℝ) ^ M := by
                  calc (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
                    _ ≤ (2 : ℝ) ^ M := Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_max_left _ _)
                have huM : u ^ (α ^ (2 : ℕ)) ≤ u ^ M :=
                  Real.rpow_le_rpow_of_exponent_le hu_gt1.le (le_max_right _ _)
                rw [Real.mul_rpow (by norm_num) hu_pos.le]
                exact mul_le_mul h2M (h2k_le_u2.trans huM) (by positivity) (by positivity)
              have hlog_le : Real.log (4 * ((2 ^ k : ℕ) : ℝ)) ≤ M * Real.log (2 * u) := by
                have h1 := Real.log_le_log (by positivity) h4_le
                rwa [Real.log_rpow (by positivity)] at h1
              have hr : lam⁻¹ * Real.log (4 * ((2 ^ k : ℕ) : ℝ)) ≤ C_fin * Real.log (2 * u) := by
                have h1 := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hlam.le)
                dsimp only [C_fin, M] at h1 ⊢; linarith
              exact le_trans (Nat.floor_mono hr) (Nat.floor_le_ceil _)
            have hn_slice : n ∈ sliceK k := by
              simp only [sliceK, Finset.mem_filter, Int.floor_intCast]
              exact ⟨hnk, fun j hj => hstay j (le_trans hj hdead_k)⟩
            have hsingle : (if n ∈ sliceK k then C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u) else 0) ≤
                ∑ k' ∈ Finset.Icc klo khi,
                  if n ∈ sliceK k' then C_w / (((2 ^ k' : ℕ) : ℝ) * Real.log u) else 0 :=
              Finset.single_le_sum
                (f := fun k' => if n ∈ sliceK k' then C_w / (((2 ^ k' : ℕ) : ℝ) * Real.log u) else 0)
                (fun k' _ => by split_ifs <;> positivity) hkI
            rw [if_pos hn_slice] at hsingle
            have hw_le : wS (u ^ α) n ≤ C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u) :=
              (hwS_bound u hu_gt1 n hnS).trans
                (div_le_div_of_nonneg_left hC_w (by positivity)
                  (mul_le_mul_of_nonneg_right h2k_le_n hlogu_pos.le))
            exact hw_le.trans hsingle
          calc ∑ n ∈ BadS, wS (u ^ α) n
              ≤ ∑ n ∈ BadS, ∑ k ∈ Finset.Icc klo khi,
                  if n ∈ sliceK k then C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u) else 0 :=
                Finset.sum_le_sum hterm_le
            _ = ∑ k ∈ Finset.Icc klo khi, ∑ n ∈ BadS,
                  if n ∈ sliceK k then C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u) else 0 :=
                Finset.sum_comm
            _ ≤ ∑ k ∈ Finset.Icc klo khi, ∑ n ∈ sliceK k,
                  (C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u)) := by
                refine Finset.sum_le_sum fun k _ => ?_
                rw [← Finset.sum_filter]
                exact Finset.sum_le_sum_of_subset_of_nonneg
                  (fun n hn => (Finset.mem_filter.mp hn).2) (fun _ _ _ => by positivity)
            _ = ∑ k ∈ Finset.Icc klo khi, (C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u)) * ((sliceK k).card : ℝ) := by
                refine Finset.sum_congr rfl fun k _ => by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
        have hper_k : ∀ k ∈ Finset.Icc klo khi,
            (C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u)) * ((sliceK k).card : ℝ) ≤
              (C_w / Real.log u) * K_1a * (1 + α ^ (2 : ℕ)) ^ r * (Y_int : ℝ) ^ (-δ) := by
          intro k hk
          have h1ak := h1a (2 ^ k) (Nat.one_le_pow k 2 (by decide)) (Y_int : ℝ) hYint_ge1
          have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
          have h2k_le_u2 : ((2 ^ k : ℕ) : ℝ) ≤ u ^ (α ^ (2 : ℕ)) := by
            have hk_le : k ≤ khi := (Finset.mem_Icc.mp hk).2
            have h1 : 2 ^ k ≤ 2 ^ khi := Nat.pow_le_pow_right (by decide) hk_le
            have h2 : 2 ^ khi ≤ ⌊u ^ (α ^ (2 : ℕ))⌋₊ := by
              apply Nat.pow_log_le_self 2
              have : (1 : ℝ) ≤ u ^ (α ^ (2 : ℕ)) := Real.one_le_rpow hu_gt1.le (by positivity)
              have : 1 ≤ ⌊u ^ (α ^ (2 : ℕ))⌋₊ := Nat.le_floor (by simpa using this)
              omega
            exact (by exact_mod_cast h1.trans h2 : ((2 ^ k : ℕ) : ℝ) ≤ (⌊u ^ (α ^ (2 : ℕ))⌋₊ : ℝ)).trans
              (Nat.floor_le (by positivity))
          have hlog_le : 1 + Real.log ((2 ^ k : ℕ) : ℝ) ≤ (1 + α ^ (2 : ℕ)) * (Y_int : ℝ) ^ η := by
            have h1 : Real.log ((2 ^ k : ℕ) : ℝ) ≤ α ^ (2 : ℕ) * Real.log u := by
              have h := Real.log_le_log h2k_pos h2k_le_u2
              rwa [Real.log_rpow hu_pos] at h
            have h2 : α ^ (2 : ℕ) * Real.log u ≤ α ^ (2 : ℕ) * (Y_int : ℝ) ^ η :=
              mul_le_mul_of_nonneg_left hlogu_le (by positivity)
            linarith
          have hpow_r : (1 + Real.log ((2 ^ k : ℕ) : ℝ)) ^ r ≤
              (1 + α ^ (2 : ℕ)) ^ r * (Y_int : ℝ) ^ ((r : ℝ) * η) := by
            calc (1 + Real.log ((2 ^ k : ℕ) : ℝ)) ^ r
                ≤ ((1 + α ^ (2 : ℕ)) * (Y_int : ℝ) ^ η) ^ r :=
                  pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast Nat.one_le_pow k 2 (by decide) : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ))]) hlog_le r
              _ = (1 + α ^ (2 : ℕ)) ^ r * ((Y_int : ℝ) ^ η) ^ r := mul_pow _ _ _
              _ = (1 + α ^ (2 : ℕ)) ^ r * (Y_int : ℝ) ^ ((r : ℝ) * η) := by
                  rw [← Real.rpow_natCast ((Y_int : ℝ) ^ η) r, ← Real.rpow_mul hYint_pos.le, mul_comm η (r : ℝ)]
          calc (C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u)) * ((sliceK k).card : ℝ)
              ≤ (C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u)) *
                  (K_1a * (1 + Real.log ((2 ^ k : ℕ) : ℝ)) ^ r * ((2 ^ k : ℕ) : ℝ) * (Y_int : ℝ) ^ (-σ)) :=
                mul_le_mul_of_nonneg_left h1ak (by positivity)
            _ = (C_w / Real.log u) * K_1a * (1 + Real.log ((2 ^ k : ℕ) : ℝ)) ^ r * (Y_int : ℝ) ^ (-σ) := by
                field_simp [h2k_pos.ne', hlogu_pos.ne']
            _ ≤ (C_w / Real.log u) * K_1a *
                  ((1 + α ^ (2 : ℕ)) ^ r * (Y_int : ℝ) ^ ((r : ℝ) * η)) * (Y_int : ℝ) ^ (-σ) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpow_r (by positivity)) (by positivity)
            _ = (C_w / Real.log u) * K_1a * (1 + α ^ (2 : ℕ)) ^ r *
                  ((Y_int : ℝ) ^ ((r : ℝ) * η) * (Y_int : ℝ) ^ (-σ)) := by ring
            _ ≤ (C_w / Real.log u) * K_1a * (1 + α ^ (2 : ℕ)) ^ r * (Y_int : ℝ) ^ (-δ) :=
                mul_le_mul_of_nonneg_left hY_pow_sig (by positivity)
        have hIcc_card : ((Finset.Icc klo khi).card : ℝ) / Real.log u ≤
            (α ^ (2 : ℕ) - α) / Real.log 2 + 2 * α := by
          have hkhi_le : (khi : ℝ) ≤ α ^ (2 : ℕ) * Real.log u / Real.log 2 := by
            have h1 : 2 ^ khi ≤ ⌊u ^ (α ^ (2 : ℕ))⌋₊ := by
              apply Nat.pow_log_le_self 2
              have : (1 : ℝ) ≤ u ^ (α ^ (2 : ℕ)) := Real.one_le_rpow hu_gt1.le (by positivity)
              have : 1 ≤ ⌊u ^ (α ^ (2 : ℕ))⌋₊ := Nat.le_floor (by simpa using this)
              omega
            have h2 : ((2 ^ khi : ℕ) : ℝ) ≤ u ^ (α ^ (2 : ℕ)) :=
              (by exact_mod_cast h1 : ((2 ^ khi : ℕ) : ℝ) ≤ (⌊u ^ (α ^ (2 : ℕ))⌋₊ : ℝ)).trans
                (Nat.floor_le (by positivity))
            have h3 := Real.log_le_log (by positivity) h2
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_rpow hu_pos] at h3
            rw [le_div_iff₀ hln2_pos]; linarith
          have hklo_ge : α * Real.log u / Real.log 2 - 1 ≤ (klo : ℝ) := by
            have h1 : u ^ α < (⌊u ^ α⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
            have h2 : ⌊u ^ α⌋₊ + 1 ≤ 2 ^ (klo + 1) := Nat.lt_pow_succ_log_self (by decide) _
            have h3 : u ^ α < ((2 ^ (klo + 1) : ℕ) : ℝ) := lt_of_lt_of_le h1 (by exact_mod_cast h2)
            have h4 := Real.log_lt_log (by positivity) h3
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_rpow hu_pos, Nat.cast_add, Nat.cast_one] at h4
            rw [sub_le_iff_le_add, div_le_iff₀ hln2_pos]; linarith
          have hcard_r : ((Finset.Icc klo khi).card : ℝ) ≤ (α ^ (2 : ℕ) - α) * Real.log u / Real.log 2 + 2 := by
            rw [Nat.card_Icc]
            by_cases hle : klo ≤ khi
            · have : ((khi + 1 - klo : ℕ) : ℝ) = (khi : ℝ) - (klo : ℝ) + 1 := by
                rw [show khi + 1 - klo = (khi - klo) + 1 by omega, Nat.cast_add, Nat.cast_one,
                  Nat.cast_sub hle]
              rw [this]; linarith [show α ^ (2 : ℕ) * Real.log u / Real.log 2 - α * Real.log u / Real.log 2 =
                (α ^ (2 : ℕ) - α) * Real.log u / Real.log 2 by ring]
            · have h0 : khi + 1 - klo = 0 := by omega
              rw [h0, Nat.cast_zero]
              have : 0 ≤ α ^ (2 : ℕ) - α := by nlinarith
              positivity
          have h2div : 2 / Real.log u ≤ 2 * α := by
            rw [div_le_iff₀ hlogu_pos]
            have h1 : 1 / α ≤ Real.log u :=
              le_trans (div_le_div_of_nonneg_right hB_ge1 hα_pos.le) hlogu_gt.le
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * α)
            have hr : 2 * α * (1 / α) = 2 := by field_simp [hα_pos.ne']
            linarith
          calc ((Finset.Icc klo khi).card : ℝ) / Real.log u
              ≤ ((α ^ (2 : ℕ) - α) * Real.log u / Real.log 2 + 2) / Real.log u :=
                div_le_div_of_nonneg_right hcard_r hlogu_pos.le
            _ = (α ^ (2 : ℕ) - α) / Real.log 2 + 2 / Real.log u := by field_simp [hlogu_pos.ne']
            _ ≤ (α ^ (2 : ℕ) - α) / Real.log 2 + 2 * α := by linarith
        rw [hsum_eq]
        calc ∑ n ∈ BadS, wS (u ^ α) n
            ≤ ∑ k ∈ Finset.Icc klo khi, (C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u)) * ((sliceK k).card : ℝ) :=
              hsum_shells
          _ ≤ ∑ _k ∈ Finset.Icc klo khi,
                ((C_w / Real.log u) * K_1a * (1 + α ^ (2 : ℕ)) ^ r * (Y_int : ℝ) ^ (-δ)) :=
              Finset.sum_le_sum hper_k
          _ = (((Finset.Icc klo khi).card : ℝ) / Real.log u) *
                (C_w * K_1a * (1 + α ^ (2 : ℕ)) ^ r * (Y_int : ℝ) ^ (-δ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ ((α ^ (2 : ℕ) - α) / Real.log 2 + 2 * α) *
                (C_w * K_1a * (1 + α ^ (2 : ℕ)) ^ r * (Y_int : ℝ) ^ (-δ)) :=
              mul_le_mul_of_nonneg_right hIcc_card (by positivity)
          _ = (C_w * ((α ^ (2 : ℕ) - α) / Real.log 2 + 2 * α) * K_1a * (1 + α ^ (2 : ℕ)) ^ r) *
                (Y_int : ℝ) ^ (-δ) := by ring
          _ ≤ C_base * (Y_int : ℝ) ^ (-δ) :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      -- Signed scale-tower transfer for all `X' ≥ 1`
      have hshell_all : ∀ X' : ℕ, 1 ≤ X' →
          let Shell : Finset ℤ := Finset.Ico (X' : ℤ) (2 * (X' : ℤ)) ∪ Finset.Ioc (-(2 * (X' : ℤ))) (-(X' : ℤ))
          (((@Finset.filter ℤ (staysAbove T Y_int ⌈C_dead * Real.log (2 * (X' : ℝ))⌉₊)
            (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤ K_shell * (X' : ℝ) * (Y_int : ℝ) ^ (-δ) := by
        intro X' hX' Shell
        have hX'_pos : (0 : ℝ) < (X' : ℝ) := by exact_mod_cast hX'
        have hX'_ge1 : (1 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'
        have hlog2X'_ge : Real.log 2 ≤ Real.log (2 * (X' : ℝ)) := Real.log_le_log (by norm_num) (by linarith)
        have hlog2X'_pos : 0 < Real.log (2 * (X' : ℝ)) := lt_of_lt_of_le hln2_pos hlog2X'_ge
        by_cases hleZ : (X' : ℝ) ≤ Z
        · have hceil_le : ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊ ≤ ⌈C_dead * Real.log (2 * (X' : ℝ))⌉₊ :=
            Nat.ceil_mono (mul_le_mul_of_nonneg_right hCdead_ge_fin hlog2X'_pos.le)
          have hsub : @Finset.filter ℤ (staysAbove T Y_int ⌈C_dead * Real.log (2 * (X' : ℝ))⌉₊) (Classical.decPred _) Shell ⊆
              @Finset.filter ℤ (staysAbove T Y_int ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊) (Classical.decPred _) Shell := by
            intro n hn; simp only [Finset.mem_filter] at hn ⊢
            exact ⟨hn.1, fun j hj => hn.2 j (le_trans hj hceil_le)⟩
          exact (le_trans (by exact_mod_cast Finset.card_le_card hsub) (hFinShell X' hX' hleZ)).trans
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hX'_pos.le) (by positivity))
        · push Not at hleZ
          have hX'2 : 2 ≤ X' := by
            have hZ_ge : Z ^ (1 / α) ≤ Z := by
              have h := Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp hB_pos.le) ((div_le_one hα_pos).mpr hα.le)
              rwa [Real.rpow_one] at h
            have hZ2 : (2 : ℝ) ≤ Z := le_trans hZ_inv_ge2 hZ_ge
            exact_mod_cast (lt_of_le_of_lt hZ2 hleZ).le
          let x : ℝ := (X' : ℝ) ^ (1 / α)
          have hx_pos : 0 < x := Real.rpow_pos_of_pos hX'_pos _
          have hlogx : Real.log x = Real.log (X' : ℝ) / α := by
            dsimp only [x]; rw [Real.log_rpow hX'_pos]; ring
          have hx_gt_Zinv : Z ^ (1 / α) < x := Real.rpow_lt_rpow hZ_pos.le hleZ (one_div_pos.mpr hα_pos)
          have hex_m : ∃ m : ℕ, x ^ (α ^ (-(m : ℝ))) ≤ Z := by
            obtain ⟨m, hm⟩ := exists_nat_gt ((Real.log x / Real.log Z) / (α - 1))
            refine ⟨m, ?_⟩
            have hαm : Real.log x / Real.log Z ≤ α ^ m := by
              have h1 := (div_lt_iff₀ (by linarith : 0 < α - 1)).mp hm
              linarith [bernoulli_ge_one_add_ext hα m]
            have hlog_le : Real.log x * α ^ (-(m : ℝ)) ≤ Real.log Z := by
              rw [Real.rpow_neg hα_pos.le, Real.rpow_natCast, ← div_eq_mul_inv, div_le_iff₀ (pow_pos hα_pos m)]
              have hlogZ_pos : 0 < Real.log Z := by rw [hlogZ]; exact hB_pos
              have hmul := mul_le_mul_of_nonneg_right hαm hlogZ_pos.le
              rw [div_mul_cancel₀ _ hlogZ_pos.ne', mul_comm (α ^ m)] at hmul; exact hmul
            rw [Real.rpow_def_of_pos hx_pos]
            exact (Real.exp_le_exp.mpr hlog_le).trans (Real.exp_log hZ_pos).le
          classical
          let j : ℕ := Nat.find hex_m
          let u : ℝ := x ^ (α ^ (-(j : ℝ)))
          have hu_pos : 0 < u := Real.rpow_pos_of_pos hx_pos _
          have hu_le_Z : u ≤ Z := Nat.find_spec hex_m
          have hu_gt_Zinv : Z ^ (1 / α) < u := by
            cases hj : j with
            | zero => dsimp only [u]; rw [hj]; simpa using hx_gt_Zinv
            | succ m =>
              have hnot : ¬ x ^ (α ^ (-(m : ℝ))) ≤ Z := Nat.find_min hex_m (by omega)
              push Not at hnot
              have hu_pow : u ^ α = x ^ (α ^ (-(m : ℝ))) := by
                dsimp only [u]; rw [hj, ← Real.rpow_mul hx_pos.le]; congr 1
                calc α ^ (-((m + 1 : ℕ) : ℝ)) * α = α ^ (-((m + 1 : ℕ) : ℝ)) * α ^ (1 : ℝ) := by rw [Real.rpow_one]
                  _ = α ^ (-((m + 1 : ℕ) : ℝ) + 1) := (Real.rpow_add hα_pos _ _).symm
                  _ = α ^ (-(m : ℝ)) := by congr 1; push_cast; ring
              have h2 := Real.rpow_lt_rpow hZ_pos.le (hu_pow ▸ hnot) (one_div_pos.mpr hα_pos)
              rwa [← Real.rpow_mul hu_pos.le, mul_one_div_cancel hα_pos.ne', Real.rpow_one] at h2
          let xSeq : ℕ → ℝ := fun i => u ^ (α ^ i)
          have hxSeq_pos : ∀ i : ℕ, 0 < xSeq i := fun i => Real.rpow_pos_of_pos hu_pos _
          have hxSeq_j : xSeq j = x := by
            dsimp only [xSeq, u]
            rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_natCast α j, ← Real.rpow_add hα_pos,
              neg_add_cancel, Real.rpow_zero, Real.rpow_one]
          have hlogu_gt : (Y_int : ℝ) ^ η / α < Real.log u := by
            have h1 := Real.log_lt_log hZ_inv_pos hu_gt_Zinv
            rw [Real.log_rpow hZ_pos, hlogZ] at h1
            linarith [show (1 / α) * (Y_int : ℝ) ^ η = (Y_int : ℝ) ^ η / α by ring]
          have hlogu_pos : 0 < Real.log u := lt_trans (div_pos hB_pos hα_pos) hlogu_gt
          have hxSeq_ge_Zinv : ∀ i : ℕ, Z ^ (1 / α) ≤ xSeq i := fun i => by
            have hu_gt1 : 1 ≤ u := le_trans (by linarith : (1 : ℝ) ≤ Z ^ (1 / α)) hu_gt_Zinv.le
            exact hu_gt_Zinv.le.trans (by
              simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu_gt1 (one_le_pow₀ hα.le))
          have hlog_xSeq : ∀ i : ℕ, Real.log (xSeq i) = α ^ i * Real.log u := fun i => by
            dsimp only [xSeq]; rw [Real.log_rpow hu_pos, mul_comm]
          have hlog_xSeq_ge : ∀ i : ℕ, α ^ ((i : ℝ) - 1) * (Y_int : ℝ) ^ η ≤ Real.log (xSeq i) := fun i => by
            rw [hlog_xSeq i]
            have h1 : α ^ ((i : ℝ) - 1) * (Y_int : ℝ) ^ η = α ^ i * ((Y_int : ℝ) ^ η / α) := by
              rw [Real.rpow_sub hα_pos, Real.rpow_natCast, Real.rpow_one]; ring
            rw [h1]; exact mul_le_mul_of_nonneg_left hlogu_gt.le (pow_nonneg hα_pos.le i)
          let t0 : ℕ := ⌈C_fin * Real.log (2 * u)⌉₊
          let stepK : ℕ → ℕ := fun i => ⌈C_step * Real.log (xSeq i)⌉₊
          let cumK : ℕ → ℕ := fun m => t0 + ∑ i ∈ Finset.range m, stepK i
          have htower_ind : ∀ m : ℕ, m ≤ j →
              ∑ n ∈ suppS ((xSeq m) ^ α),
                @ite ℝ (staysAbove T Y_int (cumK m) n) (Classical.propDecidable _)
                  (wS ((xSeq m) ^ α) n) 0 ≤
              C_base * (Y_int : ℝ) ^ (-δ) +
                C_TV * (∑ i ∈ Finset.range m, (Real.log (xSeq i)) ^ (-D)) +
                C_late * (∑ i ∈ Finset.range m, (xSeq i) ^ (-c_late)) := by
            intro m
            induction m with
            | zero =>
              intro _
              have hx0 : xSeq 0 = u := by simp [xSeq]
              simp only [hx0, cumK, Finset.sum_range_zero, add_zero, mul_zero]
              exact hBaseS u hu_gt_Zinv hu_le_Z
            | succ m ih =>
              intro hm
              have hxm_eq : (xSeq (m + 1)) ^ α = (xSeq m) ^ (α ^ (2 : ℕ)) := by
                dsimp only [xSeq]
                rw [← Real.rpow_mul hu_pos.le, ← Real.rpow_mul hu_pos.le, pow_succ, sq]; congr 1; ring
              have hY_le_fl : Y_int ≤ ⌊xSeq m⌋ := Int.le_floor.mpr (hYint_guard.trans (hxSeq_ge_Zinv m))
              have hcum_eq : cumK (m + 1) = stepK m + cumK m := by
                dsimp only [cumK]; rw [Finset.sum_range_succ]; omega
              have hstep_m := signed_one_step_transfer T hY_le_fl (stepK m) (cumK m)
                (suppS ((xSeq m) ^ (α ^ (2 : ℕ)))) (suppS ((xSeq m) ^ α))
                (wS ((xSeq m) ^ (α ^ (2 : ℕ)))) (wS ((xSeq m) ^ α))
                (fun n _ => hwS_nn _ n) (fun n _ => hwS_nn _ n) zero_le_one
                (by simpa [one_mul] using hTV (xSeq m) (le_trans hZ_inv_ge2 (hxSeq_ge_Zinv m)) _)
                (hLateS (xSeq m) (le_trans hZ_inv_ge2 (hxSeq_ge_Zinv m)))
              rw [one_mul] at hstep_m; rw [hxm_eq, hcum_eq]
              have hih := ih (by omega)
              rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]; linarith
          have hTV_sum : ∑ i ∈ Finset.range j, (Real.log (xSeq i)) ^ (-D) ≤
              α ^ D / (1 - α ^ (-D)) * (Y_int : ℝ) ^ (-δ) := by
            have h1 := (scale_tower_geometric_sums hα hD hB_pos (fun i => Real.log (xSeq i)) hlog_xSeq_ge).1 j
            have hden : 0 < 1 - α ^ (-D) := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hα (by linarith))
            have h2 := mul_le_mul_of_nonneg_left hY_pow_D (div_nonneg (Real.rpow_pos_of_pos hα_pos D).le hden.le)
            linarith [show α ^ D * ((Y_int : ℝ) ^ η) ^ (-D) / (1 - α ^ (-D)) =
              α ^ D / (1 - α ^ (-D)) * ((Y_int : ℝ) ^ η) ^ (-D) by ring]
          have hLate_sum : ∑ i ∈ Finset.range j, (xSeq i) ^ (-c_late) ≤
              (K_late / (1 - rLate)) * (Y_int : ℝ) ^ (-δ) := by
            have hterm : ∀ i ∈ Finset.range j, (xSeq i) ^ (-c_late) ≤ K_late * (Y_int : ℝ) ^ (-δ) * rLate ^ i := by
              intro i _
              have hlogu_ge_inv : 1 / α ≤ Real.log u :=
                le_trans (div_le_div_of_nonneg_right hB_ge1 hα_pos.le) hlogu_gt.le
              have hbern := bernoulli_ge_one_add_ext hα i
              have hexp_ge : c_late * Real.log u + (i : ℝ) * (c_late * (α - 1) / α) ≤
                  c_late * (α ^ i * Real.log u) := by
                have hsub : c_late * (α - 1) / α ≤ c_late * (α - 1) * Real.log u := by
                  have := mul_le_mul_of_nonneg_left hlogu_ge_inv (mul_nonneg hc_late.le (by linarith : 0 ≤ α - 1))
                  rwa [mul_one_div] at this
                have h1 := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg i)
                have h3 := mul_le_mul_of_nonneg_right hbern (mul_nonneg hc_late.le hlogu_pos.le)
                linarith
              have hpow_eq : (xSeq i) ^ (-c_late) = Real.exp (-(c_late * (α ^ i * Real.log u))) := by
                rw [Real.rpow_def_of_pos (hxSeq_pos i), hlog_xSeq i]; congr 1; ring
              have hrhs_eq : u ^ (-c_late) * rLate ^ i =
                  Real.exp (-(c_late * Real.log u + (i : ℝ) * (c_late * (α - 1) / α))) := by
                rw [Real.rpow_def_of_pos hu_pos, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
              have hu_le := rpow_neg_late_bound_ext hYint_ge1_z hα hc_late hδ hη hu_gt_Zinv.le
              calc (xSeq i) ^ (-c_late) = Real.exp (-(c_late * (α ^ i * Real.log u))) := hpow_eq
                _ ≤ Real.exp (-(c_late * Real.log u + (i : ℝ) * (c_late * (α - 1) / α))) :=
                    Real.exp_le_exp.mpr (by linarith)
                _ = u ^ (-c_late) * rLate ^ i := hrhs_eq.symm
                _ ≤ K_late * (Y_int : ℝ) ^ (-δ) * rLate ^ i :=
                    mul_le_mul_of_nonneg_right hu_le (pow_nonneg hrLate_pos.le i)
            calc ∑ i ∈ Finset.range j, (xSeq i) ^ (-c_late)
                ≤ ∑ i ∈ Finset.range j, K_late * (Y_int : ℝ) ^ (-δ) * rLate ^ i := Finset.sum_le_sum hterm
              _ = K_late * (Y_int : ℝ) ^ (-δ) * ∑ i ∈ Finset.range j, rLate ^ i := (Finset.mul_sum _ _ _).symm
              _ ≤ K_late * (Y_int : ℝ) ^ (-δ) * (rLate ^ 0 / (1 - rLate)) := by
                  rw [Finset.range_eq_Ico]
                  exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hrLate_pos.le hrLate_lt1) (by positivity)
              _ = (K_late / (1 - rLate)) * (Y_int : ℝ) ^ (-δ) := by rw [pow_zero]; ring
          let wH : ℤ → ℝ := fun n => (1 / (|n| : ℝ)) / (∑ m ∈ Shell, (1 / (|m| : ℝ)))
          have hY_le_flx : Y_int ≤ ⌊x⌋ := Int.le_floor.mpr (hYint_guard.trans hx_gt_Zinv.le)
          have htop := signed_one_step_transfer T hY_le_flx (stepK j) (cumK j)
            Shell (suppS (x ^ α)) wH (wS (x ^ α))
            (signedHarmonic_nonneg_and_dominates hX' (fun _ => True)).1 (fun n _ => hwS_nn _ n)
            (by linarith : 0 ≤ C_H) (hNarrowSigned X' hX'2 _)
            (by simpa only [stepK, hxSeq_j] using hLateHSigned X' hX'2)
          have hlogx_bound : (Real.log x) ^ (-D) ≤ α ^ D * (Y_int : ℝ) ^ (-δ) := by
            have hlogx_ge : (Y_int : ℝ) ^ η / α ≤ Real.log x := by
              have h1 := Real.log_le_log hZ_inv_pos hx_gt_Zinv.le
              rw [Real.log_rpow hZ_pos, hlogZ] at h1
              linarith [show (1 / α) * (Y_int : ℝ) ^ η = (Y_int : ℝ) ^ η / α by ring]
            calc (Real.log x) ^ (-D) ≤ ((Y_int : ℝ) ^ η / α) ^ (-D) :=
                  Real.rpow_le_rpow_of_nonpos (div_pos hB_pos hα_pos) hlogx_ge (by linarith)
              _ = α ^ D * ((Y_int : ℝ) ^ η) ^ (-D) := by
                  rw [Real.div_rpow hB_pos.le hα_pos.le, Real.rpow_neg hα_pos.le, div_inv_eq_mul, mul_comm]
              _ ≤ α ^ D * (Y_int : ℝ) ^ (-δ) :=
                  mul_le_mul_of_nonneg_left hY_pow_D (Real.rpow_pos_of_pos hα_pos _).le
          have hx_late_bound := rpow_neg_late_bound_ext hYint_ge1_z hα hc_late hδ hη hx_gt_Zinv.le
          have hdead_le : stepK j + cumK j ≤ ⌈C_dead * Real.log (2 * (X' : ℝ))⌉₊ := by
            have hsum_step : ((∑ i ∈ Finset.range (j + 1), stepK i : ℕ) : ℝ) ≤
                (C_step + α) / (α - 1) * Real.log (X' : ℝ) := by
              have hterm_le : ∀ i ∈ Finset.range (j + 1),
                  (stepK i : ℝ) ≤ (C_step + α) * Real.log (xSeq i) := fun i _ => by
                have hge : 1 / α ≤ Real.log (xSeq i) := by
                  have hlu : 1 / α ≤ Real.log u := le_trans (div_le_div_of_nonneg_right hB_ge1 hα_pos.le) hlogu_gt.le
                  rw [hlog_xSeq i]
                  calc 1 / α = 1 * (1 / α) := (one_mul _).symm
                    _ ≤ α ^ i * Real.log u := mul_le_mul (one_le_pow₀ hα.le) hlu (by positivity) (by positivity)
                have h1 : (1 : ℝ) ≤ α * Real.log (xSeq i) := by
                  have := mul_le_mul_of_nonneg_left hge hα_pos.le
                  rwa [mul_one_div_cancel hα_pos.ne'] at this
                have hlog_nn : 0 ≤ Real.log (xSeq i) := by
                  rw [hlog_xSeq i]; exact mul_nonneg (pow_nonneg hα_pos.le i) hlogu_pos.le
                have hceil_lt := Nat.ceil_lt_add_one (mul_nonneg hC_step.le hlog_nn)
                rw [add_mul]; linarith
              have hsum1 : ((∑ i ∈ Finset.range (j + 1), stepK i : ℕ) : ℝ) ≤
                  (C_step + α) * (Real.log u * ∑ i ∈ Finset.range (j + 1), α ^ i) := by
                rw [Nat.cast_sum]
                calc ∑ i ∈ Finset.range (j + 1), (stepK i : ℝ)
                    ≤ ∑ i ∈ Finset.range (j + 1), (C_step + α) * Real.log (xSeq i) := Finset.sum_le_sum hterm_le
                  _ = (C_step + α) * (Real.log u * ∑ i ∈ Finset.range (j + 1), α ^ i) := by
                      rw [Finset.mul_sum, Finset.mul_sum]
                      refine Finset.sum_congr rfl fun i _ => by rw [hlog_xSeq i]; ring
              have hgeom2 := (scale_tower_geometric_sums hα hD hB_pos (fun i => Real.log (xSeq i)) hlog_xSeq_ge).2 j
              have hlog_eq : Real.log u * (α / (α - 1) * α ^ j) = Real.log (X' : ℝ) / (α - 1) := by
                have hux : α ^ j * Real.log u = Real.log (X' : ℝ) / α := by rw [← hlog_xSeq j, hxSeq_j, hlogx]
                calc Real.log u * (α / (α - 1) * α ^ j) = α / (α - 1) * (α ^ j * Real.log u) := by ring
                  _ = α / (α - 1) * (Real.log (X' : ℝ) / α) := by rw [hux]
                  _ = Real.log (X' : ℝ) / (α - 1) := by field_simp [hα_pos.ne']
              calc ((∑ i ∈ Finset.range (j + 1), stepK i : ℕ) : ℝ)
                  ≤ (C_step + α) * (Real.log u * ∑ i ∈ Finset.range (j + 1), α ^ i) := hsum1
                _ ≤ (C_step + α) * (Real.log u * (α / (α - 1) * α ^ j)) :=
                    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgeom2 hlogu_pos.le) (by linarith)
                _ = (C_step + α) / (α - 1) * Real.log (X' : ℝ) := by rw [hlog_eq]; ring
            have ht0_le : (t0 : ℝ) ≤ (C_fin + (Real.log 2)⁻¹) * Real.log (2 * (X' : ℝ)) := by
              have hlog2u_pos : 0 ≤ Real.log (2 * u) :=
                Real.log_nonneg (by linarith : (1 : ℝ) ≤ 2 * u)
              have hlog2u_le : Real.log (2 * u) ≤ Real.log (2 * (X' : ℝ)) :=
                Real.log_le_log (by linarith) (by linarith)
              have hceil_t0 := Nat.ceil_lt_add_one (mul_nonneg hCfin_pos.le hlog2u_pos)
              have h1_le : (1 : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (2 * (X' : ℝ)) := by
                rw [← div_eq_inv_mul, one_le_div hln2_pos]; exact hlog2X'_ge
              have := mul_le_mul_of_nonneg_left hlog2u_le hCfin_pos.le
              rw [add_mul]; linarith
            have htot_real : ((stepK j + cumK j : ℕ) : ℝ) ≤ C_dead * Real.log (2 * (X' : ℝ)) := by
              have hnat_eq : stepK j + cumK j = t0 + ∑ i ∈ Finset.range (j + 1), stepK i := by
                dsimp only [cumK]; rw [Finset.sum_range_succ]; omega
              rw [hnat_eq, Nat.cast_add]
              have h2 := mul_le_mul_of_nonneg_left (Real.log_le_log hX'_pos (by linarith : (X' : ℝ) ≤ 2 * (X' : ℝ)))
                (div_nonneg (by linarith : 0 ≤ C_step + α) (by linarith : 0 ≤ α - 1))
              dsimp only [C_dead, C_fin] at ht0_le ⊢
              rw [add_mul, add_mul]; linarith
            exact_mod_cast (htot_real.trans (Nat.le_ceil _))
          have hsub_dead : @Finset.filter ℤ (staysAbove T Y_int ⌈C_dead * Real.log (2 * (X' : ℝ))⌉₊)
                (Classical.decPred _) Shell ⊆
              @Finset.filter ℤ (staysAbove T Y_int (stepK j + cumK j)) (Classical.decPred _) Shell := by
            intro n hn; simp only [Finset.mem_filter] at hn ⊢
            exact ⟨hn.1, fun m hm => hn.2 m (le_trans hm hdead_le)⟩
          have hdom := (signedHarmonic_nonneg_and_dominates hX' (staysAbove T Y_int (stepK j + cumK j))).2
          have hbase_j := htower_ind j le_rfl; rw [hxSeq_j] at hbase_j
          have hcomb_S : ∑ n ∈ suppS (x ^ α),
                @ite ℝ (staysAbove T Y_int (cumK j) n) (Classical.propDecidable _) (wS (x ^ α) n) 0 ≤
              (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - rLate)) * (Y_int : ℝ) ^ (-δ) := by
            have h1 := mul_le_mul_of_nonneg_left hTV_sum hC_TV
            have h2 := mul_le_mul_of_nonneg_left hLate_sum hC_late
            linarith [show C_base * (Y_int : ℝ) ^ (-δ) +
              C_TV * (α ^ D / (1 - α ^ (-D)) * (Y_int : ℝ) ^ (-δ)) +
              C_late * ((K_late / (1 - rLate)) * (Y_int : ℝ) ^ (-δ)) =
              (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - rLate)) * (Y_int : ℝ) ^ (-δ) by ring]
          have hcomb_H : ∑ n ∈ Shell,
                @ite ℝ (staysAbove T Y_int (stepK j + cumK j) n) (Classical.propDecidable _) (wH n) 0 ≤
              (C_H * (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - rLate)) +
                C_TV * α ^ D + C_late * K_late) * (Y_int : ℝ) ^ (-δ) := by
            have h1 := mul_le_mul_of_nonneg_left hcomb_S (by linarith : 0 ≤ C_H)
            have h2 := mul_le_mul_of_nonneg_left hlogx_bound hC_TV
            have h3 := mul_le_mul_of_nonneg_left hx_late_bound hC_late
            linarith [show C_H * ((C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - rLate)) * (Y_int : ℝ) ^ (-δ)) +
              C_TV * (α ^ D * (Y_int : ℝ) ^ (-δ)) + C_late * (K_late * (Y_int : ℝ) ^ (-δ)) =
              (C_H * (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - rLate)) +
                C_TV * α ^ D + C_late * K_late) * (Y_int : ℝ) ^ (-δ) by ring]
          calc (((@Finset.filter ℤ (staysAbove T Y_int ⌈C_dead * Real.log (2 * (X' : ℝ))⌉₊)
                  (Classical.decPred _) Shell).card : ℕ) : ℝ)
              ≤ 4 * (X' : ℝ) * ∑ n ∈ Shell,
                  @ite ℝ (staysAbove T Y_int (stepK j + cumK j) n) (Classical.propDecidable _) (wH n) 0 :=
                le_trans (by exact_mod_cast Finset.card_le_card hsub_dead) hdom
            _ ≤ 4 * (X' : ℝ) * ((C_H * (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - rLate)) +
                  C_TV * α ^ D + C_late * K_late) * (Y_int : ℝ) ^ (-δ)) :=
                mul_le_mul_of_nonneg_left hcomb_H (by positivity)
            _ = (4 * (C_H * (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - rLate)) +
                  C_TV * α ^ D + C_late * K_late)) * (X' : ℝ) * (Y_int : ℝ) ^ (-δ) := by ring
            _ ≤ K_shell * (X' : ℝ) * (Y_int : ℝ) ^ (-δ) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hX'_pos.le) (by positivity)
      -- Sum dyadic signed shells over `1 ≤ |n| ≤ ⌊X⌋`
      let Xn : ℕ := ⌊X⌋₊
      have hXn1 : 1 ≤ Xn := Nat.le_floor (by simpa using hX1)
      have hXn_eq : (Xn : ℤ) = ⌊X⌋ := by
        symm
        refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
        · exact_mod_cast Nat.floor_le hX_pos.le
        · exact_mod_cast Nat.lt_floor_add_one X
      have hXn_le_X : (Xn : ℝ) ≤ X := Nat.floor_le hX_pos.le
      let Lx : ℕ := Nat.log 2 Xn
      have hCdead_nn : 0 ≤ C_dead := le_trans hCfin_pos.le hCdead_ge_fin
      have hcov_X : @Finset.filter ℤ (fun n => n ≠ 0 ∧ staysAbove T Y_int ⌈C_dead * Real.log (2 * X)⌉₊ n)
            (Classical.decPred _) (Finset.Icc (-⌊X⌋) ⌊X⌋) ⊆
          (Finset.range (Lx + 1)).biUnion fun m =>
            @Finset.filter ℤ (staysAbove T Y_int ⌈C_dead * Real.log (2 * ((2 ^ m : ℕ) : ℝ))⌉₊)
              (Classical.decPred _)
              (Finset.Ico ((2 ^ m : ℕ) : ℤ) (2 * ((2 ^ m : ℕ) : ℤ)) ∪
                Finset.Ioc (-(2 * ((2 ^ m : ℕ) : ℤ))) (-((2 ^ m : ℕ) : ℤ))) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range] at hn ⊢
        obtain ⟨⟨hn_lo, hn_hi⟩, hn0, hstay⟩ := hn
        have hna1 : 1 ≤ n.natAbs := by omega
        have hna_le : n.natAbs ≤ Xn := by omega
        let m : ℕ := Nat.log 2 n.natAbs
        have hm_le : m ≤ Lx := Nat.log_mono_right hna_le
        have h2m_le : 2 ^ m ≤ n.natAbs := Nat.pow_log_le_self 2 (by omega)
        have hlt2m : n.natAbs < 2 * 2 ^ m := by
          rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) n.natAbs
        have h2m_le_X : ((2 ^ m : ℕ) : ℝ) ≤ X :=
          (by exact_mod_cast h2m_le.trans hna_le : ((2 ^ m : ℕ) : ℝ) ≤ (Xn : ℝ)).trans hXn_le_X
        have hdead_m : ⌈C_dead * Real.log (2 * ((2 ^ m : ℕ) : ℝ))⌉₊ ≤ ⌈C_dead * Real.log (2 * X)⌉₊ :=
          Nat.ceil_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hCdead_nn)
        refine ⟨m, Nat.lt_succ_of_le hm_le, ?_, fun j hj => hstay j (le_trans hj hdead_m)⟩
        by_cases hnpos : 0 ≤ n
        · apply Finset.mem_union_left; rw [Finset.mem_Ico]; omega
        · apply Finset.mem_union_right; rw [Finset.mem_Ioc]; omega
      have hsum_pow : ∑ m ∈ Finset.range (Lx + 1), ((2 ^ m : ℕ) : ℝ) ≤ 2 * X := by
        have hgeom : ∑ m ∈ Finset.range (Lx + 1), (2 : ℝ) ^ m = (2 : ℝ) ^ (Lx + 1) - 1 := by
          rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
        have h2L : ((2 ^ Lx : ℕ) : ℝ) ≤ X :=
          (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : ((2 ^ Lx : ℕ) : ℝ) ≤ (Xn : ℝ)).trans hXn_le_X
        calc ∑ m ∈ Finset.range (Lx + 1), ((2 ^ m : ℕ) : ℝ)
            = ∑ m ∈ Finset.range (Lx + 1), (2 : ℝ) ^ m := by simp
          _ = (2 : ℝ) ^ (Lx + 1) - 1 := hgeom
          _ ≤ 2 * X := by rw [pow_succ']; push_cast at h2L; linarith
      have hY_half : Y / 2 ≤ (Y_int : ℝ) := by
        have h1 : Y - 1 ≤ (Y_int : ℝ) := (Int.sub_one_lt_floor Y).le
        linarith [le_trans hY0_ge3 hY_small]
      have hYpow_le : (Y_int : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ δ * Y ^ (-δ) := by
        have h1 : (Y_int : ℝ) ^ (-δ) ≤ (Y / 2) ^ (-δ) := by
          rw [Real.rpow_neg hYint_pos.le, Real.rpow_neg (by positivity)]
          exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) δ)
            (Real.rpow_le_rpow (by positivity) hY_half hδ.le)
        have h2 : (Y / 2) ^ (-δ) = (2 : ℝ) ^ δ * Y ^ (-δ) := by
          rw [Real.div_rpow hY_pos.le (by norm_num), Real.rpow_neg hY_pos.le,
            Real.rpow_neg (by norm_num), div_inv_eq_mul, mul_comm]
        linarith
      have h2Ks_le : 2 * K_shell * (2 : ℝ) ^ δ ≤ K_δ := le_trans (le_max_left _ _) (by dsimp only [K_δ]; linarith)
      calc (((@Finset.filter ℤ (fun n => n ≠ 0 ∧ staysAbove T Y_int ⌈C_dead * Real.log (2 * X)⌉₊ n)
              (Classical.decPred _) (Finset.Icc (-⌊X⌋) ⌊X⌋)).card : ℕ) : ℝ)
          ≤ ∑ m ∈ Finset.range (Lx + 1),
              (((@Finset.filter ℤ (staysAbove T Y_int ⌈C_dead * Real.log (2 * ((2 ^ m : ℕ) : ℝ))⌉₊)
                (Classical.decPred _)
                (Finset.Ico ((2 ^ m : ℕ) : ℤ) (2 * ((2 ^ m : ℕ) : ℤ)) ∪
                  Finset.Ioc (-(2 * ((2 ^ m : ℕ) : ℤ))) (-((2 ^ m : ℕ) : ℤ)))).card : ℕ) : ℝ) := by
            exact_mod_cast (Finset.card_le_card hcov_X).trans Finset.card_biUnion_le
        _ ≤ ∑ m ∈ Finset.range (Lx + 1), K_shell * ((2 ^ m : ℕ) : ℝ) * (Y_int : ℝ) ^ (-δ) :=
            Finset.sum_le_sum fun m _ => hshell_all (2 ^ m) (Nat.one_le_pow m 2 (by decide))
        _ = (K_shell * (Y_int : ℝ) ^ (-δ)) * ∑ m ∈ Finset.range (Lx + 1), ((2 ^ m : ℕ) : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
        _ ≤ (K_shell * (Y_int : ℝ) ^ (-δ)) * (2 * X) :=
            mul_le_mul_of_nonneg_left hsum_pow (by positivity)
        _ ≤ (K_shell * ((2 : ℝ) ^ δ * Y ^ (-δ))) * (2 * X) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hYpow_le hKshell_nn) (by positivity)
        _ = (2 * K_shell * (2 : ℝ) ^ δ) * X * Y ^ (-δ) := by ring
        _ ≤ K_δ * X * Y ^ (-δ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2Ks_le hX_pos.le)
              (Real.rpow_pos_of_pos hY_pos (-δ)).le
  refine ⟨K_δ, hKδ_pos, hmain, fun X Y hX1 hY1 => ?_⟩
  have hsub : @Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊)
        (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋) ⊆
      @Finset.filter ℤ (fun n => n ≠ 0 ∧ staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊ n)
        (Classical.decPred _) (Finset.Icc (-⌊X⌋) ⌊X⌋) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨by omega, hn.1.2⟩, by omega, hn.2⟩
  exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (hmain X Y hX1 hY1)

/-! ## 3. Theorem 1(c): Decimal `T_10` Polylogarithmic Descent, Trajectory Law, and First-Passage Clock -/

private theorem T10Int_natCast (n : ℕ) : T10Int (n : ℤ) = (T10 n : ℤ) := by
  unfold T10Int T10
  by_cases hev : n % 2 = 0
  · have hz : (n : ℤ) % 2 = 0 := by omega
    rw [if_pos hz, if_pos hev]; omega
  · have hz : ¬ (n : ℤ) % 2 = 0 := by omega
    rw [if_neg hz, if_neg hev]
    have hmod : (n : ℤ) % 10 = ((n % 10 : ℕ) : ℤ) := by omega
    rw [hmod]; omega

private theorem T10Int_iter_natCast (j n : ℕ) : T10Int^[j] (n : ℤ) = (T10^[j] n : ℤ) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, T10Int_natCast]

private theorem T10_pos_preserve {n : ℕ} (hn : 1 ≤ n) : 1 ≤ T10 n := by
  unfold T10
  split_ifs with hev
  · omega
  · have : 1 ≤ n % 10 := by omega
    have : 1 ≤ (n % 10) * n := Nat.mul_le_mul this hn
    omega

private theorem T10_iter_pos {n : ℕ} (hn : 1 ≤ n) (j : ℕ) : 1 ≤ T10^[j] n := by
  induction j with
  | zero => exact hn
  | succ j ih => rw [Function.iterate_succ_apply']; exact T10_pos_preserve ih

private theorem T10PrimeExp_add (p j i n : ℕ) :
    T10PrimeExp p (j + i) n = T10PrimeExp p j n + T10PrimeExp p i (T10^[j] n) := by
  unfold T10PrimeExp
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [add_comm j k, Function.iterate_add_apply]

private theorem T10PrimeExp_le_two_mul (p i n : ℕ) : T10PrimeExp p i n ≤ 2 * i := by
  unfold T10PrimeExp
  refine (Finset.sum_le_sum (g := fun _ => 2) fun k _ => ?_).trans_eq ?_
  · dsimp only; split_ifs <;> omega
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_comm]

private theorem T10PrimeExp_succ_3 (i n : ℕ) : T10PrimeExp 3 (i + 1) n = T10PrimeExp 3 i n +
    (if T10^[i] n % 2 = 0 then 0 else if T10^[i] n % 10 = 3 then 1 else if T10^[i] n % 10 = 9 then 2 else 0) := by
  unfold T10PrimeExp; rw [Finset.sum_range_succ]; dsimp only; split_ifs <;> omega

private theorem T10PrimeExp_succ_5 (i n : ℕ) : T10PrimeExp 5 (i + 1) n = T10PrimeExp 5 i n +
    (if T10^[i] n % 2 = 0 then 0 else if T10^[i] n % 10 = 5 then 1 else 0) := by
  unfold T10PrimeExp; rw [Finset.sum_range_succ]; dsimp only; split_ifs <;> omega

private theorem T10PrimeExp_succ_7 (i n : ℕ) : T10PrimeExp 7 (i + 1) n = T10PrimeExp 7 i n +
    (if T10^[i] n % 2 = 0 then 0 else if T10^[i] n % 10 = 7 then 1 else 0) := by
  unfold T10PrimeExp; rw [Finset.sum_range_succ]; dsimp only; split_ifs <;> omega

private theorem T10_a_step_prod_and_S10 (n i : ℕ) :
    let a10 : ℤ → ℤ := fun x => if x % 2 = 0 then 1 else x % 10
    (∏ k ∈ Finset.range i, a10 (T10Int^[k] (n : ℤ))) =
      ((3 ^ T10PrimeExp 3 i n * 5 ^ T10PrimeExp 5 i n * 7 ^ T10PrimeExp 7 i n : ℕ) : ℤ) ∧
    (T10PrimeExp 3 i n : ℝ) * Real.log 3 + (T10PrimeExp 5 i n : ℝ) * Real.log 5 +
      (T10PrimeExp 7 i n : ℝ) * Real.log 7 - (i : ℝ) * Real.log 2 =
      ∑ k ∈ Finset.range i, Real.log (|(a10 (T10Int^[k] (n : ℤ)) : ℝ)| / 2) := by
  intro a10
  induction i with
  | zero => simp [T10PrimeExp]
  | succ i ih =>
    have hstep_fac : ∀ m : ℕ,
        let e3 : ℕ := if m % 2 = 0 then 0 else if m % 10 = 3 then 1 else if m % 10 = 9 then 2 else 0
        let e5 : ℕ := if m % 2 = 0 then 0 else if m % 10 = 5 then 1 else 0
        let e7 : ℕ := if m % 2 = 0 then 0 else if m % 10 = 7 then 1 else 0
        a10 (m : ℤ) = ((3 ^ e3 * 5 ^ e5 * 7 ^ e7 : ℕ) : ℤ) ∧
        (e3 : ℝ) * Real.log 3 + (e5 : ℝ) * Real.log 5 + (e7 : ℝ) * Real.log 7 - Real.log 2 =
          Real.log (|(a10 (m : ℤ) : ℝ)| / 2) := by
      intro m e3 e5 e7
      have hm10 : m % 10 = 0 ∨ m % 10 = 1 ∨ m % 10 = 2 ∨ m % 10 = 3 ∨ m % 10 = 4 ∨
          m % 10 = 5 ∨ m % 10 = 6 ∨ m % 10 = 7 ∨ m % 10 = 8 ∨ m % 10 = 9 := by omega
      have h1_a : ∀ d : ℕ, 1 ≤ d → Real.log (|(d : ℝ)| / 2) = Real.log (d : ℝ) - Real.log 2 := fun d hd => by
        rw [abs_of_pos (by exact_mod_cast hd), Real.log_div (by exact_mod_cast (by omega : d ≠ 0)) (by norm_num)]
      dsimp only [a10, e3, e5, e7]
      rcases hm10 with h | h | h | h | h | h | h | h | h | h
      · have hev : m % 2 = 0 := by omega
        have hevz : (m : ℤ) % 2 = 0 := by omega
        simp only [hev, hevz, ↓reduceIte, Int.cast_one, Nat.cast_zero, zero_mul, add_zero, zero_sub]
        exact ⟨by norm_num, by rw [show |(1 : ℝ)| = |((1 : ℕ) : ℝ)| by norm_num, h1_a 1 le_rfl]; simp⟩
      · have ho : ¬ m % 2 = 0 := by omega
        have hoz : ¬ (m : ℤ) % 2 = 0 := by omega
        have hm1 : (m : ℤ) % 10 = 1 := by omega
        simp only [ho, hoz, h, hm1, ↓reduceIte, OfNat.one_ne_ofNat, Nat.reduceEqDiff, Int.cast_one,
          Nat.cast_zero, zero_mul, add_zero, zero_sub]
        exact ⟨by norm_num, by rw [show |(1 : ℝ)| = |((1 : ℕ) : ℝ)| by norm_num, h1_a 1 le_rfl]; simp⟩
      · have hev : m % 2 = 0 := by omega
        have hevz : (m : ℤ) % 2 = 0 := by omega
        simp only [hev, hevz, ↓reduceIte, Int.cast_one, Nat.cast_zero, zero_mul, add_zero, zero_sub]
        exact ⟨by norm_num, by rw [show |(1 : ℝ)| = |((1 : ℕ) : ℝ)| by norm_num, h1_a 1 le_rfl]; simp⟩
      · have ho : ¬ m % 2 = 0 := by omega
        have hoz : ¬ (m : ℤ) % 2 = 0 := by omega
        have hm3 : (m : ℤ) % 10 = 3 := by omega
        simp only [ho, hoz, h, hm3, ↓reduceIte, Nat.reduceEqDiff, Int.cast_ofNat,
          Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, add_zero]
        exact ⟨by norm_num, by rw [show |(3 : ℝ)| = |((3 : ℕ) : ℝ)| by norm_num, h1_a 3 (by decide)]; simp⟩
      · have hev : m % 2 = 0 := by omega
        have hevz : (m : ℤ) % 2 = 0 := by omega
        simp only [hev, hevz, ↓reduceIte, Int.cast_one, Nat.cast_zero, zero_mul, add_zero, zero_sub]
        exact ⟨by norm_num, by rw [show |(1 : ℝ)| = |((1 : ℕ) : ℝ)| by norm_num, h1_a 1 le_rfl]; simp⟩
      · have ho : ¬ m % 2 = 0 := by omega
        have hoz : ¬ (m : ℤ) % 2 = 0 := by omega
        have hm5 : (m : ℤ) % 10 = 5 := by omega
        simp only [ho, hoz, h, hm5, ↓reduceIte, Nat.reduceEqDiff, Int.cast_ofNat,
          Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add, add_zero]
        exact ⟨by norm_num, by rw [show |(5 : ℝ)| = |((5 : ℕ) : ℝ)| by norm_num, h1_a 5 (by decide)]; simp⟩
      · have hev : m % 2 = 0 := by omega
        have hevz : (m : ℤ) % 2 = 0 := by omega
        simp only [hev, hevz, ↓reduceIte, Int.cast_one, Nat.cast_zero, zero_mul, add_zero, zero_sub]
        exact ⟨by norm_num, by rw [show |(1 : ℝ)| = |((1 : ℕ) : ℝ)| by norm_num, h1_a 1 le_rfl]; simp⟩
      · have ho : ¬ m % 2 = 0 := by omega
        have hoz : ¬ (m : ℤ) % 2 = 0 := by omega
        have hm7 : (m : ℤ) % 10 = 7 := by omega
        simp only [ho, hoz, h, hm7, ↓reduceIte, Nat.reduceEqDiff, Int.cast_ofNat,
          Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, zero_add]
        exact ⟨by norm_num, by rw [show |(7 : ℝ)| = |((7 : ℕ) : ℝ)| by norm_num, h1_a 7 (by decide)]; simp⟩
      · have hev : m % 2 = 0 := by omega
        have hevz : (m : ℤ) % 2 = 0 := by omega
        simp only [hev, hevz, ↓reduceIte, Int.cast_one, Nat.cast_zero, zero_mul, add_zero, zero_sub]
        exact ⟨by norm_num, by rw [show |(1 : ℝ)| = |((1 : ℕ) : ℝ)| by norm_num, h1_a 1 le_rfl]; simp⟩
      · have ho : ¬ m % 2 = 0 := by omega
        have hoz : ¬ (m : ℤ) % 2 = 0 := by omega
        have hm9 : (m : ℤ) % 10 = 9 := by omega
        simp only [ho, hoz, h, hm9, ↓reduceIte, Nat.reduceEqDiff, Int.cast_ofNat,
          Nat.cast_zero, zero_mul, add_zero]
        refine ⟨by norm_num, ?_⟩
        rw [show |(9 : ℝ)| = |((9 : ℕ) : ℝ)| by norm_num, h1_a 9 (by decide),
          show ((9 : ℕ) : ℝ) = (3 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    have hstep := hstep_fac (T10^[i] n)
    have hpe3 := T10PrimeExp_succ_3 i n
    have hpe5 := T10PrimeExp_succ_5 i n
    have hpe7 := T10PrimeExp_succ_7 i n
    constructor
    · rw [Finset.prod_range_succ, ih.1, T10Int_iter_natCast, hstep.1, hpe3, hpe5, hpe7]
      push_cast; rw [pow_add, pow_add, pow_add]; ring
    · rw [Finset.sum_range_succ, ← ih.2, T10Int_iter_natCast, ← hstep.2, hpe3, hpe5, hpe7]
      push_cast; ring

private theorem decimal_10_spectral_lift :
    let a10 : ℤ → ℤ := fun x => if x % 2 = 0 then 1 else x % 10
    let v10 : Fin 10 → ℝ := fun q =>
      (|(a10 (q.val : ℤ) : ℝ)| / 2) ^ (27 / 250 : ℝ) *
        (barrierVec ⟨(T10 q.val) % 5, Nat.mod_lt _ (by decide)⟩ : ℝ)
    (∀ q : Fin 10, (10 ^ 9 : ℝ) ≤ v10 q ∧ v10 q ≤ (10 ^ 11 : ℝ)) ∧
    (∀ q : Fin 10, ((1 : ℝ) / 2) * ∑ k : Fin 2,
      ((|(a10 (q.val : ℤ) : ℝ)| / 2) ^ (27 / 250 : ℝ)) *
        v10 ⟨(T10Int ((q.val : ℤ) + (k.val : ℤ) * 10) % 10).toNat % 10, Nat.mod_lt _ (by decide)⟩ ≤
      ((barrierRNum : ℝ) / (barrierRDen : ℝ)) * v10 q) := by
  intro a10 v10
  have ha10_bounds : ∀ q : Fin 10, (1 / 2 : ℝ) ≤ |(a10 (q.val : ℤ) : ℝ)| / 2 ∧
      |(a10 (q.val : ℤ) : ℝ)| / 2 ≤ 9 / 2 := by
    intro q; dsimp only [a10]; fin_cases q <;> norm_num
  have hpow_lo : ∀ q : Fin 10, (1 / 2 : ℝ) ≤ (|(a10 (q.val : ℤ) : ℝ)| / 2) ^ (27 / 250 : ℝ) := by
    intro q
    have h1 := (ha10_bounds q).1
    have h2 : ((1 / 2 : ℝ) ^ (1 : ℝ)) ≤ (1 / 2 : ℝ) ^ (27 / 250 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h2
    exact h2.trans (Real.rpow_le_rpow (by norm_num) h1 (by norm_num))
  have hpow_hi : ∀ q : Fin 10, (|(a10 (q.val : ℤ) : ℝ)| / 2) ^ (27 / 250 : ℝ) ≤ 9 / 2 := by
    intro q
    have h1 := (ha10_bounds q).2
    have h2 : (9 / 2 : ℝ) ^ (27 / 250 : ℝ) ≤ (9 / 2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h2
    exact (Real.rpow_le_rpow (by linarith [(ha10_bounds q).1]) h1 (by norm_num)).trans h2
  have hbv_bd : ∀ c : Fin 5, (8 * 10 ^ 9 : ℝ) ≤ (barrierVec c : ℝ) ∧ (barrierVec c : ℝ) ≤ (10 ^ 10 : ℝ) := by
    intro c; fin_cases c <;> unfold barrierVec <;> norm_num
  constructor
  · intro q
    have hlo := hpow_lo q; have hhi := hpow_hi q
    have hbv := hbv_bd ⟨(T10 q.val) % 5, Nat.mod_lt _ (by decide)⟩
    dsimp only [v10]
    exact ⟨by nlinarith, by nlinarith⟩
  · intro q
    set u : Fin 5 := ⟨(T10 q.val) % 5, Nat.mod_lt _ (by decide)⟩
    have hrow := decimal_perron_rows_and_scaled_log_R_bounds.1 u
    have hbv_pos : (0 : ℝ) < (barrierVec u : ℝ) := by linarith [(hbv_bd u).1]
    have hrow_mul : (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(27 / 250 : ℝ)) * (barrierVec (decEvenChart u) : ℝ) +
          ((decDigit u : ℝ) / 2) ^ (27 / 250 : ℝ) * (barrierVec (decOddChart u) : ℝ)) ≤
        ((barrierRNum : ℝ) / (barrierRDen : ℝ)) * (barrierVec u : ℝ) :=
      (div_le_iff₀ hbv_pos).mp hrow
    have h12_eq' : (2 : ℝ) ^ (-(27 / 250 : ℝ)) = (1 / 2 : ℝ) ^ (27 / 250 : ℝ) := by
      rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]
    have hsum_lifts : v10 ⟨(T10Int ((q.val : ℤ) + (0 : ℕ) * 10) % 10).toNat % 10, Nat.mod_lt _ (by decide)⟩ +
        v10 ⟨(T10Int ((q.val : ℤ) + (1 : ℕ) * 10) % 10).toNat % 10, Nat.mod_lt _ (by decide)⟩ =
        (2 : ℝ) ^ (-(27 / 250 : ℝ)) * (barrierVec (decEvenChart u) : ℝ) +
          ((decDigit u : ℝ) / 2) ^ (27 / 250 : ℝ) * (barrierVec (decOddChart u) : ℝ) := by
      rw [h12_eq']
      dsimp only [v10, a10, u]
      fin_cases q <;> (norm_num [T10, T10Int, decEvenChart, decOddChart, decDigit]; try ring)
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one]
    have hlhs : ((1 : ℝ) / 2) *
        (((|(a10 (q.val : ℤ) : ℝ)| / 2) ^ (27 / 250 : ℝ)) *
          v10 ⟨(T10Int ((q.val : ℤ) + (0 : ℕ) * 10) % 10).toNat % 10, Nat.mod_lt _ (by decide)⟩ +
         ((|(a10 (q.val : ℤ) : ℝ)| / 2) ^ (27 / 250 : ℝ)) *
          v10 ⟨(T10Int ((q.val : ℤ) + (1 : ℕ) * 10) % 10).toNat % 10, Nat.mod_lt _ (by decide)⟩) =
        ((|(a10 (q.val : ℤ) : ℝ)| / 2) ^ (27 / 250 : ℝ)) *
        ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-(27 / 250 : ℝ)) * (barrierVec (decEvenChart u) : ℝ) +
          ((decDigit u : ℝ) / 2) ^ (27 / 250 : ℝ) * (barrierVec (decOddChart u) : ℝ))) := by
      rw [← mul_add, hsum_lifts]; ring
    rw [hlhs]
    have hfactor_nn : 0 ≤ (|(a10 (q.val : ℤ) : ℝ)| / 2) ^ (27 / 250 : ℝ) := by
      have := hpow_lo q; linarith
    have hmul := mul_le_mul_of_nonneg_left hrow_mul hfactor_nn
    dsimp only [v10, u] at hmul ⊢
    linarith

private theorem decimal_mu_eq_log_ratio :
    (4 / 15 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 + (1 / 30 : ℝ) * Real.log 7 - Real.log 2 =
      (1 / 30 : ℝ) * Real.log (((3 ^ 8 * 5 ^ 5 * 7 : ℕ) : ℝ) / (2 ^ 30 : ℝ)) := by
  have h1 : (((3 ^ 8 * 5 ^ 5 * 7 : ℕ) : ℝ) / (2 ^ 30 : ℝ)) =
      ((3 : ℝ) ^ (8 : ℕ) * (5 : ℝ) ^ (5 : ℕ) * (7 : ℝ)) / (2 : ℝ) ^ (30 : ℕ) := by push_cast; ring
  rw [h1, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast; ring

private theorem T10_log_step_bound {x : ℕ} {y : ℝ} (hy_pos : 0 < y) (hxy : y < (x : ℝ)) :
    let a10 : ℤ → ℤ := fun z => if z % 2 = 0 then 1 else z % 10
    0 ≤ Real.log ((T10 x : ℕ) : ℝ) - Real.log (x : ℝ) - Real.log (|(a10 (x : ℤ) : ℝ)| / 2) ∧
    Real.log ((T10 x : ℕ) : ℝ) - Real.log (x : ℝ) - Real.log (|(a10 (x : ℤ) : ℝ)| / 2) ≤ 1 / y := by
  intro a10
  have hx_pos : (0 : ℝ) < (x : ℝ) := lt_trans hy_pos hxy
  have hx1 : 1 ≤ x := by
    have : 0 < x := by exact_mod_cast hx_pos
    omega
  by_cases hev : x % 2 = 0
  · have hevz : (x : ℤ) % 2 = 0 := by omega
    have hT : (T10 x : ℝ) = (x : ℝ) / 2 := by
      unfold T10; rw [if_pos hev]
      have : 2 * (x / 2) = x := by omega
      have hr : (2 : ℝ) * ((x / 2 : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast this
      linarith
    have ha : |(a10 (x : ℤ) : ℝ)| / 2 = 1 / 2 := by dsimp only [a10]; rw [if_pos hevz]; norm_num
    rw [hT, ha, Real.log_div hx_pos.ne' (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one]
    have hinv_nn : (0 : ℝ) ≤ 1 / y := div_nonneg zero_le_one hy_pos.le
    exact ⟨by linarith, by linarith⟩
  · have hoz : ¬ (x : ℤ) % 2 = 0 := by omega
    have hd1 : 1 ≤ x % 10 := by omega
    have hd_pos : (0 : ℝ) < ((x % 10 : ℕ) : ℝ) := by exact_mod_cast hd1
    have h2T : 2 * T10 x = (x % 10) * x + 1 := by
      unfold T10; rw [if_neg hev]
      have hd_odd : (x % 10) % 2 = 1 := by omega
      have hprod_odd : ((x % 10) * x) % 2 = 1 := by rw [Nat.mul_mod, hd_odd]; omega
      omega
    have hT_r : (T10 x : ℝ) = ((x % 10 : ℕ) : ℝ) / 2 * (x : ℝ) * (1 + 1 / (((x % 10 : ℕ) : ℝ) * (x : ℝ))) := by
      have hr : (2 : ℝ) * (T10 x : ℝ) = ((x % 10 : ℕ) : ℝ) * (x : ℝ) + 1 := by exact_mod_cast h2T
      field_simp [hd_pos.ne', hx_pos.ne']; linarith
    have ha : |(a10 (x : ℤ) : ℝ)| / 2 = ((x % 10 : ℕ) : ℝ) / 2 := by
      dsimp only [a10]; rw [if_neg hoz]
      have hm : (x : ℤ) % 10 = ((x % 10 : ℕ) : ℤ) := by omega
      rw [hm, Int.cast_natCast, abs_of_pos hd_pos]
    rw [hT_r, ha, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) hx_pos.ne']
    have hdiff : Real.log (((x % 10 : ℕ) : ℝ) / 2) + Real.log (x : ℝ) +
        Real.log (1 + 1 / (((x % 10 : ℕ) : ℝ) * (x : ℝ))) - Real.log (x : ℝ) -
        Real.log (((x % 10 : ℕ) : ℝ) / 2) = Real.log (1 + 1 / (((x % 10 : ℕ) : ℝ) * (x : ℝ))) := by ring
    rw [hdiff]
    refine ⟨Real.log_nonneg (by linarith [div_nonneg zero_le_one (mul_nonneg hd_pos.le hx_pos.le)]), ?_⟩
    have hlog_le : Real.log (1 + 1 / (((x % 10 : ℕ) : ℝ) * (x : ℝ))) ≤ 1 / (((x % 10 : ℕ) : ℝ) * (x : ℝ)) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / (((x % 10 : ℕ) : ℝ) * (x : ℝ)))
      linarith
    have hden_ge : y ≤ ((x % 10 : ℕ) : ℝ) * (x : ℝ) := by
      have hd1_r : (1 : ℝ) ≤ ((x % 10 : ℕ) : ℝ) := by exact_mod_cast hd1
      nlinarith
    exact hlog_le.trans (one_div_le_one_div_of_le hy_pos hden_ge)

private theorem log_rpow_lt_self_of_large {B : ℝ} (hB : 0 ≤ B) :
    ∃ X1 : ℝ, 16 ≤ X1 ∧ ∀ X : ℝ, X1 ≤ X → (Real.log X) ^ B < X / 2 := by
  let m : ℕ := ⌈B⌉₊ + 2
  have hm_ge2 : 2 ≤ m := by omega
  have hBm : B ≤ (m : ℝ) - 1 := by
    have h1 : B ≤ (⌈B⌉₊ : ℝ) := Nat.le_ceil B
    dsimp only [m]; push_cast; linarith
  let X1 : ℝ := max 16 (Real.exp ((4 * (m.factorial : ℝ)) + 2))
  refine ⟨X1, le_max_left _ _, fun X hX => ?_⟩
  have hX16 : 16 ≤ X := le_trans (le_max_left _ _) hX
  have hX_pos : 0 < X := by linarith
  have hlogX_ge : 4 * (m.factorial : ℝ) + 2 ≤ Real.log X := by
    have h1 : Real.exp (4 * (m.factorial : ℝ) + 2) ≤ X := le_trans (le_max_right _ _) hX
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogX_ge1 : 1 ≤ Real.log X := by
    have : (0 : ℝ) ≤ 4 * (m.factorial : ℝ) := by positivity
    linarith
  have hpow_exp : (Real.log X) ^ m / (m.factorial : ℝ) ≤ X := by
    have h1 : (Real.log X) ^ m / (m.factorial : ℝ) ≤
        ∑ k ∈ Finset.range (m + 1), (Real.log X) ^ k / (k.factorial : ℝ) :=
      Finset.single_le_sum (f := fun k => (Real.log X) ^ k / (k.factorial : ℝ))
        (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
    calc (Real.log X) ^ m / (m.factorial : ℝ)
        ≤ Real.exp (Real.log X) := h1.trans (Real.sum_le_exp_of_nonneg (by linarith) (m + 1))
      _ = X := Real.exp_log hX_pos
  have hfact_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hpow_le : (Real.log X) ^ B ≤ (Real.log X) ^ ((m : ℝ) - 1) :=
    Real.rpow_le_rpow_of_exponent_le hlogX_ge1 hBm
  have hdiv_eq : (Real.log X) ^ ((m : ℝ) - 1) = (Real.log X) ^ m / Real.log X := by
    rw [Real.rpow_sub (by linarith), Real.rpow_natCast, Real.rpow_one]
  have hX_div : (Real.log X) ^ m / Real.log X < X / 2 := by
    have h1 : (Real.log X) ^ m ≤ (m.factorial : ℝ) * X := by
      rwa [div_le_iff₀ hfact_pos, mul_comm] at hpow_exp
    have h2 : 2 * (m.factorial : ℝ) < Real.log X := by linarith
    rw [div_lt_iff₀ (by linarith : 0 < Real.log X)]
    have h3 : (m.factorial : ℝ) * X < (X / 2) * Real.log X := by nlinarith
    linarith
  exact lt_of_le_of_lt (hpow_le.trans_eq hdiv_eq) hX_div

private noncomputable def decMu : ℝ :=
  (4 / 15 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 + (1 / 30 : ℝ) * Real.log 7 - Real.log 2

private noncomputable def decS10 (n i : ℕ) : ℝ :=
  (T10PrimeExp 3 i n : ℝ) * Real.log 3 + (T10PrimeExp 5 i n : ℝ) * Real.log 5 +
    (T10PrimeExp 7 i n : ℝ) * Real.log 7 - (i : ℝ) * Real.log 2

private noncomputable def decU10 (lam : ℝ) (n i : ℕ) : ℝ :=
  decS10 n i + lam * (i : ℝ)

private def decA10 (x : ℤ) : ℤ :=
  if x % 2 = 0 then 1 else x % 10

private def decC10 (x : ℤ) : ℤ :=
  if x % 2 = 0 then 0 else 1

private def decGoodWin (C_A N : ℝ) (m : ℕ) : Prop :=
  let k := Nat.log 2 m
  1 ≤ k ∧ ∀ i ≤ k,
    |decS10 m i - decMu * (i : ℝ)| ≤ C_A * Real.sqrt ((k : ℝ) * Real.log N) ∧
    |(T10PrimeExp 3 i m : ℝ) - (4 / 15 : ℝ) * (i : ℝ)| ≤ C_A * Real.sqrt ((k : ℝ) * Real.log N) ∧
    |(T10PrimeExp 5 i m : ℝ) - (1 / 6 : ℝ) * (i : ℝ)| ≤ C_A * Real.sqrt ((k : ℝ) * Real.log N) ∧
    |(T10PrimeExp 7 i m : ℝ) - (1 / 30 : ℝ) * (i : ℝ)| ≤ C_A * Real.sqrt ((k : ℝ) * Real.log N)

private def decExcRec (lam : ℝ) (k : ℕ) (m : ℤ) : Prop :=
  ∀ i : ℕ, 1 ≤ i → i ≤ k → 0 < decU10 lam m.toNat i

private theorem decS10_add (n j i : ℕ) : decS10 n (j + i) = decS10 n j + decS10 (T10^[j] n) i := by
  unfold decS10
  rw [T10PrimeExp_add, T10PrimeExp_add, T10PrimeExp_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add]
  ring

private theorem decU10_add (lam : ℝ) (n j i : ℕ) :
    decU10 lam n (j + i) = decU10 lam n j + decU10 lam (T10^[j] n) i := by
  unfold decU10; rw [decS10_add, Nat.cast_add]; ring

private theorem decS10_eq_sum (n j : ℕ) :
    decS10 n j = ∑ i ∈ Finset.range j, Real.log (|(decA10 (T10Int^[i] (n : ℤ)) : ℝ)| / 2) := by
  unfold decS10 decA10; exact (T10_a_step_prod_and_S10 n j).2

private theorem decU10_eq_sum (lam : ℝ) (n j : ℕ) :
    decU10 lam n j =
      (∑ i ∈ Finset.range j, Real.log (|(decA10 (T10Int^[i] (n : ℤ)) : ℝ)| / 2)) + lam * (j : ℝ) := by
  unfold decU10; rw [decS10_eq_sum]

private theorem decT10_aff (x : ℤ) : T10Int x * 2 = decA10 x * x + decC10 x := by
  unfold T10Int decA10 decC10
  split_ifs with hev
  · omega
  · have hm : x % 10 = 1 ∨ x % 10 = 3 ∨ x % 10 = 5 ∨ x % 10 = 7 ∨ x % 10 = 9 := by omega
    rcases hm with h | h | h | h | h <;> rw [h] <;> omega

private theorem decA10_ne (x : ℤ) : decA10 x ≠ 0 := by
  unfold decA10; split_ifs <;> omega

private theorem decA10_cop (x : ℤ) : Nat.gcd (decA10 x).natAbs 2 = 1 := by
  unfold decA10; split_ifs with hev
  · decide
  · have hm : x % 10 = 1 ∨ x % 10 = 3 ∨ x % 10 = 5 ∨ x % 10 = 7 ∨ x % 10 = 9 := by omega
    rcases hm with h | h | h | h | h <;> rw [h] <;> decide

private theorem decA10_per (x y : ℤ) (hxy : x % 10 = y % 10) : decA10 x = decA10 y := by
  unfold decA10
  have h2 : x % 2 = y % 2 := by omega
  rw [h2, hxy]

private theorem decC10_per (x y : ℤ) (hxy : x % 10 = y % 10) : decC10 x = decC10 y := by
  unfold decC10
  have h2 : x % 2 = y % 2 := by omega
  rw [h2]

private theorem decS10_abs_le (m u : ℕ) : |decS10 m u| ≤ (Real.log 9 + 1) * (u : ℝ) := by
  rw [decS10_eq_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i ∈ Finset.range u, |Real.log (|(decA10 (T10Int^[i] (m : ℤ)) : ℝ)| / 2)|
      ≤ ∑ _i ∈ Finset.range u, (Real.log 9 + 1) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [T10Int_iter_natCast]
        have ha_lo : (1 : ℝ) ≤ |(decA10 (T10^[i] m : ℤ) : ℝ)| := by
          unfold decA10
          split_ifs with h
          · norm_num
          · have hz : (1 : ℤ) ≤ (T10^[i] m : ℤ) % 10 := by omega
            have hr : (1 : ℝ) ≤ (((T10^[i] m : ℤ) % 10 : ℤ) : ℝ) := by exact_mod_cast hz
            rw [abs_of_pos (by linarith)]; exact hr
        have ha_hi : |(decA10 (T10^[i] m : ℤ) : ℝ)| ≤ 9 := by
          unfold decA10
          split_ifs with h
          · norm_num
          · have hz : (T10^[i] m : ℤ) % 10 ≤ 9 := by omega
            have h0 : (0 : ℤ) ≤ (T10^[i] m : ℤ) % 10 := by omega
            rw [abs_of_nonneg (by exact_mod_cast h0)]; exact_mod_cast hz
        rw [Real.log_div (by linarith) (by norm_num), abs_le]
        have h0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
        have h1 := Real.log_nonneg ha_lo
        have h2 := Real.log_le_log (by linarith) ha_hi
        have h3 : Real.log 2 < 1 := Real.log_two_lt_d9.trans (by norm_num)
        constructor <;> linarith
    _ = (Real.log 9 + 1) * (u : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]

private theorem dec_rec_off_nat {lam : ℝ} (hlam : 0 < lam) (n j : ℕ)
    (hjrec : ∀ i < j, decU10 lam n j ≤ decU10 lam n i) :
    |((T10^[j] n : ℕ) : ℝ) - (n : ℝ) * Real.exp (decS10 n j)| ≤
      ((1 : ℝ) / 2) / (1 - Real.exp (-lam)) := by
  have hstep_r : ∀ i : ℕ, ((T10^[i + 1] n : ℕ) : ℝ) =
      ((decA10 (T10^[i] n : ℤ) : ℝ) / 2) * ((T10^[i] n : ℕ) : ℝ) + (decC10 (T10^[i] n : ℤ) : ℝ) / 2 := by
    intro i
    rw [Function.iterate_succ_apply']
    have haff : (T10Int (T10^[i] n : ℤ) : ℝ) * 2 =
        (decA10 (T10^[i] n : ℤ) : ℝ) * ((T10^[i] n : ℕ) : ℝ) + (decC10 (T10^[i] n : ℤ) : ℝ) := by
      exact_mod_cast decT10_aff (T10^[i] n : ℤ)
    rw [T10Int_natCast] at haff
    push_cast at haff; linarith
  have hsuf : ∀ i < j, |∏ k ∈ Finset.Ico (i + 1) j, ((decA10 (T10^[k] n : ℤ) : ℝ) / 2)| ≤
      Real.exp (-lam * ((j - 1 - i : ℕ) : ℝ)) := by
    intro i hij
    have hpe : |∏ k ∈ Finset.Ico (i + 1) j, ((decA10 (T10^[k] n : ℤ) : ℝ) / 2)| =
        Real.exp (decS10 n j - decS10 n (i + 1)) := by
      rw [Finset.abs_prod, decS10_eq_sum n j, decS10_eq_sum n (i + 1)]
      have hsub : (∑ k ∈ Finset.range j, Real.log (|(decA10 (T10Int^[k] (n : ℤ)) : ℝ)| / 2)) -
          (∑ k ∈ Finset.range (i + 1), Real.log (|(decA10 (T10Int^[k] (n : ℤ)) : ℝ)| / 2)) =
          ∑ k ∈ Finset.Ico (i + 1) j, Real.log (|(decA10 (T10^[k] n : ℤ) : ℝ)| / 2) := by
        have h := Finset.sum_range_add_sum_Ico
          (fun k => Real.log (|(decA10 (T10Int^[k] (n : ℤ)) : ℝ)| / 2)) (by omega : i + 1 ≤ j)
        have hcongr : ∑ k ∈ Finset.Ico (i + 1) j, Real.log (|(decA10 (T10Int^[k] (n : ℤ)) : ℝ)| / 2) =
            ∑ k ∈ Finset.Ico (i + 1) j, Real.log (|(decA10 (T10^[k] n : ℤ) : ℝ)| / 2) :=
          Finset.sum_congr rfl fun k _ => by rw [T10Int_iter_natCast]
        linarith
      rw [hsub, Real.exp_sum]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.exp_log (div_pos (abs_pos.mpr (by exact_mod_cast decA10_ne _)) (by norm_num))]
    rw [hpe]; apply Real.exp_le_exp.mpr
    have hU_le : decU10 lam n j ≤ decU10 lam n (i + 1) := by
      by_cases heq : i + 1 = j
      · rw [heq]
      · exact hjrec (i + 1) (by omega)
    unfold decU10 at hU_le
    have hcast : ((j - 1 - i : ℕ) : ℝ) = (j : ℝ) - ((i + 1 : ℕ) : ℝ) := by
      rw [show j - 1 - i = j - (i + 1) by omega, Nat.cast_sub (by omega : i + 1 ≤ j)]
    rw [hcast]; linarith
  have hbd := record_time_geometric_offset_bound (by norm_num : (0 : ℝ) < 2) zero_le_one hlam
    (fun i => (decA10 (T10^[i] n : ℤ) : ℝ)) (fun i => (decC10 (T10^[i] n : ℤ) : ℝ))
    (fun i => ((T10^[i] n : ℕ) : ℝ)) hstep_r
    (fun i => by unfold decC10; split_ifs <;> norm_num) j hsuf
  have hexp_eq : ∏ i ∈ Finset.range j, ((decA10 (T10^[i] n : ℤ) : ℝ) / 2) = Real.exp (decS10 n j) := by
    rw [decS10_eq_sum n j, Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [T10Int_iter_natCast]
    have ha_pos : (0 : ℝ) < (decA10 (T10^[i] n : ℤ) : ℝ) := by
      unfold decA10; split_ifs with h
      · norm_num
      · have hz : (0 : ℤ) < (T10^[i] n : ℤ) % 10 := by omega
        exact_mod_cast hz
    rw [abs_of_pos ha_pos, Real.exp_log (div_pos ha_pos (by norm_num))]
  simpa only [Function.iterate_zero_apply, hexp_eq] using hbd

private theorem dec_thm1a_inst {lam σ : ℝ} (hlam : 0 < lam) (hlam_lt : lam < Real.log 2)
    (hσ : 0 < σ)
    (hSpec : Real.exp ((27 / 250 : ℝ) * lam) * ((barrierRNum : ℝ) / (barrierRDen : ℝ)) ≤ (2 : ℝ) ^ (-σ)) :
    let H_lam : ℝ := ((1 : ℝ) / 2) / (1 - Real.exp (-lam))
    let U_z : ℤ → ℕ → ℝ := fun z j =>
      (∑ i ∈ Finset.range j, Real.log (|(decA10 (T10Int^[i] z) : ℝ)| / 2)) + lam * (j : ℝ)
    (∀ k : ℕ,
      (∀ m1 m2 : ℤ, m1 % ((10 * 2 ^ k : ℕ) : ℤ) = m2 % ((10 * 2 ^ k : ℕ) : ℤ) →
        ∀ i ≤ k, U_z m1 i = U_z m2 i) ∧
      ((1 : ℝ) / ((10 * 2 ^ k : ℕ) : ℝ)) * ∑ x : Fin (10 * 2 ^ k), Real.exp ((27 / 250 : ℝ) * U_z (x.val : ℤ) k) ≤
        ((10 ^ 11 : ℝ) / (10 ^ 9 : ℝ)) * (2 : ℝ) ^ (-σ * (k : ℝ))) ∧
    (∀ (X : ℕ), 1 ≤ X → ∀ (m : ℕ), 2 * H_lam + 2 ≤ (m : ℝ) →
      let E_X : ℕ := ⌊lam⁻¹ * Real.log (4 * (X : ℝ)) * Real.logb 2 (9 : ℝ)⌋₊
      (∀ n ∈ Finset.Ico X (2 * X), ∀ j : ℕ, (∀ i < j, decU10 lam n j ≤ decU10 lam n i) →
        T10^[j] n = m → (j : ℝ) ≤ lam⁻¹ * Real.log (4 * (X : ℝ) / (m : ℝ))) ∧
      (((@Finset.filter ℕ (fun n => ∃ j : ℕ, (∀ i < j, decU10 lam n j ≤ decU10 lam n i) ∧ T10^[j] n = m)
          (Classical.decPred _) (Finset.Ico X (2 * X))).card : ℕ) : ℝ) ≤
        12 * (8 * H_lam + 4) * ((E_X + 1 : ℕ) : ℝ) ^ 3 * (X : ℝ) / (m : ℝ)) := by
  intro H_lam U_z
  let P10 : Fin 3 → ℕ := ![3, 5, 7]
  let v10 : Fin 10 → ℝ := fun q =>
    (|(decA10 (q.val : ℤ) : ℝ)| / 2) ^ (27 / 250 : ℝ) *
      (barrierVec ⟨(T10 q.val) % 5, Nat.mod_lt _ (by decide)⟩ : ℝ)
  have ha10_supp : ∀ x : ℤ, ∃ e : Fin 3 → ℕ, (decA10 x).natAbs = ∏ s : Fin 3, (P10 s) ^ (e s) := fun x => by
    unfold decA10
    split_ifs with hev
    · exact ⟨![0, 0, 0], by decide⟩
    · have hm : x % 10 = 1 ∨ x % 10 = 3 ∨ x % 10 = 5 ∨ x % 10 = 7 ∨ x % 10 = 9 := by omega
      rcases hm with h | h | h | h | h <;> rw [h]
      · exact ⟨![0, 0, 0], by decide⟩
      · exact ⟨![1, 0, 0], by decide⟩
      · exact ⟨![0, 1, 0], by decide⟩
      · exact ⟨![0, 0, 1], by decide⟩
      · exact ⟨![2, 0, 0], by decide⟩
  obtain ⟨h1a_per, h1a_fib, _, _⟩ := thm1a_end_to_end_finite_scale_bound T10Int 2 10 (by decide) (by decide) (by decide)
    decA10 decC10 decA10_ne decA10_cop decA10_per decC10_per decT10_aff zero_le_one
    (fun x => by unfold decC10; split_ifs <;> norm_num)
    3 P10 (fun s => by fin_cases s <;> decide) 9 (by decide)
    (fun x => by unfold decA10; split_ifs <;> omega) ha10_supp
    hlam hlam_lt (by norm_num : (0 : ℝ) < 27 / 250) hσ
    (by unfold barrierRNum barrierRDen; norm_num) (by norm_num : (0 : ℝ) < 10 ^ 9)
    (by norm_num : (10 ^ 9 : ℝ) ≤ 10 ^ 11) v10 decimal_10_spectral_lift.1
    decimal_10_spectral_lift.2 hSpec
  refine ⟨h1a_per, fun X hX m hm => ?_⟩
  have habs_m : (|(m : ℤ)| : ℝ) = (m : ℝ) := by
    have : |(m : ℤ)| = (m : ℤ) := abs_of_nonneg (Int.natCast_nonneg _); exact_mod_cast this
  have hfib := h1a_fib X hX (m : ℤ) (by rwa [habs_m])
  refine ⟨fun n hnI j hjrec hjm => ?_, ?_⟩
  · have h1 := (hfib.1 (n : ℤ)
      (Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by exact_mod_cast (Finset.mem_Ico.mp hnI).1,
        by exact_mod_cast (Finset.mem_Ico.mp hnI).2⟩))
      j (fun i hi => by have h := hjrec i hi; rwa [decU10_eq_sum, decU10_eq_sum] at h)
      (by rw [T10Int_iter_natCast, hjm])).2
    rwa [habs_m] at h1
  · have hsub : (@Finset.filter ℕ (fun n => ∃ j : ℕ, (∀ i < j, decU10 lam n j ≤ decU10 lam n i) ∧ T10^[j] n = m)
          (Classical.decPred _) (Finset.Ico X (2 * X))).image (fun n : ℕ => (n : ℤ)) ⊆
        @Finset.filter ℤ (fun z => ∃ j : ℕ, (∀ i < j, U_z z j ≤ U_z z i) ∧ T10Int^[j] z = (m : ℤ))
          (Classical.decPred _) (Finset.Ico (X : ℤ) (2 * (X : ℤ)) ∪ Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))) := by
      intro z hz
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hz
      simp only [Finset.mem_filter, Finset.mem_Ico] at hn ⊢
      refine ⟨Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by exact_mod_cast hn.1.1, by exact_mod_cast hn.1.2⟩), ?_⟩
      obtain ⟨j, hjr, hjm⟩ := hn.2
      exact ⟨j, fun i hi => by have h := hjr i hi; rwa [decU10_eq_sum, decU10_eq_sum] at h,
        by rw [T10Int_iter_natCast, hjm]⟩
    have hcard : (@Finset.filter ℕ (fun n => ∃ j : ℕ, (∀ i < j, decU10 lam n j ≤ decU10 lam n i) ∧ T10^[j] n = m)
          (Classical.decPred _) (Finset.Ico X (2 * X))).card ≤ _ :=
      (Finset.card_image_of_injective _ Int.ofNat_injective) ▸ Finset.card_le_card hsub
    have h2 := hfib.2; rw [habs_m] at h2
    exact (Nat.cast_le.mpr hcard).trans h2

private theorem dec_geom_fluct {c0 C_A N : ℝ} {X s r_hi n : ℕ}
    (hc0_pos : 0 < c0) (hc0_lt1 : c0 < 1) (hCA : 0 < C_A) (hX_pos : (0 : ℝ) < (X : ℝ))
    (hN_eq : N = Real.log (X : ℝ)) (hN16 : 16 ≤ N) (hlogN_pos : 0 < Real.log N)
    (hnI : n ∈ Finset.Ico X (2 * X)) (hr_hi : r_hi ≤ s)
    (mSeq : ℕ → ℕ) (hm0 : mSeq 0 = n) (hm_pos : ∀ r ≤ s, 1 ≤ mSeq r)
    (hm_step : ∀ r < s, Real.log (mSeq (r + 1) : ℝ) ≤ (1 - c0) * Real.log (mSeq r : ℝ)) :
    ∑ r ∈ Finset.range r_hi, C_A * Real.sqrt ((Nat.log 2 (mSeq r) : ℝ) * Real.log N) ≤
      (C_A * (Real.sqrt (2 / Real.log 2) / (1 - Real.sqrt (1 - c0)))) * Real.sqrt (N * Real.log N) := by
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hN_pos : 0 < N := by linarith
  let Lseq : ℕ → ℝ := fun r => if r ≤ s then Real.log (mSeq r : ℝ) else 0
  have hL_nn : ∀ r : ℕ, 0 ≤ Lseq r := fun r => by
    dsimp only [Lseq]; split_ifs with h
    · exact Real.log_nonneg (by exact_mod_cast hm_pos r h)
    · exact le_rfl
  have hL_step : ∀ r < r_hi, Lseq (r + 1) ≤ (1 - c0) * Lseq r := fun r hr => by
    dsimp only [Lseq]; rw [if_pos (by omega), if_pos (by omega)]
    exact hm_step r (by omega)
  have hsum_L := decimal_polylog_window_and_prime_fiber_reduction.2.1 hc0_pos hc0_lt1 Lseq r_hi hL_nn hL_step
  have hL0 : Lseq 0 ≤ 2 * N := by
    dsimp only [Lseq]; rw [if_pos (Nat.zero_le s), hm0]
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hX_pos (by exact_mod_cast (Finset.mem_Ico.mp hnI).1)
    have h1 := Real.log_le_log hn_pos (by exact_mod_cast (Finset.mem_Ico.mp hnI).2.le : (n : ℝ) ≤ 2 * (X : ℝ))
    rw [Real.log_mul (by norm_num) hX_pos.ne', ← hN_eq] at h1
    linarith [Real.log_two_lt_d9]
  have hterm : ∀ r ∈ Finset.range r_hi,
      C_A * Real.sqrt ((Nat.log 2 (mSeq r) : ℝ) * Real.log N) ≤
        (C_A * Real.sqrt (Real.log N / Real.log 2)) * Real.sqrt (Lseq r) := fun r hr => by
    have hrm := Finset.mem_range.mp hr
    have hk_le : (Nat.log 2 (mSeq r) : ℝ) ≤ Lseq r / Real.log 2 := by
      dsimp only [Lseq]; rw [if_pos (by omega)]
      have hm1 := hm_pos r (by omega)
      have h2 := Real.log_le_log (by positivity)
        (by exact_mod_cast Nat.pow_log_le_self 2 (by omega) : (2 : ℝ) ^ (Nat.log 2 (mSeq r)) ≤ (mSeq r : ℝ))
      rw [Real.log_pow] at h2; rw [le_div_iff₀ hln2_pos]; linarith
    calc C_A * Real.sqrt ((Nat.log 2 (mSeq r) : ℝ) * Real.log N)
        ≤ C_A * Real.sqrt ((Real.log N / Real.log 2) * Lseq r) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by
            calc (Nat.log 2 (mSeq r) : ℝ) * Real.log N
                ≤ (Lseq r / Real.log 2) * Real.log N := mul_le_mul_of_nonneg_right hk_le hlogN_pos.le
              _ = (Real.log N / Real.log 2) * Lseq r := by ring)) hCA.le
      _ = (C_A * Real.sqrt (Real.log N / Real.log 2)) * Real.sqrt (Lseq r) := by
          rw [Real.sqrt_mul (by positivity), mul_assoc]
  have hden : 0 < 1 - Real.sqrt (1 - c0) := by
    have hsq : Real.sqrt (1 - c0) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    rw [Real.sqrt_one] at hsq; linarith
  have hsq : Real.sqrt (Real.log N / Real.log 2) * Real.sqrt (2 * N) =
      Real.sqrt (2 / Real.log 2) * Real.sqrt (N * Real.log N) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
  calc ∑ r ∈ Finset.range r_hi, C_A * Real.sqrt ((Nat.log 2 (mSeq r) : ℝ) * Real.log N)
      ≤ (C_A * Real.sqrt (Real.log N / Real.log 2)) * ∑ r ∈ Finset.range r_hi, Real.sqrt (Lseq r) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ (C_A * Real.sqrt (Real.log N / Real.log 2)) * (Real.sqrt (2 * N) / (1 - Real.sqrt (1 - c0))) :=
        mul_le_mul_of_nonneg_left
          (hsum_L.trans (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hL0) hden.le)) (by positivity)
    _ = C_A * (Real.sqrt (Real.log N / Real.log 2) * Real.sqrt (2 * N)) / (1 - Real.sqrt (1 - c0)) := by ring
    _ = C_A * (Real.sqrt (2 / Real.log 2) * Real.sqrt (N * Real.log N)) / (1 - Real.sqrt (1 - c0)) := by rw [hsq]
    _ = (C_A * (Real.sqrt (2 / Real.log 2) / (1 - Real.sqrt (1 - c0)))) * Real.sqrt (N * Real.log N) := by ring

private theorem thm1c_step_minimizer {lam C_A F M_thresh N : ℝ} {m : ℕ}
    (hlam : 0 < lam) (hCA : 0 < C_A) (ha_pos : 0 < -decMu - lam)
    (hF_ca : 64 * C_A ^ 2 * Real.log 2 / ((-decMu - lam) ^ 2) ≤ F)
    (hM16 : 16 ≤ M_thresh)
    (hMexp : Real.exp ((4 * Real.log 2 + 2 * (-decMu - lam)) / ((-decMu - lam) / (2 * Real.log 2))) ≤ M_thresh)
    (hMsq : (2 * (((1 : ℝ) / 2) / (1 - Real.exp (-lam))) + 2) ^ (2 : ℕ) ≤ M_thresh)
    (hN16 : 16 ≤ N) (hlogN1 : 1 ≤ Real.log N) (hmNF : N ^ F ≤ (m : ℝ)) (hmM : M_thresh ≤ (m : ℝ))
    (hdev : ∀ i ≤ Nat.log 2 m, |decS10 m i - decMu * (i : ℝ)| ≤ C_A * Real.sqrt ((Nat.log 2 m : ℝ) * Real.log N)) :
    let c0 : ℝ := (-decMu - lam) / (2 * Real.log 2)
    let ℓ : ℕ := Nat.log 2 m
    ∃ i_star : ℕ, 1 ≤ i_star ∧ i_star ≤ ℓ ∧
      (∀ i < i_star, decU10 lam m i_star < decU10 lam m i) ∧
      (∀ i ≤ ℓ, decU10 lam m i_star ≤ decU10 lam m i) ∧
      Real.log ((T10^[i_star] m : ℕ) : ℝ) ≤ (1 - c0) * Real.log (m : ℝ) := by
  intro c0 ℓ
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc0_pos : 0 < c0 := div_pos ha_pos (by positivity)
  have hmu_bd := decimal_stationary_rates_and_log_R_bounds.2.2.2.1
  rw [← decimal_mu_eq_log_ratio] at hmu_bd
  have hneg_mu_lt : -decMu < (1 / 10 : ℝ) := by unfold decMu; linarith
  have hc0_lt_half : c0 < 1 / 2 := by
    dsimp only [c0]; rw [div_lt_iff₀ (by positivity)]; linarith [Real.log_two_gt_d9]
  let H_lam : ℝ := ((1 : ℝ) / 2) / (1 - Real.exp (-lam))
  have hH_pos : 0 < H_lam := div_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hm_ge16 : (16 : ℝ) ≤ (m : ℝ) := le_trans hM16 hmM
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_nat16 : 16 ≤ m := by exact_mod_cast hm_ge16
  have hℓ_ge4 : 4 ≤ ℓ := Nat.le_log_of_pow_le (by decide) (by omega)
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (by omega : 0 < ℓ)
  have hℓ_gt_log : Real.log (m : ℝ) / Real.log 2 - 1 < (ℓ : ℝ) := by
    have hlt : m < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by decide) m
    have hlog := Real.log_lt_log hm_pos (by exact_mod_cast hlt : (m : ℝ) < (2 : ℝ) ^ (ℓ + 1))
    rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hln2_pos]; linarith
  have hlogm_ge_FlogN : F * Real.log N ≤ Real.log (m : ℝ) := by
    have h := Real.log_le_log (by positivity) hmNF
    rwa [Real.log_rpow (by linarith)] at h
  have hℓ_ge_F : (F / (2 * Real.log 2)) * Real.log N ≤ (ℓ : ℝ) := by
    have h1 : Real.log (m : ℝ) / Real.log 2 ≥ 2 := by
      rw [ge_iff_le, le_div_iff₀ hln2_pos]
      have : Real.log 16 ≤ Real.log (m : ℝ) := Real.log_le_log (by norm_num) hm_ge16
      have h16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    have h2 : (ℓ : ℝ) ≥ Real.log (m : ℝ) / (2 * Real.log 2) := by
      have : Real.log (m : ℝ) / (2 * Real.log 2) = (Real.log (m : ℝ) / Real.log 2) / 2 := by ring
      linarith
    have h3 : (F / (2 * Real.log 2)) * Real.log N = (F * Real.log N) / (2 * Real.log 2) := by ring
    rw [h3]
    exact (div_le_div_of_nonneg_right hlogm_ge_FlogN (by positivity)).trans h2
  have hfluct : C_A * Real.sqrt ((ℓ : ℝ) * Real.log N) ≤ ((-decMu - lam) / 4) * (ℓ : ℝ) := by
    have hsq : (C_A * Real.sqrt ((ℓ : ℝ) * Real.log N)) ^ 2 ≤ (((-decMu - lam) / 4) * (ℓ : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
      have hℓ_lo : 32 * C_A ^ 2 / ((-decMu - lam) ^ 2) * Real.log N ≤ (ℓ : ℝ) := by
        have h1 : 32 * C_A ^ 2 / ((-decMu - lam) ^ 2) ≤ F / (2 * Real.log 2) := by
          rw [le_div_iff₀ (by positivity)]
          have h2 := mul_le_mul_of_nonneg_right hF_ca (by positivity : 0 ≤ 2 * Real.log 2)
          have hl : 64 * C_A ^ 2 * Real.log 2 / (-decMu - lam) ^ 2 =
              32 * C_A ^ 2 / (-decMu - lam) ^ 2 * (2 * Real.log 2) := by ring
          linarith
        exact (mul_le_mul_of_nonneg_right h1 (by linarith)).trans hℓ_ge_F
      have hmul := mul_le_mul_of_nonneg_left hℓ_lo (by positivity : 0 ≤ ((-decMu - lam) / 4) ^ 2 * (ℓ : ℝ))
      have hl : ((-decMu - lam) / 4) ^ 2 * (ℓ : ℝ) * (32 * C_A ^ 2 / (-decMu - lam) ^ 2 * Real.log N) =
          2 * (C_A ^ 2 * ((ℓ : ℝ) * Real.log N)) := by
        have ha2 : (-decMu - lam) ^ 2 ≠ 0 := pow_ne_zero 2 ha_pos.ne'
        field_simp [ha2]; ring
      have hnn : 0 ≤ C_A ^ 2 * ((ℓ : ℝ) * Real.log N) := by positivity
      linarith
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
  have hUℓ_le : decU10 lam m ℓ ≤ -(3 / 4 : ℝ) * (-decMu - lam) * (ℓ : ℝ) := by
    have h1 := (abs_le.mp (hdev ℓ le_rfl)).2; unfold decU10; linarith
  classical
  obtain ⟨i_any, hi_any_mem, hi_any_min⟩ :=
    Finset.exists_min_image (Finset.range (ℓ + 1)) (decU10 lam m) ⟨0, Finset.mem_range.mpr (Nat.succ_pos ℓ)⟩
  let minVal : ℝ := decU10 lam m i_any
  let ArgMin : Finset ℕ := @Finset.filter ℕ (fun i => decU10 lam m i = minVal)
    (Classical.decPred _) (Finset.range (ℓ + 1))
  have hArg_ne : ArgMin.Nonempty := ⟨i_any, by simp only [ArgMin, Finset.mem_filter]; exact ⟨hi_any_mem, rfl⟩⟩
  let i_star : ℕ := ArgMin.min' hArg_ne
  have hi_star_m := ArgMin.min'_mem hArg_ne
  simp only [ArgMin, Finset.mem_filter, Finset.mem_range] at hi_star_m
  have hi_star_le : i_star ≤ ℓ := Nat.lt_succ_iff.mp hi_star_m.1
  have hi_star_val : decU10 lam m i_star = minVal := hi_star_m.2
  have hi_star_min : ∀ i ≤ ℓ, decU10 lam m i_star ≤ decU10 lam m i := fun i hi => by
    rw [hi_star_val]; exact hi_any_min i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hi_star_strict : ∀ i < i_star, decU10 lam m i_star < decU10 lam m i := fun i hi => by
    have hle := hi_star_min i (by omega)
    refine lt_of_le_of_ne hle fun heq => ?_
    have hmem : i ∈ ArgMin := by
      simp only [ArgMin, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, heq.symm.trans hi_star_val⟩
    have hge := Finset.min'_le ArgMin i hmem; omega
  have hi_star_ge1 : 1 ≤ i_star := by
    by_contra h0
    have hi0 : i_star = 0 := by omega
    have h0le := hi_star_min ℓ le_rfl; rw [hi0] at h0le
    have hU0 : decU10 lam m 0 = 0 := by simp [decU10, decS10, T10PrimeExp]
    rw [hU0] at h0le
    have : -(3 / 4 : ℝ) * (-decMu - lam) * (ℓ : ℝ) < 0 := by nlinarith only [ha_pos, hℓ_pos]
    linarith
  refine ⟨i_star, hi_star_ge1, hi_star_le, hi_star_strict, hi_star_min, ?_⟩
  have hoff := dec_rec_off_nat hlam m i_star (fun i hi => (hi_star_strict i hi).le)
  have hT_le : ((T10^[i_star] m : ℕ) : ℝ) ≤ (m : ℝ) * Real.exp (decS10 m i_star) + H_lam := by
    linarith [(abs_le.mp hoff).2]
  have hS_le_U : decS10 m i_star ≤ decU10 lam m i_star := by
    unfold decU10; linarith [mul_nonneg hlam.le (Nat.cast_nonneg i_star)]
  have hU_star_le : decU10 lam m i_star ≤ -(3 / 4 : ℝ) * (-decMu - lam) * (ℓ : ℝ) :=
    (hi_star_min ℓ le_rfl).trans hUℓ_le
  have hlogm_ge_exp : (4 * Real.log 2 + 2 * (-decMu - lam)) / c0 ≤ Real.log (m : ℝ) := by
    have h2 := Real.log_le_log (Real.exp_pos _) (hMexp.trans hmM)
    rwa [Real.log_exp] at h2
  have h34_bound : -(3 / 4 : ℝ) * (-decMu - lam) * (ℓ : ℝ) ≤ -c0 * Real.log (m : ℝ) - Real.log 2 := by
    have h1 : -(3 / 4 : ℝ) * (-decMu - lam) * (ℓ : ℝ) ≤
        -(3 / 4 : ℝ) * (-decMu - lam) * (Real.log (m : ℝ) / Real.log 2 - 1) := by
      nlinarith only [ha_pos, hℓ_gt_log]
    have h2 : -(3 / 4 : ℝ) * (-decMu - lam) * (Real.log (m : ℝ) / Real.log 2 - 1) =
        -(3 / 2 : ℝ) * c0 * Real.log (m : ℝ) + (3 / 4 : ℝ) * (-decMu - lam) := by
      dsimp only [c0]; field_simp [hln2_pos.ne']; ring
    have h3 : (1 / 2 : ℝ) * c0 * Real.log (m : ℝ) ≥ 2 * Real.log 2 + (-decMu - lam) := by
      have hmul := mul_le_mul_of_nonneg_left hlogm_ge_exp (by positivity : 0 ≤ (1 / 2 : ℝ) * c0)
      have hl : (1 / 2 : ℝ) * c0 * ((4 * Real.log 2 + 2 * (-decMu - lam)) / c0) =
          2 * Real.log 2 + (-decMu - lam) := by field_simp [hc0_pos.ne']; ring
      linarith
    linarith
  have hexp_half : Real.exp (decS10 m i_star) ≤ (1 / 2 : ℝ) * (m : ℝ) ^ (-c0) := by
    calc Real.exp (decS10 m i_star)
        ≤ Real.exp (-c0 * Real.log (m : ℝ) - Real.log 2) :=
          Real.exp_le_exp.mpr (hS_le_U.trans (hU_star_le.trans h34_bound))
      _ = Real.exp (-Real.log 2) * Real.exp (Real.log (m : ℝ) * (-c0)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ = (1 / 2 : ℝ) * (m : ℝ) ^ (-c0) := by
          rw [Real.exp_neg, Real.exp_log (by norm_num), one_div, ← Real.rpow_def_of_pos hm_pos]
  have hH_half : H_lam ≤ (1 / 2 : ℝ) * (m : ℝ) ^ (1 - c0) := by
    have hm_sqrt : (2 * H_lam + 2) ≤ (m : ℝ) ^ (1 / 2 : ℝ) := by
      have h2 := Real.rpow_le_rpow (by positivity) (hMsq.trans hmM) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
        show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one] at h2
    have hpow_ge : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (m : ℝ) ^ (1 - c0) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    linarith
  have hm_pow_eq : (m : ℝ) * (m : ℝ) ^ (-c0) = (m : ℝ) ^ (1 - c0) := by
    rw [show (m : ℝ) * (m : ℝ) ^ (-c0) = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ (-c0) by rw [Real.rpow_one],
      ← Real.rpow_add hm_pos, sub_eq_add_neg]
  have hT_pow : ((T10^[i_star] m : ℕ) : ℝ) ≤ (m : ℝ) ^ (1 - c0) := by
    have h1 : (m : ℝ) * Real.exp (decS10 m i_star) ≤ (1 / 2 : ℝ) * (m : ℝ) ^ (1 - c0) := by
      calc (m : ℝ) * Real.exp (decS10 m i_star)
          ≤ (m : ℝ) * ((1 / 2 : ℝ) * (m : ℝ) ^ (-c0)) := mul_le_mul_of_nonneg_left hexp_half hm_pos.le
        _ = (1 / 2 : ℝ) * ((m : ℝ) * (m : ℝ) ^ (-c0)) := by ring
        _ = (1 / 2 : ℝ) * (m : ℝ) ^ (1 - c0) := by rw [hm_pow_eq]
    linarith
  have hT_pos : (0 : ℝ) < ((T10^[i_star] m : ℕ) : ℝ) := by
    exact_mod_cast T10_iter_pos (by omega : 1 ≤ m) i_star
  have hlog := Real.log_le_log hT_pos hT_pow
  rwa [Real.log_rpow hm_pos] at hlog

private theorem thm1c_not_good_sub {lam σ B C_A F : ℝ} {X : ℕ}
    (hlam : 0 < lam) (hlam_lt_ln2 : lam < Real.log 2) (hσ : 0 < σ) (hB_gt1 : 1 < B)
    (hCA : 0 < C_A) (hBF : B ≤ F) (hF_ge2 : 2 ≤ F)
    (hSpec : Real.exp ((27 / 250 : ℝ) * lam) * ((barrierRNum : ℝ) / (barrierRDen : ℝ)) ≤ (2 : ℝ) ^ (-σ))
    (hX16 : 16 ≤ X)
    (hN16 : 16 ≤ Real.log (X : ℝ)) (hlogN1 : 1 ≤ Real.log (Real.log (X : ℝ)))
    (h2H_NB : 2 * (((1 : ℝ) / 2) / (1 - Real.exp (-lam))) + 4 ≤ (Real.log (X : ℝ)) ^ B)
    (hNB_NF : (Real.log (X : ℝ)) ^ B ≤ (Real.log (X : ℝ)) ^ F)
    (hNF_X : (Real.log (X : ℝ)) ^ F < (X : ℝ) / 2)
    (stepI : ℕ → ℕ)
    (hstepI : ∀ m : ℕ,
      let c0 := (-decMu - lam) / (2 * Real.log 2)
      ((Real.log (X : ℝ)) ^ F ≤ (m : ℝ) ∧ decGoodWin C_A (Real.log (X : ℝ)) m →
        1 ≤ stepI m ∧ stepI m ≤ Nat.log 2 m ∧
        (∀ i < stepI m, decU10 lam m (stepI m) < decU10 lam m i) ∧
        (∀ i ≤ Nat.log 2 m, decU10 lam m (stepI m) ≤ decU10 lam m i) ∧
        Real.log ((T10^[stepI m] m : ℕ) : ℝ) ≤ (1 - c0) * Real.log (m : ℝ)) ∧
      (¬ ((Real.log (X : ℝ)) ^ F ≤ (m : ℝ) ∧ decGoodWin C_A (Real.log (X : ℝ)) m) → stepI m = 0))
    (ha_pos : 0 < -decMu - lam) (hneg_mu_pos : 0 < -decMu) (hneg_mu_lt : -decMu < 1 / 10)
    (hc0_pos : 0 < (-decMu - lam) / (2 * Real.log 2))
    (hc0_lt1 : (-decMu - lam) / (2 * Real.log 2) < 1)
    {n s : ℕ} (hnI : n ∈ Finset.Ico X (2 * X))
    (recChain : ℕ → ℕ → ℕ × ℕ)
    (hchain_zero : ∀ m, recChain m 0 = (m, 0))
    (hchain_succ : ∀ m r, recChain m (r + 1) = (T10^[stepI (recChain m r).1] (recChain m r).1, (recChain m r).2 + stepI (recChain m r).1))
    (hchain_T : ∀ m r, (recChain m r).1 = T10^[(recChain m r).2] m)
    (hchain_rec : ∀ m r j, j < (recChain m r).2 → decU10 lam m (recChain m r).2 ≤ decU10 lam m j)
    (hs_prev : ∀ r < s, (Real.log (X : ℝ)) ^ F ≤ ((recChain n r).1 : ℝ) ∧ decGoodWin C_A (Real.log (X : ℝ)) (recChain n r).1)
    (hms_lt : ((recChain n s).1 : ℝ) < (Real.log (X : ℝ)) ^ F)
    (hno_exc2 : ∀ u : ℕ, (u : ℝ) ≤ lam⁻¹ * Real.log (4 * (Real.log (X : ℝ)) ^ F) →
      (∀ i < u, decU10 lam (recChain n s).1 u ≤ decU10 lam (recChain n s).1 i) →
      (Real.log (X : ℝ)) ^ B < ((T10^[u] (recChain n s).1 : ℕ) : ℝ) →
      ¬ decExcRec lam (Nat.log 2 (T10^[u] (recChain n s).1)) (T10^[u] (recChain n s).1 : ℤ)) :
    let N : ℝ := Real.log (X : ℝ)
    let y : ℝ := N ^ B
    let c0 : ℝ := (-decMu - lam) / (2 * Real.log 2)
    let C_sum : ℝ := C_A * (Real.sqrt (2 / Real.log 2) / (1 - Real.sqrt (1 - c0)))
    let C_tail : ℝ := lam⁻¹ * (F + 2) * (Real.log 9 + 2)
    let C_traj : ℝ := C_sum + C_tail + lam⁻¹ * (F + 4) + 4
    let C_clk : ℝ := (C_traj + B + Real.log 4 + 2) / (-decMu) + 1
    ∃ τ : ℕ,
      ((T10^[τ] n : ℕ) : ℝ) ≤ y ∧
      y / 4 ≤ ((T10^[τ] n : ℕ) : ℝ) ∧
      (∀ j < τ, y < ((T10^[j] n : ℕ) : ℝ)) ∧
      (∀ j ≤ τ, |Real.log ((T10^[j] n : ℕ) : ℝ) - (Real.log (n : ℝ) + decMu * (j : ℝ))| ≤
        C_traj * Real.sqrt (N * Real.log N)) ∧
      |(τ : ℝ) - (1 / (-decMu)) * Real.log (n : ℝ)| ≤ C_clk * Real.sqrt (N * Real.log N) := by
  intro N y c0 C_sum C_tail C_traj C_clk
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hN_pos : 0 < N := by linarith
  have hlogN_pos : 0 < Real.log N := by linarith
  have hB_pos : 0 < B := by linarith
  let H_lam : ℝ := ((1 : ℝ) / 2) / (1 - Real.exp (-lam))
  have hH_pos : 0 < H_lam := div_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hy_ge2H : 2 * H_lam + 2 ≤ y := by dsimp only [y, H_lam]; linarith
  have hy_ge4 : 4 ≤ y := by linarith
  have hy_pos : 0 < y := by linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt (N * Real.log N) := by
    rw [Real.le_sqrt zero_le_one (mul_nonneg hN_pos.le hlogN_pos.le)]
    nlinarith only [hN16, hlogN1]
  have hlogN_le_sqrt : Real.log N ≤ Real.sqrt (N * Real.log N) := by
    have hlog_le_N : Real.log N ≤ N := le_trans (Real.log_le_sub_one_of_pos hN_pos) (by linarith)
    rw [Real.le_sqrt hlogN_pos.le (mul_nonneg hN_pos.le hlogN_pos.le)]
    nlinarith only [hlogN_pos, hlog_le_N]
  have hCtail_pos : 0 < C_tail :=
    mul_pos (mul_pos (inv_pos.mpr hlam) (by linarith)) (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 9)])
  have h1a_fib := (dec_thm1a_inst hlam hlam_lt_ln2 hσ hSpec).2
  set ms : ℕ := (recChain n s).1
  set ts : ℕ := (recChain n s).2
  have hms_eq : ms = T10^[ts] n := hchain_T n s
  have hms1 : 1 ≤ ms := hms_eq ▸ T10_iter_pos (by have := (Finset.mem_Ico.mp hnI).1; omega) ts
  have hreach_y : ∃ u : ℕ, u ≤ ⌊lam⁻¹ * Real.log (4 * N ^ F)⌋₊ ∧ ((T10^[u] ms : ℕ) : ℝ) ≤ y := by
    have hstep_ms : ∀ u : ℕ, (∀ i < u, decU10 lam ms u ≤ decU10 lam ms i) → y < (|(T10Int^[u] (ms : ℤ))| : ℝ) →
        (u : ℝ) ≤ lam⁻¹ * Real.log (4 * N ^ F / (|(T10Int^[u] (ms : ℤ))| : ℝ)) ∧
        ∃ u' : ℕ, u < u' ∧ (∀ i < u', decU10 lam ms u' ≤ decU10 lam ms i) ∧
          (u' : ℝ) ≤ (u : ℝ) + Real.logb 2 (|(T10Int^[u] (ms : ℤ))| : ℝ) := by
      intro u hurec hmY
      rw [T10Int_iter_natCast] at hmY ⊢
      set m' : ℕ := T10^[u] ms
      have hm'1 : 1 ≤ m' := T10_iter_pos hms1 u
      have hm'_abs : (|(m' : ℤ)| : ℝ) = (m' : ℝ) := by
        have : |(m' : ℤ)| = (m' : ℤ) := abs_of_nonneg (Int.natCast_nonneg m'); exact_mod_cast this
      rw [hm'_abs] at hmY ⊢
      have hoff_u := dec_rec_off_nat hlam ms u hurec
      have hU0_u : decU10 lam ms u ≤ 0 := by
        by_cases hu0 : u = 0
        · subst hu0; simp [decU10, decS10, T10PrimeExp]
        · simpa [decU10, decS10, T10PrimeExp] using hurec 0 (by omega)
      have hS_u : Real.exp (decS10 ms u) ≤ Real.exp (-lam * (u : ℝ)) := by
        apply Real.exp_le_exp.mpr; unfold decU10 at hU0_u; linarith
      have hm'_le_exp : (m' : ℝ) ≤ 4 * N ^ F * Real.exp (-lam * (u : ℝ)) := by
        have h1 : (m' : ℝ) - H_lam ≤ (ms : ℝ) * Real.exp (decS10 ms u) := by linarith [(abs_le.mp hoff_u).2]
        have h2 : (ms : ℝ) * Real.exp (decS10 ms u) ≤ N ^ F * Real.exp (-lam * (u : ℝ)) :=
          mul_le_mul hms_lt.le hS_u (Real.exp_pos _).le (by positivity)
        linarith
      have hu_bd : (u : ℝ) ≤ lam⁻¹ * Real.log (4 * N ^ F / (m' : ℝ)) := by
        have hexp_le : Real.exp (lam * (u : ℝ)) ≤ 4 * N ^ F / (m' : ℝ) := by
          rw [le_div_iff₀ (by linarith)]
          have hmul := mul_le_mul_of_nonneg_right hm'_le_exp (Real.exp_pos (lam * (u : ℝ))).le
          rw [mul_assoc, ← Real.exp_add, show -lam * (u : ℝ) + lam * (u : ℝ) = 0 by ring,
            Real.exp_zero, mul_one] at hmul
          linarith
        have hlog := Real.log_le_log (Real.exp_pos _) hexp_le; rw [Real.log_exp] at hlog
        have := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hlam.le)
        rwa [← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul] at this
      have hu_le_max : (u : ℝ) ≤ lam⁻¹ * Real.log (4 * N ^ F) := by
        have hdiv : 4 * N ^ F / (m' : ℝ) ≤ 4 * N ^ F := div_le_self (by positivity) (by linarith)
        exact hu_bd.trans (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) hdiv) (inv_nonneg.mpr hlam.le))
      have hnot_exc : ¬ decExcRec lam (Nat.log 2 m') (m' : ℤ) := hno_exc2 u hu_le_max hurec hmY
      simp only [decExcRec, Int.toNat_natCast, not_forall, not_lt] at hnot_exc
      obtain ⟨i0, hi0_1, hi0_le, hi0_U⟩ := hnot_exc
      obtain ⟨i_st, hist_m, hist_min⟩ :=
        Finset.exists_min_image (Finset.Icc 1 (Nat.log 2 m')) (decU10 lam m')
          ⟨i0, Finset.mem_Icc.mpr ⟨hi0_1, hi0_le⟩⟩
      have hist1 : 1 ≤ i_st := (Finset.mem_Icc.mp hist_m).1
      have histk : i_st ≤ Nat.log 2 m' := (Finset.mem_Icc.mp hist_m).2
      have hUst_le0 : decU10 lam m' i_st ≤ 0 := (hist_min i0 (Finset.mem_Icc.mpr ⟨hi0_1, hi0_le⟩)).trans hi0_U
      refine ⟨hu_bd, u + i_st, by omega, ?_, ?_⟩
      · intro j hj
        rw [decU10_add lam ms u i_st]
        by_cases hju : j < u
        · linarith [hurec j hju]
        · have hjeq : j = u + (j - u) := by omega
          rw [hjeq, decU10_add lam ms u (j - u)]
          by_cases h0 : j - u = 0
          · have hU0 : decU10 lam m' 0 = 0 := by simp [decU10, decS10, T10PrimeExp]
            rw [h0, hU0]; linarith
          · linarith [hist_min (j - u) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)]
      · have hlog2_le : ((Nat.log 2 m' : ℕ) : ℝ) ≤ Real.logb 2 (m' : ℝ) := by
          have h1 : (2 : ℝ) ^ ((Nat.log 2 m' : ℕ) : ℝ) ≤ (m' : ℝ) := by
            rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h1
          rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
        push_cast
        exact add_le_add le_rfl ((Nat.cast_le.mpr histk).trans hlog2_le)
    obtain ⟨u, _, hu_le, hu_y⟩ := signed_shell_exceptional_count_and_record_stopping.2 2 (by decide)
      (by linarith [h2H_NB, hNB_NF] : (1 / 4 : ℝ) ≤ N ^ F) (by linarith : 1 ≤ y) hlam hlam_lt_ln2
      (fun u => T10Int^[u] (ms : ℤ)) (fun u => ∀ i < u, decU10 lam ms u ≤ decU10 lam ms i)
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) hstep_ms
    rw [T10Int_iter_natCast] at hu_y
    have habs : (|(T10^[u] ms : ℤ)| : ℝ) = ((T10^[u] ms : ℕ) : ℝ) := by
      have : |(T10^[u] ms : ℤ)| = (T10^[u] ms : ℤ) := abs_of_nonneg (Int.natCast_nonneg _); exact_mod_cast this
    exact ⟨u, hu_le, habs ▸ hu_y⟩
  obtain ⟨u_hit, hu_hit_le, hu_hit_y⟩ := hreach_y
  have hex_tau : ∃ j : ℕ, ((T10^[j] n : ℕ) : ℝ) ≤ y :=
    ⟨ts + u_hit, by rw [add_comm, Function.iterate_add_apply, ← hms_eq]; exact hu_hit_y⟩
  classical
  let τ : ℕ := Nat.find hex_tau
  have hτ_le_y : ((T10^[τ] n : ℕ) : ℝ) ≤ y := Nat.find_spec hex_tau
  have hτ_min : ∀ j < τ, y < ((T10^[j] n : ℕ) : ℝ) := fun j hj => by
    have := Nat.find_min hex_tau hj; linarith
  have hτ_le_tot : τ ≤ ts + u_hit := Nat.find_min' hex_tau (by
    rw [add_comm, Function.iterate_add_apply, ← hms_eq]; exact hu_hit_y)
  have hτ_ge1 : 1 ≤ τ := by
    by_contra h0; have hτ0 : τ = 0 := by omega
    rw [hτ0, Function.iterate_zero_apply] at hτ_le_y
    have hnX : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hnI).1
    linarith
  have hτ_ge_y4 : y / 4 ≤ ((T10^[τ] n : ℕ) : ℝ) := by
    have hprev_gt : y < ((T10^[τ - 1] n : ℕ) : ℝ) := hτ_min (τ - 1) (by omega)
    set x := T10^[τ - 1] n
    have hstep : T10 x = T10^[τ] n := by
      dsimp only [x]; rw [← Function.iterate_succ_apply' T10 (τ - 1) n, Nat.succ_eq_add_one, Nat.sub_add_cancel hτ_ge1]
    rw [← hstep]; unfold T10
    split_ifs with hev
    · have h1 : 2 * (x / 2) = x := by omega
      have h2 : (2 : ℝ) * ((x / 2 : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast h1
      linarith
    · have hx1 : 1 ≤ x := T10_iter_pos (by have := (Finset.mem_Ico.mp hnI).1; omega) (τ - 1)
      have hd1 : 1 ≤ x % 10 := by omega
      have h1 : x ≤ (x % 10) * x := Nat.le_mul_of_pos_left x hd1
      have hd_odd : (x % 10) % 2 = 1 := by omega
      have hp_odd : ((x % 10) * x) % 2 = 1 := by rw [Nat.mul_mod, hd_odd]; omega
      have h2 : 2 * (((x % 10) * x + 1) / 2) = (x % 10) * x + 1 := by omega
      have h3 : (x : ℝ) ≤ 2 * ((((x % 10) * x + 1) / 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : x ≤ 2 * (((x % 10) * x + 1) / 2))
      linarith
  have hgeom_fluct : ∀ r_hi ≤ s,
      ∑ r ∈ Finset.range r_hi, C_A * Real.sqrt ((Nat.log 2 (recChain n r).1 : ℝ) * Real.log N) ≤
        C_sum * Real.sqrt (N * Real.log N) := fun r_hi hr_hi =>
    dec_geom_fluct hc0_pos hc0_lt1 hCA hX_pos rfl hN16 hlogN_pos hnI hr_hi
      (fun r => (recChain n r).1) (by rw [hchain_zero])
      (fun r _ => hchain_T n r ▸ T10_iter_pos (by have := (Finset.mem_Ico.mp hnI).1; omega) _)
      (fun r hr => by
        rw [hchain_succ n r]
        exact ((hstepI (recChain n r).1).1 (hs_prev r hr)).2.2.2.2)
  have hS10_prefix : ∀ r ≤ s, |decS10 n (recChain n r).2 - decMu * ((recChain n r).2 : ℝ)| ≤
      ∑ q ∈ Finset.range r, C_A * Real.sqrt ((Nat.log 2 (recChain n q).1 : ℝ) * Real.log N) := by
    intro r
    induction r with
    | zero => intro _; rw [hchain_zero]; simp [decS10, T10PrimeExp]
    | succ r ih =>
      intro hrs
      rw [hchain_succ n r]
      set mr := (recChain n r).1; set tr := (recChain n r).2; set ir := stepI mr
      have hir := (hstepI mr).1 (hs_prev r (by omega))
      have hdev_r := ((hs_prev r (by omega)).2.2 ir hir.2.1).1
      dsimp only
      rw [decS10_add n tr ir, ← hchain_T n r, Nat.cast_add, Finset.sum_range_succ]
      have hsplit : decS10 n tr + decS10 mr ir - decMu * ((tr : ℝ) + (ir : ℝ)) =
          (decS10 n tr - decMu * (tr : ℝ)) + (decS10 mr ir - decMu * (ir : ℝ)) := by ring
      rw [hsplit]
      exact (abs_add_le _ _).trans (add_le_add (ih (by omega)) hdev_r)
  have hS10_dev_all : ∀ j ≤ ts + u_hit, |decS10 n j - decMu * (j : ℝ)| ≤
      (C_sum + C_tail) * Real.sqrt (N * Real.log N) := by
    intro j hj
    by_cases hjts : j < ts
    · have hex_r : ∃ r : ℕ, j < (recChain n (r + 1)).2 := ⟨s - 1, by
        have hs1 : 1 ≤ s := by
          by_contra h0; have hs0 : s = 0 := by omega
          have : ts = 0 := by dsimp only [ts]; rw [hs0, hchain_zero]
          omega
        rwa [Nat.sub_add_cancel hs1]⟩
      let r : ℕ := Nat.find hex_r
      have hr_lt_next : j < (recChain n (r + 1)).2 := Nat.find_spec hex_r
      have hr_le_j : (recChain n r).2 ≤ j := by
        by_cases hr0 : r = 0
        · rw [hr0, hchain_zero]; exact Nat.zero_le j
        · have hnot := Nat.find_min hex_r (show r - 1 < r by omega)
          rw [Nat.sub_add_cancel (by omega : 1 ≤ r)] at hnot; omega
      have hr_lt_s : r < s := by
        by_contra hge; push Not at hge
        have hmono : ∀ a b : ℕ, a ≤ b → (recChain n a).2 ≤ (recChain n b).2 := fun a b hab => by
          induction hab with
          | refl => exact le_rfl
          | step _ ih => rw [hchain_succ]; exact ih.trans (Nat.le_add_right _ _)
        have := hmono s r hge; omega
      set tr := (recChain n r).2; set mr := (recChain n r).1
      have hir := (hstepI mr).1 (hs_prev r hr_lt_s)
      have hdiff_le : j - tr ≤ Nat.log 2 mr := by
        have : (recChain n (r + 1)).2 = tr + stepI mr := by rw [hchain_succ]
        omega
      have hdev_r := ((hs_prev r hr_lt_s).2.2 (j - tr) hdiff_le).1
      have hjeq : j = tr + (j - tr) := by omega
      have hsplit : decS10 n j - decMu * (j : ℝ) =
          (decS10 n tr - decMu * (tr : ℝ)) + (decS10 mr (j - tr) - decMu * ((j - tr : ℕ) : ℝ)) := by
        conv_lhs => rw [hjeq, decS10_add n tr (j - tr), ← hchain_T n r, Nat.cast_add]
        ring
      have h1 := (abs_add_le _ _).trans (add_le_add (hS10_prefix r hr_lt_s.le) hdev_r)
      rw [← hsplit, ← Finset.sum_range_succ] at h1
      exact h1.trans ((hgeom_fluct (r + 1) (by omega)).trans
        (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)))
    · have hdiff_le : ((j - ts : ℕ) : ℝ) ≤ lam⁻¹ * Real.log (4 * N ^ F) := by
        have : j - ts ≤ u_hit := by omega
        exact (Nat.cast_le.mpr (this.trans hu_hit_le)).trans
          (Nat.floor_le (mul_nonneg (inv_nonneg.mpr hlam.le) (Real.log_nonneg (by linarith [h2H_NB, hNB_NF]))))
      have hstep_bd : ∀ k : ℕ, |decS10 ms k - decMu * (k : ℝ)| ≤ (Real.log 9 + 2) * (k : ℝ) := fun k => by
        have hmu_k : |decMu * (k : ℝ)| ≤ (k : ℝ) := by
          rw [abs_mul, abs_of_neg (by linarith : decMu < 0), abs_of_nonneg (Nat.cast_nonneg k)]
          nlinarith only [hneg_mu_lt, Nat.cast_nonneg (α := ℝ) k]
        linarith [abs_sub (decS10 ms k) (decMu * (k : ℝ)), decS10_abs_le ms k]
      have hlog4NF : Real.log (4 * N ^ F) ≤ (F + 2) * Real.log N := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hN_pos]
        have hln4 : Real.log 4 ≤ 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_two_lt_d9]
        nlinarith only [hln4, hlogN1]
      have htail_le : |decS10 ms (j - ts) - decMu * ((j - ts : ℕ) : ℝ)| ≤ C_tail * Real.sqrt (N * Real.log N) := by
        have h1 := (hstep_bd (j - ts)).trans (mul_le_mul_of_nonneg_left hdiff_le (by positivity))
        have h2 : (Real.log 9 + 2) * (lam⁻¹ * Real.log (4 * N ^ F)) ≤ C_tail * Real.log N := by
          have h := mul_le_mul_of_nonneg_left hlog4NF (by positivity : 0 ≤ (Real.log 9 + 2) * lam⁻¹)
          dsimp only [C_tail]; linarith
        exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left hlogN_le_sqrt hCtail_pos.le))
      have hjeq : j = ts + (j - ts) := by omega
      have hsplit : decS10 n j - decMu * (j : ℝ) =
          (decS10 n ts - decMu * (ts : ℝ)) + (decS10 ms (j - ts) - decMu * ((j - ts : ℕ) : ℝ)) := by
        conv_lhs => rw [hjeq, decS10_add n ts (j - ts), ← hms_eq, Nat.cast_add]
        ring
      rw [hsplit]
      have h1 := (abs_add_le _ _).trans (add_le_add ((hS10_prefix s le_rfl).trans (hgeom_fluct s le_rfl)) htail_le)
      linarith
  have hts_bd : (ts : ℝ) ≤ lam⁻¹ * Real.log (4 * (X : ℝ)) := by
    by_cases hms_small : (ms : ℝ) < 2 * H_lam + 2
    · by_cases hs0 : s = 0
      · have : ts = 0 := by dsimp only [ts]; rw [hs0, hchain_zero]
        rw [this, Nat.cast_zero]; exact mul_nonneg (inv_nonneg.mpr hlam.le) (Real.log_nonneg (by linarith))
      · have hm_prev : 2 * H_lam + 2 ≤ ((recChain n (s - 1)).1 : ℝ) :=
          le_trans hy_ge2H (le_trans hNB_NF (hs_prev (s - 1) (by omega)).1)
        have ht_prev_bd : ((recChain n (s - 1)).2 : ℝ) ≤
            lam⁻¹ * Real.log (4 * (X : ℝ) / ((recChain n (s - 1)).1 : ℝ)) :=
          (h1a_fib X (by omega) (recChain n (s - 1)).1 hm_prev).1 n hnI
            (recChain n (s - 1)).2 (hchain_rec n (s - 1)) (hchain_T n (s - 1)).symm
        have hi_last_le : (stepI (recChain n (s - 1)).1 : ℝ) ≤
            Real.logb 2 ((recChain n (s - 1)).1 : ℝ) := by
          have h1 := ((hstepI (recChain n (s - 1)).1).1 (hs_prev (s - 1) (by omega))).2.1
          have hm1' : 1 ≤ (recChain n (s - 1)).1 := hchain_T n (s - 1) ▸ T10_iter_pos (by have := (Finset.mem_Ico.mp hnI).1; omega) _
          have h2 : (2 : ℝ) ^ ((Nat.log 2 (recChain n (s - 1)).1 : ℕ) : ℝ) ≤ ((recChain n (s - 1)).1 : ℝ) := by
            rw [Real.rpow_natCast]; exact_mod_cast Nat.pow_log_le_self 2 (by omega)
          have h3 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) h2
          rw [Real.logb_rpow (by norm_num) (by norm_num)] at h3
          exact (by exact_mod_cast h1 : (stepI (recChain n (s - 1)).1 : ℝ) ≤ (Nat.log 2 (recChain n (s - 1)).1 : ℝ)).trans h3
        have hts_eq : ts = (recChain n (s - 1)).2 + stepI (recChain n (s - 1)).1 := by
          dsimp only [ts]; conv_lhs => rw [show s = (s - 1) + 1 by omega, hchain_succ]
        rw [hts_eq, Nat.cast_add]
        have hinv_le : (Real.log 2)⁻¹ ≤ lam⁻¹ := (inv_le_inv₀ hln2_pos hlam).mpr hlam_lt_ln2.le
        have hlog_div : Real.log (4 * (X : ℝ) / ((recChain n (s - 1)).1 : ℝ)) =
            Real.log (4 * (X : ℝ)) - Real.log ((recChain n (s - 1)).1 : ℝ) :=
          Real.log_div (by positivity) (by linarith)
        rw [hlog_div] at ht_prev_bd
        unfold Real.logb at hi_last_le
        have hlogm_nn : 0 ≤ Real.log ((recChain n (s - 1)).1 : ℝ) := Real.log_nonneg (by linarith)
        have hdiff := mul_le_mul_of_nonneg_right hinv_le hlogm_nn
        have : Real.log ((recChain n (s - 1)).1 : ℝ) / Real.log 2 =
            (Real.log 2)⁻¹ * Real.log ((recChain n (s - 1)).1 : ℝ) := by ring
        linarith
    · push Not at hms_small
      have h1 := (h1a_fib X (by omega) ms hms_small).1 n hnI ts (hchain_rec n s) hms_eq.symm
      exact h1.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by positivity) (div_le_self (by positivity) (by linarith))) (inv_nonneg.mpr hlam.le))
  have hτ_bd : (τ : ℝ) ≤ lam⁻¹ * (F + 4) * N := by
    have hu_r : (u_hit : ℝ) ≤ lam⁻¹ * Real.log (4 * N ^ F) :=
      (Nat.cast_le.mpr hu_hit_le).trans (Nat.floor_le (mul_nonneg (inv_nonneg.mpr hlam.le)
        (Real.log_nonneg (by linarith [h2H_NB, hNB_NF]))))
    have hlog4X : Real.log (4 * (X : ℝ)) ≤ 2 * N := by
      rw [Real.log_mul (by norm_num) hX_pos.ne']
      have hln4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_two_lt_d9]
      dsimp only [N]; linarith
    have hlog4NF : Real.log (4 * N ^ F) ≤ (F + 2) * N := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hN_pos]
      have hln4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_two_lt_d9]
      have hlogN_le_N : Real.log N ≤ N := le_trans (Real.log_le_sub_one_of_pos hN_pos) (by linarith)
      nlinarith only [hln4, hlogN_le_N, hF_ge2, hN16]
    have hτ_r : (τ : ℝ) ≤ (ts : ℝ) + (u_hit : ℝ) := by exact_mod_cast hτ_le_tot
    have h1 := mul_le_mul_of_nonneg_left hlog4X (inv_nonneg.mpr hlam.le)
    have h2 := mul_le_mul_of_nonneg_left hlog4NF (inv_nonneg.mpr hlam.le)
    linarith
  have htraj : ∀ j ≤ τ, |Real.log ((T10^[j] n : ℕ) : ℝ) - (Real.log (n : ℝ) + decMu * (j : ℝ))| ≤
      C_traj * Real.sqrt (N * Real.log N) := by
    intro j hj
    have hlog_S_diff : 0 ≤ Real.log ((T10^[j] n : ℕ) : ℝ) - Real.log (n : ℝ) - decS10 n j ∧
        Real.log ((T10^[j] n : ℕ) : ℝ) - Real.log (n : ℝ) - decS10 n j ≤ (j : ℝ) / y := by
      induction j with
      | zero => simp [decS10, T10PrimeExp]
      | succ j ih =>
        have hih := ih (by omega)
        have hstep := T10_log_step_bound hy_pos (hτ_min j (by omega))
        have hS_succ : decS10 n (j + 1) - decS10 n j = Real.log (|(decA10 (T10^[j] n : ℤ) : ℝ)| / 2) := by
          rw [decS10_eq_sum n (j + 1), decS10_eq_sum n j, Finset.sum_range_succ, T10Int_iter_natCast]; ring
        rw [Function.iterate_succ_apply', Nat.cast_add, Nat.cast_one, add_div]
        have hstep1 : 0 ≤ Real.log ((T10 (T10^[j] n) : ℕ) : ℝ) - Real.log ((T10^[j] n : ℕ) : ℝ) -
            Real.log (|(decA10 (T10^[j] n : ℤ) : ℝ)| / 2) := hstep.1
        have hstep2 : Real.log ((T10 (T10^[j] n) : ℕ) : ℝ) - Real.log ((T10^[j] n : ℕ) : ℝ) -
            Real.log (|(decA10 (T10^[j] n : ℤ) : ℝ)| / 2) ≤ 1 / y := hstep.2
        constructor <;> linarith
    have hj_div_y : (j : ℝ) / y ≤ lam⁻¹ * (F + 4) := by
      have hN_le_y : N ≤ y := by
        dsimp only [y]
        calc N = N ^ (1 : ℝ) := (Real.rpow_one N).symm
          _ ≤ N ^ B := Real.rpow_le_rpow_of_exponent_le (by linarith) hB_gt1.le
      have hj_le : (j : ℝ) ≤ lam⁻¹ * (F + 4) * y := by
        have hjτ : (j : ℝ) ≤ (τ : ℝ) := by exact_mod_cast hj
        have hcoef : 0 ≤ lam⁻¹ * (F + 4) := mul_nonneg (inv_nonneg.mpr hlam.le) (by linarith)
        exact hjτ.trans (hτ_bd.trans (mul_le_mul_of_nonneg_left hN_le_y hcoef))
      exact (div_le_iff₀ hy_pos).mpr hj_le
    have hS_dev := hS10_dev_all j (le_trans hj hτ_le_tot)
    have hsplit : Real.log ((T10^[j] n : ℕ) : ℝ) - (Real.log (n : ℝ) + decMu * (j : ℝ)) =
        (Real.log ((T10^[j] n : ℕ) : ℝ) - Real.log (n : ℝ) - decS10 n j) + (decS10 n j - decMu * (j : ℝ)) := by ring
    rw [hsplit]
    have h1 : |Real.log ((T10^[j] n : ℕ) : ℝ) - Real.log (n : ℝ) - decS10 n j| ≤ lam⁻¹ * (F + 4) := by
      rw [abs_of_nonneg hlog_S_diff.1]; exact hlog_S_diff.2.trans hj_div_y
    have h2 := (abs_add_le _ _).trans (add_le_add h1 hS_dev)
    have h3 : lam⁻¹ * (F + 4) ≤ (lam⁻¹ * (F + 4) + 4) * Real.sqrt (N * Real.log N) := by
      have hcoef : 0 ≤ lam⁻¹ * (F + 4) := mul_nonneg (inv_nonneg.mpr hlam.le) (by linarith)
      nlinarith only [hcoef, hsqrt_ge1]
    dsimp only [C_traj]; linarith
  have hclk : |(τ : ℝ) - (1 / (-decMu)) * Real.log (n : ℝ)| ≤ C_clk * Real.sqrt (N * Real.log N) := by
    have htr := htraj τ le_rfl
    have hlogT_abs : |Real.log ((T10^[τ] n : ℕ) : ℝ)| ≤ B * Real.log N + Real.log 4 := by
      have hlog_hi : Real.log ((T10^[τ] n : ℕ) : ℝ) ≤ B * Real.log N := by
        have h := Real.log_le_log (by linarith) hτ_le_y
        rwa [Real.log_rpow hN_pos] at h
      have hlog_lo : -(Real.log 4) ≤ Real.log ((T10^[τ] n : ℕ) : ℝ) := by
        have h2 : 0 ≤ Real.log ((T10^[τ] n : ℕ) : ℝ) := Real.log_nonneg (by linarith)
        have h3 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        linarith
      rw [abs_le]; constructor <;> linarith [mul_nonneg hB_pos.le hlogN_pos.le, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
    have hdiff_eq : (-decMu) * (τ : ℝ) - Real.log (n : ℝ) =
        (Real.log ((T10^[τ] n : ℕ) : ℝ) - (Real.log (n : ℝ) + decMu * (τ : ℝ))) +
        (-Real.log ((T10^[τ] n : ℕ) : ℝ)) := by ring
    have hmul_bd : |(-decMu) * (τ : ℝ) - Real.log (n : ℝ)| ≤
        (C_traj + B + Real.log 4 + 2) * Real.sqrt (N * Real.log N) := by
      rw [hdiff_eq]
      have hlog_neg : |-Real.log ((T10^[τ] n : ℕ) : ℝ)| ≤ B * Real.log N + Real.log 4 := by
        rw [abs_neg]; exact hlogT_abs
      have h1 := (abs_add_le _ _).trans (add_le_add htr hlog_neg)
      have h2 : B * Real.log N + Real.log 4 ≤ (B + Real.log 4 + 2) * Real.sqrt (N * Real.log N) := by
        have hln4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        nlinarith only [hB_gt1, hlogN_le_sqrt, hln4_nn, hsqrt_ge1]
      linarith
    have hdiv_eq : (τ : ℝ) - (1 / (-decMu)) * Real.log (n : ℝ) =
        ((-decMu) * (τ : ℝ) - Real.log (n : ℝ)) / (-decMu) := by
      rw [sub_div, mul_div_cancel_left₀ _ hneg_mu_pos.ne', one_div, div_eq_inv_mul]
    rw [hdiv_eq, abs_div, abs_of_pos hneg_mu_pos]
    calc |(-decMu) * (τ : ℝ) - Real.log (n : ℝ)| / (-decMu)
        ≤ ((C_traj + B + Real.log 4 + 2) * Real.sqrt (N * Real.log N)) / (-decMu) :=
          div_le_div_of_nonneg_right hmul_bd hneg_mu_pos.le
      _ = ((C_traj + B + Real.log 4 + 2) / (-decMu)) * Real.sqrt (N * Real.log N) := by ring
      _ ≤ C_clk * Real.sqrt (N * Real.log N) :=
          mul_le_mul_of_nonneg_right (by dsimp only [C_clk]; linarith) (Real.sqrt_nonneg _)
  exact ⟨τ, hτ_le_y, hτ_ge_y4, hτ_min, htraj, hclk⟩

private theorem thm1c_exc1_card {lam σ B K C_A F : ℝ} {X : ℕ}
    (hlam : 0 < lam) (hlam_lt_ln2 : lam < Real.log 2) (hσ : 0 < σ)
    (hSpec : Real.exp ((27 / 250 : ℝ) * lam) * ((barrierRNum : ℝ) / (barrierRDen : ℝ)) ≤ (2 : ℝ) ^ (-σ))
    (hAzuma : ∀ (N_real : ℝ) (k : ℕ), 2 ≤ N_real → 1 ≤ k →
      let Bad : Fin (5 * 2 ^ k) → Prop := fun r =>
        ∃ i ≤ k,
          C_A * Real.sqrt ((k : ℝ) * Real.log N_real) < |decS10 r.val i - decMu * (i : ℝ)| ∨
          C_A * Real.sqrt ((k : ℝ) * Real.log N_real) < |(T10PrimeExp 3 i r.val : ℝ) - (4 / 15 : ℝ) * (i : ℝ)| ∨
          C_A * Real.sqrt ((k : ℝ) * Real.log N_real) < |(T10PrimeExp 5 i r.val : ℝ) - (1 / 6 : ℝ) * (i : ℝ)| ∨
          C_A * Real.sqrt ((k : ℝ) * Real.log N_real) < |(T10PrimeExp 7 i r.val : ℝ) - (1 / 30 : ℝ) * (i : ℝ)|
      (((@Finset.filter (Fin (5 * 2 ^ k)) Bad (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) /
        ((5 * 2 ^ k : ℕ) : ℝ) ≤ N_real ^ (-K))
    (hX16 : 16 ≤ X) (hN16 : 16 ≤ Real.log (X : ℝ))
    (h2H_NB : 2 * (((1 : ℝ) / 2) / (1 - Real.exp (-lam))) + 4 ≤ (Real.log (X : ℝ)) ^ B)
    (hNB_NF : (Real.log (X : ℝ)) ^ B ≤ (Real.log (X : ℝ)) ^ F)
    (Exc1 : Finset ℕ)
    (hExc1_mem : ∀ n ∈ Exc1, n ∈ Finset.Ico X (2 * X) ∧
      ∃ (m t : ℕ), (Real.log (X : ℝ)) ^ F ≤ (m : ℝ) ∧ ¬ decGoodWin C_A (Real.log (X : ℝ)) m ∧
        T10^[t] n = m ∧ (∀ i < t, decU10 lam n t ≤ decU10 lam n i)) :
    let N : ℝ := Real.log (X : ℝ)
    let H_lam : ℝ := ((1 : ℝ) / 2) / (1 - Real.exp (-lam))
    let C_E10 : ℝ := 1 + lam⁻¹ * Real.logb 2 9 * (1 + Real.log 4)
    let C_exc1 : ℝ := 120 * (8 * H_lam + 4) * (2 * C_E10) ^ 3 * (2 / Real.log 2 + 1) + 1
    (Exc1.card : ℝ) ≤ C_exc1 * N ^ (4 - K) * (X : ℝ) := by
  intro N H_lam C_E10 C_exc1
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hN_pos : 0 < N := by linarith
  have hH_pos : 0 < H_lam := div_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hCE10_pos : 0 < C_E10 := by
    have h1 : 0 ≤ Real.logb 2 9 := Real.logb_nonneg (by norm_num) (by norm_num)
    have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ lam⁻¹ * Real.logb 2 9 * (1 + Real.log 4) :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hlam.le) h1) (by linarith)
    dsimp only [C_E10]; linarith
  have h1a_fib := (dec_thm1a_inst hlam hlam_lt_ln2 hσ hSpec).2
  let kmax : ℕ := Nat.log 2 (4 * X) + 1
  let BadShell1 : ℕ → Finset ℕ := fun k =>
    @Finset.filter ℕ (fun m => 2 * H_lam + 2 ≤ (m : ℝ) ∧ ¬ decGoodWin C_A N m)
      (Classical.decPred _) (Finset.Ico (2 ^ k) (2 * 2 ^ k))
  let Fib1 : ℕ → Finset ℕ := fun m =>
    @Finset.filter ℕ (fun n => ∃ j : ℕ, (∀ i < j, decU10 lam n j ≤ decU10 lam n i) ∧ T10^[j] n = m)
      (Classical.decPred _) (Finset.Ico X (2 * X))
  have hcov1 : Exc1 ⊆ (Finset.Icc 1 kmax).biUnion fun k => (BadShell1 k).biUnion Fib1 := by
    intro n hn
    obtain ⟨hnI, m, t, hm_ge, hm_notG, hmt, htrec⟩ := hExc1_mem n hn
    have hm_ge2H : 2 * H_lam + 2 ≤ (m : ℝ) := by dsimp only [H_lam] at *; linarith
    have hm_le_4X : m ≤ 4 * X := by
      have h1 := (h1a_fib X (by omega) m hm_ge2H).1 n hnI t htrec hmt
      have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ) / (m : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h1 hlam.le
        rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this
        have ht0 : 0 ≤ lam * (t : ℝ) := mul_nonneg hlam.le (Nat.cast_nonneg t)
        linarith
      have hdiv1 : 1 ≤ 4 * (X : ℝ) / (m : ℝ) := by
        by_contra hlt; push Not at hlt
        linarith [Real.log_neg (div_pos (by positivity) (by linarith : (0 : ℝ) < (m : ℝ))) hlt]
      exact_mod_cast ((one_le_div (by linarith)).mp hdiv1)
    let k := Nat.log 2 m
    have hk1 : 1 ≤ k := Nat.le_log_of_pow_le (by decide) (by exact_mod_cast (by linarith : (2 : ℝ) ≤ (m : ℝ)))
    have hkle : k ≤ kmax := le_trans (Nat.log_mono_right hm_le_4X) (Nat.le_succ _)
    refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkle⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨m, ?_, ?_⟩
    · simp only [BadShell1, Finset.mem_filter, Finset.mem_Ico]
      have h1 := Nat.pow_log_le_self 2 (Nat.ne_of_gt (by exact_mod_cast (by linarith : (0 : ℝ) < (m : ℝ)) : 0 < m))
      have h2 : m < 2 * 2 ^ k := by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) m
      exact ⟨⟨h1, h2⟩, hm_ge2H, hm_notG⟩
    · simp only [Fib1, Finset.mem_filter]; exact ⟨hnI, t, htrec, hmt⟩
  have hBad_card : ∀ k ∈ Finset.Icc 1 kmax, ((BadShell1 k).card : ℝ) ≤ 5 * (2 : ℝ) ^ k * N ^ (-K) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    let modF : ℕ → Fin (5 * 2 ^ k) := fun m => ⟨m % (5 * 2 ^ k), Nat.mod_lt _ (by positivity)⟩
    let BadF : Finset (Fin (5 * 2 ^ k)) := @Finset.filter (Fin (5 * 2 ^ k))
      (fun r => ∃ i ≤ k,
        C_A * Real.sqrt ((k : ℝ) * Real.log N) < |decS10 r.val i - decMu * (i : ℝ)| ∨
        C_A * Real.sqrt ((k : ℝ) * Real.log N) < |(T10PrimeExp 3 i r.val : ℝ) - (4 / 15 : ℝ) * (i : ℝ)| ∨
        C_A * Real.sqrt ((k : ℝ) * Real.log N) < |(T10PrimeExp 5 i r.val : ℝ) - (1 / 6 : ℝ) * (i : ℝ)| ∨
        C_A * Real.sqrt ((k : ℝ) * Real.log N) < |(T10PrimeExp 7 i r.val : ℝ) - (1 / 30 : ℝ) * (i : ℝ)|)
      (Classical.decPred _) Finset.univ
    have hinj : Set.InjOn modF (BadShell1 k : Set ℕ) := by
      intro x hx y hy heq
      have hxF := Finset.mem_coe.mp hx; have hyF := Finset.mem_coe.mp hy
      simp only [BadShell1, Finset.mem_filter, Finset.mem_Ico] at hxF hyF
      have hxI := hxF.1; have hyI := hyF.1
      have hxm : x % (5 * 2 ^ k) = x := Nat.mod_eq_of_lt (by omega)
      have hym : y % (5 * 2 ^ k) = y := Nat.mod_eq_of_lt (by omega)
      have hval := congrArg Fin.val heq; dsimp only [modF] at hval; omega
    have hsub : (BadShell1 k).image modF ⊆ BadF := by
      intro r hr
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
      simp only [BadShell1, Finset.mem_filter, Finset.mem_Ico] at hm
      have hkm : Nat.log 2 m = k := by
        apply le_antisymm
        · have : m < 2 ^ (k + 1) := by rw [pow_succ']; exact hm.1.2
          exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) this)
        · exact Nat.le_log_of_pow_le (by decide) hm.1.1
      have hper_T10 : ∀ j < k, T10^[j] (m % (5 * 2 ^ k)) % 10 = T10^[j] m % 10 := fun j hj => by
        have hmod_j : ((m % (5 * 2 ^ k) : ℕ) : ℤ) % ((10 * 2 ^ j : ℕ) : ℤ) =
            (m : ℤ) % ((10 * 2 ^ j : ℕ) : ℤ) := by
          have hdvd : 10 * 2 ^ j ∣ 5 * 2 ^ k := by
            have h1 : 10 * 2 ^ j = 5 * 2 ^ (j + 1) := by rw [pow_succ']; ring
            rw [h1]; exact Nat.mul_dvd_mul_left 5 (Nat.pow_dvd_pow 2 (by omega))
          exact_mod_cast Nat.mod_mod_of_dvd m hdvd
        have hperj := (affine_iter_periodicity (by decide : 2 ≤ 2) (by decide : 1 ≤ 10)
          decA10_per decC10_per decT10_aff j ((m % (5 * 2 ^ k) : ℕ) : ℤ) (m : ℤ) hmod_j).1
        rw [T10Int_iter_natCast, T10Int_iter_natCast] at hperj; exact_mod_cast hperj
      have hpe_eq : ∀ p i, i ≤ k → T10PrimeExp p i (m % (5 * 2 ^ k)) = T10PrimeExp p i m := fun p i hi => by
        unfold T10PrimeExp
        refine Finset.sum_congr rfl fun j hj => ?_
        have h10 := hper_T10 j (lt_of_lt_of_le (Finset.mem_range.mp hj) hi)
        have h2 : T10^[j] (m % (5 * 2 ^ k)) % 2 = T10^[j] m % 2 := by omega
        dsimp only; rw [h2, h10]
      have hS_eq : ∀ i ≤ k, decS10 (m % (5 * 2 ^ k)) i = decS10 m i := fun i hi => by
        unfold decS10; rw [hpe_eq 3 i hi, hpe_eq 5 i hi, hpe_eq 7 i hi]
      have hnotG := hm.2.2
      simp only [decGoodWin, hkm, hk1, true_and, not_forall] at hnotG
      obtain ⟨i, hi_le, hfail⟩ := hnotG
      simp only [BadF, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨i, hi_le, ?_⟩
      dsimp only [modF]
      rw [hS_eq i hi_le, hpe_eq 3 i hi_le, hpe_eq 5 i hi_le, hpe_eq 7 i hi_le]
      by_contra hall; push Not at hall
      exact hfail ⟨hall.1, hall.2.1, hall.2.2.1, hall.2.2.2⟩
    have haz := hAzuma N k (by linarith) hk1
    have hden_pos : (0 : ℝ) < ((5 * 2 ^ k : ℕ) : ℝ) := by positivity
    have hBadF_le : (BadF.card : ℝ) ≤ 5 * (2 : ℝ) ^ k * N ^ (-K) := by
      have h1 := (div_le_iff₀ hden_pos).mp haz
      push_cast at h1
      calc (BadF.card : ℝ) ≤ N ^ (-K) * (5 * (2 : ℝ) ^ k) := h1
        _ = 5 * (2 : ℝ) ^ k * N ^ (-K) := by ring
    calc ((BadShell1 k).card : ℝ) = (((BadShell1 k).image modF).card : ℝ) := by
          rw [Finset.card_image_of_injOn hinj]
      _ ≤ (BadF.card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
      _ ≤ 5 * (2 : ℝ) ^ k * N ^ (-K) := hBadF_le
  let E_X : ℕ := ⌊lam⁻¹ * Real.log (4 * (X : ℝ)) * Real.logb 2 (9 : ℝ)⌋₊
  have hEX_le : ((E_X + 1 : ℕ) : ℝ) ≤ 2 * C_E10 * N := by
    have hlog4X : Real.log (4 * (X : ℝ)) ≤ (1 + Real.log 4) * (1 + N) := by
      rw [Real.log_mul (by norm_num) hX_pos.ne']
      have hln4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      have hN_eq : Real.log (X : ℝ) = N := rfl
      rw [hN_eq]
      nlinarith only [hln4_nn, hN_pos]
    have hmul := mul_le_mul_of_nonneg_left hlog4X
      (mul_nonneg (inv_nonneg.mpr hlam.le) (Real.logb_nonneg (b := 2) (by norm_num) (by norm_num : (1 : ℝ) ≤ 9)))
    have h1pN : 1 + N ≤ 2 * N := by linarith
    push_cast; dsimp only [C_E10]
    have hstep1 : lam⁻¹ * Real.log (4 * (X : ℝ)) * Real.logb 2 9 ≤
        (lam⁻¹ * Real.logb 2 9 * (1 + Real.log 4)) * (1 + N) := by
      linarith [hmul, show lam⁻¹ * Real.logb 2 9 * Real.log (4 * (X : ℝ)) =
        lam⁻¹ * Real.log (4 * (X : ℝ)) * Real.logb 2 9 by ring,
        show lam⁻¹ * Real.logb 2 9 * ((1 + Real.log 4) * (1 + N)) =
        (lam⁻¹ * Real.logb 2 9 * (1 + Real.log 4)) * (1 + N) by ring]
    have hstep2 : (1 + lam⁻¹ * Real.logb 2 9 * (1 + Real.log 4)) * (1 + N) ≤
        (1 + lam⁻¹ * Real.logb 2 9 * (1 + Real.log 4)) * (2 * N) :=
      mul_le_mul_of_nonneg_left h1pN hCE10_pos.le
    have hEfl : (E_X : ℝ) ≤ lam⁻¹ * Real.log (4 * (X : ℝ)) * Real.logb 2 9 := by
      have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (by omega : 1 ≤ X)
      exact Nat.floor_le (mul_nonneg (mul_nonneg (inv_nonneg.mpr hlam.le) (Real.log_nonneg (by linarith)))
        (Real.logb_nonneg (b := 2) (by norm_num) (by norm_num : (1 : ℝ) ≤ 9)))
    linarith [hEfl, hstep1, hstep2, hN_pos]
  have hFib1_bd : ∀ k ∈ Finset.Icc 1 kmax, ∀ m ∈ BadShell1 k,
      ((Fib1 m).card : ℝ) ≤ 12 * (8 * H_lam + 4) * (2 * C_E10) ^ 3 * N ^ 3 * (X : ℝ) / (2 : ℝ) ^ k := by
    intro k _ m hm
    simp only [BadShell1, Finset.mem_filter, Finset.mem_Ico] at hm
    have hcard_le := (h1a_fib X (by omega) m hm.2.1).2
    have hpow3 : ((E_X + 1 : ℕ) : ℝ) ^ 3 ≤ (2 * C_E10) ^ 3 * N ^ 3 := by
      calc ((E_X + 1 : ℕ) : ℝ) ^ 3 ≤ (2 * C_E10 * N) ^ 3 := pow_le_pow_left₀ (by positivity) hEX_le 3
        _ = (2 * C_E10) ^ 3 * N ^ 3 := mul_pow _ _ _
    have hdiv : (X : ℝ) / (m : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_left hX_pos.le (by positivity) (by exact_mod_cast hm.1.1)
    calc ((Fib1 m).card : ℝ)
        ≤ (12 * (8 * H_lam + 4) * ((E_X + 1 : ℕ) : ℝ) ^ 3) * ((X : ℝ) / (m : ℝ)) := by
          linarith [hcard_le, show 12 * (8 * H_lam + 4) * ((E_X + 1 : ℕ) : ℝ) ^ 3 * (X : ℝ) / (m : ℝ) =
            (12 * (8 * H_lam + 4) * ((E_X + 1 : ℕ) : ℝ) ^ 3) * ((X : ℝ) / (m : ℝ)) by ring]
      _ ≤ (12 * (8 * H_lam + 4) * ((2 * C_E10) ^ 3 * N ^ 3)) * ((X : ℝ) / (2 : ℝ) ^ k) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow3 (by positivity)) hdiv (by positivity) (by positivity)
      _ = 12 * (8 * H_lam + 4) * (2 * C_E10) ^ 3 * N ^ 3 * (X : ℝ) / (2 : ℝ) ^ k := by ring
  have hkmax_le : (kmax : ℝ) ≤ (2 / Real.log 2 + 1) * N := by
    have h1 : (2 : ℝ) ^ (Nat.log 2 (4 * X)) ≤ 4 * (X : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : 4 * X ≠ 0)
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_mul (by norm_num) hX_pos.ne'] at h2
    have hln4 : Real.log 4 ≤ N := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_two_lt_d9]
    have h3 : (Nat.log 2 (4 * X) : ℝ) ≤ (2 / Real.log 2) * N := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hln2_pos]; dsimp only [N] at hln4 ⊢; linarith
    dsimp only [kmax]; push_cast; linarith
  have hpow_4K : N ^ (3 : ℕ) * N * N ^ (-K) = N ^ (4 - K) := by
    calc N ^ (3 : ℕ) * N * N ^ (-K)
        = N ^ ((3 : ℕ) : ℝ) * N ^ (1 : ℝ) * N ^ (-K) := by rw [Real.rpow_natCast, Real.rpow_one]
      _ = N ^ (((3 : ℕ) : ℝ) + 1 + (-K)) := by rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]
      _ = N ^ (4 - K) := by congr 1; push_cast; ring
  calc (Exc1.card : ℝ)
      ≤ ∑ k ∈ Finset.Icc 1 kmax, (((BadShell1 k).biUnion Fib1).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov1).trans Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.Icc 1 kmax, ∑ m ∈ BadShell1 k, ((Fib1 m).card : ℝ) :=
        Finset.sum_le_sum fun k _ => by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.Icc 1 kmax, ((BadShell1 k).card : ℝ) *
          (12 * (8 * H_lam + 4) * (2 * C_E10) ^ 3 * N ^ 3 * (X : ℝ) / (2 : ℝ) ^ k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact (Finset.sum_le_sum fun m hm => hFib1_bd k hk m hm).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ ∑ k ∈ Finset.Icc 1 kmax, (5 * (2 : ℝ) ^ k * N ^ (-K)) *
          (12 * (8 * H_lam + 4) * (2 * C_E10) ^ 3 * N ^ 3 * (X : ℝ) / (2 : ℝ) ^ k) :=
        Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (hBad_card k hk) (by positivity)
    _ = ((Finset.Icc 1 kmax).card : ℝ) *
          (60 * (8 * H_lam + 4) * (2 * C_E10) ^ 3 * N ^ 3 * N ^ (-K) * (X : ℝ)) := by
        have hcongr : ∀ k ∈ Finset.Icc 1 kmax,
            (5 * (2 : ℝ) ^ k * N ^ (-K)) * (12 * (8 * H_lam + 4) * (2 * C_E10) ^ 3 * N ^ 3 * (X : ℝ) / (2 : ℝ) ^ k) =
            60 * (8 * H_lam + 4) * (2 * C_E10) ^ 3 * N ^ 3 * N ^ (-K) * (X : ℝ) := fun k _ => by
          have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
          field_simp [h2k]; ring
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 / Real.log 2 + 1) * N) *
          (60 * (8 * H_lam + 4) * (2 * C_E10) ^ 3 * N ^ 3 * N ^ (-K) * (X : ℝ)) := by
        have hcard_eq : ((Finset.Icc 1 kmax).card : ℝ) = (kmax : ℝ) := by rw [Nat.card_Icc]; simp
        rw [hcard_eq]; exact mul_le_mul_of_nonneg_right hkmax_le (by positivity)
    _ = (60 * (8 * H_lam + 4) * (2 * C_E10) ^ 3 * (2 / Real.log 2 + 1)) * (N ^ (3 : ℕ) * N * N ^ (-K)) * (X : ℝ) := by ring
    _ = (60 * (8 * H_lam + 4) * (2 * C_E10) ^ 3 * (2 / Real.log 2 + 1)) * N ^ (4 - K) * (X : ℝ) := by rw [hpow_4K]
    _ ≤ C_exc1 * N ^ (4 - K) * (X : ℝ) := by
        have hnn : (0 : ℝ) ≤ (8 * H_lam + 4) * (2 * C_E10) ^ 3 * (2 / Real.log 2 + 1) :=
          mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) 3))
            (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hln2_pos])
        have : 60 * (8 * H_lam + 4) * (2 * C_E10) ^ 3 * (2 / Real.log 2 + 1) ≤ C_exc1 := by
          dsimp only [C_exc1]; linarith
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) hX_pos.le

private theorem thm1c_exc2_narrow_fib {lam σ : ℝ} {X m' : ℕ}
    (hlam : 0 < lam) (hlam_lt_ln2 : lam < Real.log 2) (hσ : 0 < σ)
    (hSpec : Real.exp ((27 / 250 : ℝ) * lam) * ((barrierRNum : ℝ) / (barrierRDen : ℝ)) ≤ (2 : ℝ) ^ (-σ))
    (hX1 : 1 ≤ X)
    (hm'_ge2H : 2 * (((1 : ℝ) / 2) / (1 - Real.exp (-lam))) + 2 ≤ (m' : ℝ))
    (A : ℕ) :
    let H_lam : ℝ := ((1 : ℝ) / 2) / (1 - Real.exp (-lam))
    let Jmax : ℕ := ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊
    let FibA : Finset ℕ := @Finset.filter ℕ
      (fun n => ∃ j ≤ Jmax, (∀ i < j, decU10 lam n j ≤ decU10 lam n i) ∧ T10^[j] n = m' ∧
        3 ^ T10PrimeExp 3 j n * 5 ^ T10PrimeExp 5 j n * 7 ^ T10PrimeExp 7 j n = A)
      (Classical.decPred _) (Finset.Ico X (2 * X))
    (FibA.card : ℝ) ≤ 3 * (8 * H_lam + 4) * (X : ℝ) / (m' : ℝ) := by
  intro H_lam Jmax FibA
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hH_pos : 0 < H_lam := div_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := by linarith
  have hm'_abs : |(m' : ℝ)| = (m' : ℝ) := abs_of_pos hm'_pos
  by_cases hAne : FibA.Nonempty
  · obtain ⟨n0, hn0⟩ := hAne
    simp only [FibA, Finset.mem_filter] at hn0
    obtain ⟨hn0I, j0, hj0J, hj0r, hj0m, hj0A⟩ := hn0
    have hA_pos : (0 : ℝ) < (A : ℝ) := by rw [← hj0A]; positivity
    have hA_abs : |(A : ℝ)| = (A : ℝ) := abs_of_pos hA_pos
    let Jset : Finset ℕ := @Finset.filter ℕ (fun j => ∃ n ∈ Finset.Ico X (2 * X),
      (∀ i < j, decU10 lam n j ≤ decU10 lam n i) ∧ T10^[j] n = m' ∧
      3 ^ T10PrimeExp 3 j n * 5 ^ T10PrimeExp 5 j n * 7 ^ T10PrimeExp 7 j n = A)
      (Classical.decPred _) (Finset.range (Jmax + 1))
    have hJne : Jset.Nonempty := ⟨j0, by simp only [Jset, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, n0, hn0I, hj0r, hj0m, hj0A⟩⟩
    have hoff_A : ∀ (n j : ℕ), (∀ i < j, decU10 lam n j ≤ decU10 lam n i) → T10^[j] n = m' →
        3 ^ T10PrimeExp 3 j n * 5 ^ T10PrimeExp 5 j n * 7 ^ T10PrimeExp 7 j n = A →
        |(m' : ℝ) - (n : ℝ) * ((A : ℝ) / (2 : ℝ) ^ j)| ≤ H_lam := fun n j hjr hjm hjA => by
      have h1 := dec_rec_off_nat hlam n j hjr; rw [hjm] at h1
      have hexp : Real.exp (decS10 n j) = (A : ℝ) / (2 : ℝ) ^ j := by
        rw [← hjA]; unfold decS10
        rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
          Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num),
          Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
        push_cast; ring
      rwa [hexp] at h1
    have hJcard : Jset.card ≤ 3 := by
      let jmin := Jset.min' hJne; let jmax := Jset.max' hJne
      have h1m := Jset.min'_mem hJne; have h2m := Jset.max'_mem hJne
      have hj_le : jmin ≤ jmax := Finset.min'_le Jset jmax h2m
      simp only [Jset, Finset.mem_filter] at h1m h2m
      obtain ⟨n1, hn1I, h1r, h1m', h1A⟩ := h1m.2
      obtain ⟨n2, hn2I, h2r, h2m', h2A⟩ := h2m.2
      have hbr1 := record_fiber_power_bracket (b := 2) (by norm_num) hH_pos.le hX_pos
        (hA_abs.symm ▸ hA_pos) (by exact_mod_cast (Finset.mem_Ico.mp hn1I).1)
        (by exact_mod_cast (Finset.mem_Ico.mp hn1I).2.le) (hm'_abs.symm ▸ hm'_ge2H)
        (hoff_A n1 jmin h1r h1m' h1A)
      have hbr2 := record_fiber_power_bracket (b := 2) (by norm_num) hH_pos.le hX_pos
        (hA_abs.symm ▸ hA_pos) (by exact_mod_cast (Finset.mem_Ico.mp hn2I).1)
        (by exact_mod_cast (Finset.mem_Ico.mp hn2I).2.le) (hm'_abs.symm ▸ hm'_ge2H)
        (hoff_A n2 jmax h2r h2m' h2A)
      have hgap := record_fiber_exponent_gap_le_two (b := 2) (by norm_num)
        (div_pos (mul_pos hX_pos (hA_abs.symm ▸ hA_pos)) (by linarith [hm'_abs]))
        hj_le hbr1.1 hbr2.2.1 hbr1.2.2
      have hsub : Jset ⊆ Finset.Icc jmin (jmin + 2) := fun j hj =>
        Finset.mem_Icc.mpr ⟨Finset.min'_le Jset j hj, by have := Finset.le_max' Jset j hj; omega⟩
      calc Jset.card ≤ (Finset.Icc jmin (jmin + 2)).card := Finset.card_le_card hsub
        _ = 3 := by rw [Nat.card_Icc]; omega
    let slJ : ℕ → Finset ℕ := fun j =>
      @Finset.filter ℕ (fun n => (∀ i < j, decU10 lam n j ≤ decU10 lam n i) ∧ T10^[j] n = m' ∧
        3 ^ T10PrimeExp 3 j n * 5 ^ T10PrimeExp 5 j n * 7 ^ T10PrimeExp 7 j n = A)
        (Classical.decPred _) (Finset.Ico X (2 * X))
    have hsub_sl : FibA ⊆ Jset.biUnion slJ := by
      intro n hn; simp only [FibA, Finset.mem_filter] at hn
      obtain ⟨hnI, j, hjJ, hjr, hjm, hjA⟩ := hn
      refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
      · simp only [Jset, Finset.mem_filter, Finset.mem_range]; exact ⟨by omega, n, hnI, hjr, hjm, hjA⟩
      · simp only [slJ, Finset.mem_filter]; exact ⟨hnI, hjr, hjm, hjA⟩
    have hsl_bd : ∀ j ∈ Jset, ((slJ j).card : ℝ) ≤ (8 * H_lam + 4) * (X : ℝ) / (m' : ℝ) := by
      intro j _
      by_cases hsne : (slJ j).Nonempty
      · let nlo := (slJ j).min' hsne; let nhi := (slJ j).max' hsne
        have hlo_m := (slJ j).min'_mem hsne; have hhi_m := (slJ j).max'_mem hsne
        have hlo_le : nlo ≤ nhi := Finset.min'_le _ nhi hhi_m
        simp only [slJ, Finset.mem_filter] at hlo_m hhi_m
        obtain ⟨hnloI, hlor, hlom, hloA⟩ := hlo_m
        obtain ⟨hnhiI, hhir, hhim, hhiA⟩ := hhi_m
        have hoff1 := hoff_A nlo j hlor hlom hloA
        have hoff2 := hoff_A nhi j hhir hhim hhiA
        have hbr := record_fiber_power_bracket (b := 2) (by norm_num) hH_pos.le hX_pos
          (hA_abs.symm ▸ hA_pos) (by exact_mod_cast (Finset.mem_Ico.mp hnloI).1)
          (by exact_mod_cast (Finset.mem_Ico.mp hnloI).2.le) (hm'_abs.symm ▸ hm'_ge2H) hoff1
        have hwid := record_fiber_start_interval_width (b := 2) (by norm_num) hH_pos.le
          (hA_abs.symm ▸ hA_pos) (hm'_abs.symm ▸ hm'_ge2H) hbr.2.1 hoff1 hoff2
        have hdiff : ((nhi - nlo : ℕ) : ℝ) ≤ 8 * H_lam * (X : ℝ) / (m' : ℝ) := by
          have h1 := hwid.1.trans hwid.2
          have habs : |(nlo : ℝ) - (nhi : ℝ)| = ((nhi - nlo : ℕ) : ℝ) := by
            rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hlo_le)), Nat.cast_sub hlo_le]
          rwa [habs, hm'_abs] at h1
        have hsub : slJ j ⊆ Finset.Icc nlo nhi := fun n hn =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le _ n hn, Finset.le_max' _ n hn⟩
        have hcard_le : ((slJ j).card : ℝ) ≤ ((nhi - nlo : ℕ) : ℝ) + 1 := by
          have h1 : (slJ j).card ≤ (nhi - nlo) + 1 := by
            have h2 := Finset.card_le_card hsub; rw [Nat.card_Icc] at h2; omega
          exact_mod_cast h1
        have hm'_le_4X' : (m' : ℝ) ≤ 4 * (X : ℝ) := by
          have hU0 : decU10 lam nlo j ≤ 0 := by
            by_cases h0 : j = 0
            · subst h0; simp [decU10, decS10, T10PrimeExp]
            · have h0eq : decU10 lam nlo 0 = 0 := by simp [decU10, decS10, T10PrimeExp]
              linarith [hlor 0 (by omega)]
          have hS_le1 : Real.exp (decS10 nlo j) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by unfold decU10 at hU0; linarith [mul_nonneg hlam.le (Nat.cast_nonneg j)])
          have hA_le1 : (A : ℝ) / (2 : ℝ) ^ j ≤ 1 := by
            have hexp : Real.exp (decS10 nlo j) = (A : ℝ) / (2 : ℝ) ^ j := by
              rw [← hloA]; unfold decS10
              rw [Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
                Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num), Real.exp_log (by norm_num),
                Real.exp_log (by norm_num), Real.exp_log (by norm_num)]
              push_cast; ring
            linarith
          have hnlo_hi : (nlo : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hnloI).2.le
          have hmul_le : (nlo : ℝ) * ((A : ℝ) / (2 : ℝ) ^ j) ≤ 2 * (X : ℝ) :=
            (mul_le_mul_of_nonneg_left hA_le1 (by positivity)).trans (by linarith)
          linarith [(abs_le.mp hoff1).2]
        have hone : 1 ≤ 4 * (X : ℝ) / (m' : ℝ) := (one_le_div hm'_pos).mpr hm'_le_4X'
        have halg : 8 * H_lam * (X : ℝ) / (m' : ℝ) + 4 * (X : ℝ) / (m' : ℝ) =
            (8 * H_lam + 4) * (X : ℝ) / (m' : ℝ) := by ring
        linarith
      · change ((slJ j).card : ℝ) ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp hsne, Finset.card_empty, Nat.cast_zero]; positivity
    calc (FibA.card : ℝ) ≤ ∑ j ∈ Jset, ((slJ j).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_sl).trans Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Jset, ((8 * H_lam + 4) * (X : ℝ) / (m' : ℝ)) := Finset.sum_le_sum hsl_bd
      _ = (Jset.card : ℝ) * ((8 * H_lam + 4) * (X : ℝ) / (m' : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * ((8 * H_lam + 4) * (X : ℝ) / (m' : ℝ)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hJcard) (by positivity)
      _ = 3 * (8 * H_lam + 4) * (X : ℝ) / (m' : ℝ) := by ring
  · change (FibA.card : ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hAne, Finset.card_empty, Nat.cast_zero]; positivity

set_option maxHeartbeats 600000 in
private theorem thm1c_exc2_card {lam σ B C_A F : ℝ} {X : ℕ}
    (hlam : 0 < lam) (hlam_lt_ln2 : lam < Real.log 2) (hσ : 0 < σ) (hB_gt1 : 1 < B)
    (hCA : 0 < C_A) (hBF : B ≤ F) (hF_ge2 : 2 ≤ F)
    (hSpec : Real.exp ((27 / 250 : ℝ) * lam) * ((barrierRNum : ℝ) / (barrierRDen : ℝ)) ≤ (2 : ℝ) ^ (-σ))
    (hX16 : 16 ≤ X) (hN16 : 16 ≤ Real.log (X : ℝ)) (hlogN1 : 1 ≤ Real.log (Real.log (X : ℝ)))
    (h2H_NB : 2 * (((1 : ℝ) / 2) / (1 - Real.exp (-lam))) + 4 ≤ (Real.log (X : ℝ)) ^ B)
    (hNB_NF : (Real.log (X : ℝ)) ^ B ≤ (Real.log (X : ℝ)) ^ F)
    (hNF_X : (Real.log (X : ℝ)) ^ F < (X : ℝ) / 2)
    (stepI : ℕ → ℕ)
    (hstepI : ∀ m : ℕ,
      let c0 := (-decMu - lam) / (2 * Real.log 2)
      ((Real.log (X : ℝ)) ^ F ≤ (m : ℝ) ∧ decGoodWin C_A (Real.log (X : ℝ)) m →
        1 ≤ stepI m ∧ stepI m ≤ Nat.log 2 m ∧
        (∀ i < stepI m, decU10 lam m (stepI m) < decU10 lam m i) ∧
        (∀ i ≤ Nat.log 2 m, decU10 lam m (stepI m) ≤ decU10 lam m i) ∧
        Real.log ((T10^[stepI m] m : ℕ) : ℝ) ≤ (1 - c0) * Real.log (m : ℝ)) ∧
      (¬ ((Real.log (X : ℝ)) ^ F ≤ (m : ℝ) ∧ decGoodWin C_A (Real.log (X : ℝ)) m) → stepI m = 0))
    (hneg_mu_pos : 0 < -decMu) (hneg_mu_lt : -decMu < 1 / 10)
    (hc0_pos : 0 < (-decMu - lam) / (2 * Real.log 2))
    (hc0_lt1 : (-decMu - lam) / (2 * Real.log 2) < 1)
    (recChain : ℕ → ℕ → ℕ × ℕ)
    (hchain_zero : ∀ m, recChain m 0 = (m, 0))
    (hchain_succ : ∀ m r, recChain m (r + 1) = (T10^[stepI (recChain m r).1] (recChain m r).1, (recChain m r).2 + stepI (recChain m r).1))
    (hchain_T : ∀ m r, (recChain m r).1 = T10^[(recChain m r).2] m)
    (hchain_rec : ∀ m r j, j < (recChain m r).2 → decU10 lam m (recChain m r).2 ≤ decU10 lam m j)
    (Exc2 : Finset ℕ)
    (hExc2_mem : ∀ n ∈ Exc2, n ∈ Finset.Ico X (2 * X) ∧
      ∃ (s u : ℕ),
        (∀ r < s, (Real.log (X : ℝ)) ^ F ≤ ((recChain n r).1 : ℝ) ∧ decGoodWin C_A (Real.log (X : ℝ)) (recChain n r).1) ∧
        ((recChain n s).1 : ℝ) < (Real.log (X : ℝ)) ^ F ∧
        (u : ℝ) ≤ lam⁻¹ * Real.log (4 * (Real.log (X : ℝ)) ^ F) ∧
        (∀ i < u, decU10 lam (recChain n s).1 u ≤ decU10 lam (recChain n s).1 i) ∧
        (Real.log (X : ℝ)) ^ B < ((T10^[u] (recChain n s).1 : ℕ) : ℝ) ∧
        decExcRec lam (Nat.log 2 (T10^[u] (recChain n s).1)) (T10^[u] (recChain n s).1 : ℤ)) :
    let N : ℝ := Real.log (X : ℝ)
    let H_lam : ℝ := ((1 : ℝ) / 2) / (1 - Real.exp (-lam))
    let c0 : ℝ := (-decMu - lam) / (2 * Real.log 2)
    let C_sum : ℝ := C_A * (Real.sqrt (2 / Real.log 2) / (1 - Real.sqrt (1 - c0)))
    let C_tail : ℝ := lam⁻¹ * (F + 2) * (Real.log 9 + 2)
    let C_W : ℝ := (C_sum + C_tail + Real.log 4 + 2) * (1 + 1 / (-decMu)) + 2
    let C_box : ℝ := (2 * C_W + 3) ^ 3
    let C_exc2 : ℝ := 60 * 100 * (8 * H_lam + 4) * C_box * ((2 : ℝ) ^ σ / (1 - (2 : ℝ) ^ (-σ))) + 1
    (Exc2.card : ℝ) ≤ C_exc2 * N ^ ((3 / 2 : ℝ) - B * σ) * (Real.log N) ^ ((3 / 2 : ℝ)) * (X : ℝ) := by
  intro N H_lam c0 C_sum C_tail C_W C_box C_exc2
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hN_pos : 0 < N := by linarith
  have hlogN_pos : 0 < Real.log N := by linarith
  have hH_pos : 0 < H_lam := div_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  let y : ℝ := N ^ B
  have hy_ge2H : 2 * H_lam + 2 ≤ y := by dsimp only [y, H_lam]; linarith
  have hy_pos : 0 < y := by linarith
  have hsqrt_ge1 : 1 ≤ Real.sqrt (N * Real.log N) := by
    rw [Real.le_sqrt zero_le_one (mul_nonneg hN_pos.le hlogN_pos.le)]
    nlinarith only [hN16, hlogN1]
  have hlogN_le_sqrt : Real.log N ≤ Real.sqrt (N * Real.log N) := by
    have hlog_le_N : Real.log N ≤ N := le_trans (Real.log_le_sub_one_of_pos hN_pos) (by linarith)
    rw [Real.le_sqrt hlogN_pos.le (mul_nonneg hN_pos.le hlogN_pos.le)]
    nlinarith only [hlogN_pos, hlog_le_N]
  have hCsum_pos : 0 < C_sum := by
    have hsq : Real.sqrt (1 - c0) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by linarith) (by linarith)
    rw [Real.sqrt_one] at hsq
    exact mul_pos hCA (div_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) hln2_pos)) (by linarith))
  have hCtail_pos : 0 < C_tail :=
    mul_pos (mul_pos (inv_pos.mpr hlam) (by linarith)) (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 9)])
  have hCW_pos : 0 < C_W := by
    have h1 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have h2 : 0 < 1 + 1 / (-decMu) := by linarith [div_pos zero_lt_one hneg_mu_pos]
    have h3 : 0 < (C_sum + C_tail + Real.log 4 + 2) * (1 + 1 / (-decMu)) := mul_pos (by linarith) h2
    dsimp only [C_W]; linarith
  obtain ⟨h1a_per, h1a_fib⟩ := dec_thm1a_inst hlam hlam_lt_ln2 hσ hSpec
  let ℓy : ℕ := Nat.log 2 ⌊y⌋₊
  let ℓF : ℕ := Nat.log 2 (4 * X) + 1
  let ExcSh2 : ℕ → Finset ℕ := fun k =>
    @Finset.filter ℕ (fun m => y < (m : ℝ) ∧ decExcRec lam k (m : ℤ))
      (Classical.decPred _) (Finset.Ico (2 ^ k) (2 * 2 ^ k))
  let W : ℕ := ⌈C_W * Real.sqrt (N * Real.log N)⌉₊
  let c3Of : ℕ → ℕ := fun m => ⌊(4 / 15 : ℝ) * ((N - Real.log (m : ℝ)) / (-decMu))⌋₊
  let c5Of : ℕ → ℕ := fun m => ⌊(1 / 6 : ℝ) * ((N - Real.log (m : ℝ)) / (-decMu))⌋₊
  let c7Of : ℕ → ℕ := fun m => ⌊(1 / 30 : ℝ) * ((N - Real.log (m : ℝ)) / (-decMu))⌋₊
  let NarrowProd : ℕ → Finset ℕ := fun m =>
    (Finset.Icc (c3Of m - W) (c3Of m + W) ×ˢ
      (Finset.Icc (c5Of m - W) (c5Of m + W) ×ˢ Finset.Icc (c7Of m - W) (c7Of m + W))).image
      (fun p => 3 ^ p.1 * 5 ^ p.2.1 * 7 ^ p.2.2)
  let NarrowFib : ℕ → Finset ℕ := fun m =>
    @Finset.filter ℕ (fun n => ∃ j : ℕ, (∀ i < j, decU10 lam n j ≤ decU10 lam n i) ∧ T10^[j] n = m ∧
      3 ^ T10PrimeExp 3 j n * 5 ^ T10PrimeExp 5 j n * 7 ^ T10PrimeExp 7 j n ∈ NarrowProd m)
      (Classical.decPred _) (Finset.Ico X (2 * X))
  have hcov2 : Exc2 ⊆ (Finset.Icc ℓy ℓF).biUnion fun k => (ExcSh2 k).biUnion NarrowFib := by
    intro n hn
    obtain ⟨hnI, s, u, hs_prev, hms_lt, hu_le, hurec, hm'y, hm'exc⟩ := hExc2_mem n hn
    set ms := (recChain n s).1; set ts := (recChain n s).2; set m' := T10^[u] ms
    let j : ℕ := ts + u
    have hj_T : T10^[j] n = m' := by dsimp only [j, m']; rw [add_comm, Function.iterate_add_apply, ← hchain_T n s]
    have hj_rec : ∀ i < j, decU10 lam n j ≤ decU10 lam n i := fun i hi => by
      dsimp only [j]; rw [decU10_add lam n ts u, ← hchain_T n s]
      by_cases hit : i < ts
      · have hu0 : decU10 lam ms u ≤ 0 := by
          by_cases h0 : u = 0
          · subst h0; simp [decU10, decS10, T10PrimeExp]
          · simpa [decU10, decS10, T10PrimeExp] using hurec 0 (by omega)
        linarith [hchain_rec n s i hit]
      · have hieq : i = ts + (i - ts) := by omega
        rw [hieq, decU10_add lam n ts (i - ts), ← hchain_T n s]
        linarith [hurec (i - ts) (by omega)]
    have hm'_le_4X : m' ≤ 4 * X := by
      have h1 := (h1a_fib X (by omega) m' (le_trans hy_ge2H hm'y.le)).1 n hnI j hj_rec hj_T
      have hlog_nn : 0 ≤ Real.log (4 * (X : ℝ) / (m' : ℝ)) := by
        have := mul_le_mul_of_nonneg_left h1 hlam.le
        rw [← mul_assoc, mul_inv_cancel₀ hlam.ne', one_mul] at this
        have hj0 : 0 ≤ lam * (j : ℝ) := mul_nonneg hlam.le (Nat.cast_nonneg j)
        linarith
      have hdiv1 : 1 ≤ 4 * (X : ℝ) / (m' : ℝ) := by
        by_contra hlt; push Not at hlt
        linarith [Real.log_neg (div_pos (by positivity) (by linarith : (0 : ℝ) < (m' : ℝ))) hlt]
      exact_mod_cast ((one_le_div (by linarith)).mp hdiv1)
    have hgeom_s : ∑ r ∈ Finset.range s, C_A * Real.sqrt ((Nat.log 2 (recChain n r).1 : ℝ) * Real.log N) ≤
        C_sum * Real.sqrt (N * Real.log N) :=
      dec_geom_fluct hc0_pos hc0_lt1 hCA hX_pos rfl hN16 hlogN_pos hnI le_rfl
        (fun r => (recChain n r).1) (by rw [hchain_zero])
        (fun r _ => hchain_T n r ▸ T10_iter_pos (by have := (Finset.mem_Ico.mp hnI).1; omega) _)
        (fun r hr => by rw [hchain_succ n r]; exact ((hstepI (recChain n r).1).1 (hs_prev r hr)).2.2.2.2)
    have hlog4NF : Real.log (4 * N ^ F) ≤ (F + 2) * Real.log N := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_rpow hN_pos]
      have hln4 : Real.log 4 ≤ 2 := by
        rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat]; linarith [Real.log_two_lt_d9]
      nlinarith only [hln4, hlogN1]
    have hu_tail : (Real.log 9 + 2) * (u : ℝ) ≤ C_tail * Real.sqrt (N * Real.log N) := by
      have h1 := mul_le_mul_of_nonneg_left hu_le (by positivity : 0 ≤ Real.log 9 + 2)
      have h2 := mul_le_mul_of_nonneg_left hlog4NF (by positivity : 0 ≤ (Real.log 9 + 2) * lam⁻¹)
      dsimp only [C_tail]
      calc (Real.log 9 + 2) * (u : ℝ) ≤ (Real.log 9 + 2) * (lam⁻¹ * Real.log (4 * N ^ F)) := h1
        _ ≤ (lam⁻¹ * (F + 2) * (Real.log 9 + 2)) * Real.log N := by linarith
        _ ≤ (lam⁻¹ * (F + 2) * (Real.log 9 + 2)) * Real.sqrt (N * Real.log N) :=
            mul_le_mul_of_nonneg_left hlogN_le_sqrt hCtail_pos.le
    have hchain_dev : ∀ (f : ℕ → ℕ → ℝ) (ν : ℝ),
        (∀ m a b, f m (a + b) = f m a + f (T10^[a] m) b) →
        (∀ m, f m 0 = 0) →
        (∀ r < s, |f (recChain n r).1 (stepI (recChain n r).1) - ν * (stepI (recChain n r).1 : ℝ)| ≤
          C_A * Real.sqrt ((Nat.log 2 (recChain n r).1 : ℝ) * Real.log N)) →
        |f ms u - ν * (u : ℝ)| ≤ (Real.log 9 + 2) * (u : ℝ) →
        |f n j - ν * (j : ℝ)| ≤ (C_sum + C_tail) * Real.sqrt (N * Real.log N) := by
      intro f ν hf_add hf0 hf_step hf_u
      have hts_dev : ∀ r ≤ s, |f n (recChain n r).2 - ν * ((recChain n r).2 : ℝ)| ≤
          ∑ q ∈ Finset.range r, C_A * Real.sqrt ((Nat.log 2 (recChain n q).1 : ℝ) * Real.log N) := by
        intro r
        induction r with
        | zero => intro _; rw [hchain_zero]; simp [hf0]
        | succ r ih =>
          intro hrs
          rw [hchain_succ n r]; dsimp only
          rw [hf_add, ← hchain_T n r, Nat.cast_add, Finset.sum_range_succ]
          have hsp : f n (recChain n r).2 + f (recChain n r).1 (stepI (recChain n r).1) -
              ν * (((recChain n r).2 : ℝ) + (stepI (recChain n r).1 : ℝ)) =
              (f n (recChain n r).2 - ν * ((recChain n r).2 : ℝ)) +
              (f (recChain n r).1 (stepI (recChain n r).1) - ν * (stepI (recChain n r).1 : ℝ)) := by ring
          rw [hsp]
          exact (abs_add_le _ _).trans (add_le_add (ih (by omega)) (hf_step r (by omega)))
      dsimp only [j]
      rw [hf_add n ts u, ← hchain_T n s, Nat.cast_add]
      have hsp : f n ts + f ms u - ν * ((ts : ℝ) + (u : ℝ)) =
          (f n ts - ν * (ts : ℝ)) + (f ms u - ν * (u : ℝ)) := by ring
      rw [hsp]
      have h1 := (abs_add_le _ _).trans (add_le_add ((hts_dev s le_rfl).trans hgeom_s) (hf_u.trans hu_tail))
      linarith
    have hS_j_dev : |decS10 n j - decMu * (j : ℝ)| ≤ (C_sum + C_tail) * Real.sqrt (N * Real.log N) := by
      apply hchain_dev decS10 decMu decS10_add (fun m => by simp [decS10, T10PrimeExp])
        (fun r hr => ((hs_prev r hr).2.2 _ ((hstepI _).1 (hs_prev r hr)).2.1).1)
      have hmu_u : |decMu * (u : ℝ)| ≤ (u : ℝ) := by
        rw [abs_mul, abs_of_neg (by linarith : decMu < 0), abs_of_nonneg (Nat.cast_nonneg u)]
        nlinarith only [hneg_mu_lt, Nat.cast_nonneg (α := ℝ) u]
      linarith [abs_sub (decS10 ms u) (decMu * (u : ℝ)), decS10_abs_le ms u]
    have hj_loc : |(j : ℝ) - (N - Real.log (m' : ℝ)) / (-decMu)| ≤
        ((C_sum + C_tail + Real.log 4 + 2) / (-decMu)) * Real.sqrt (N * Real.log N) := by
      have hoff_j := dec_rec_off_nat hlam n j hj_rec; rw [hj_T] at hoff_j
      have hm'_half : (m' : ℝ) / 2 ≤ (n : ℝ) * Real.exp (decS10 n j) ∧
          (n : ℝ) * Real.exp (decS10 n j) ≤ 2 * (m' : ℝ) := by
        have := abs_le.mp hoff_j; constructor <;> linarith
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hX_pos (by exact_mod_cast (Finset.mem_Ico.mp hnI).1)
      have hlog_nS : |Real.log (m' : ℝ) - Real.log (n : ℝ) - decS10 n j| ≤ Real.log 2 := by
        have hlo := Real.log_le_log (by linarith) hm'_half.1
        have hhi := Real.log_le_log (by positivity) hm'_half.2
        rw [Real.log_div (by linarith) (by norm_num), Real.log_mul hn_pos.ne' (Real.exp_pos _).ne',
          Real.log_exp] at hlo
        rw [Real.log_mul hn_pos.ne' (Real.exp_pos _).ne', Real.log_exp,
          Real.log_mul (by norm_num) (by linarith)] at hhi
        rw [abs_le]; constructor <;> linarith
      have hlog_nN : |Real.log (n : ℝ) - N| ≤ Real.log 2 := by
        have hlo := Real.log_le_log hX_pos (by exact_mod_cast (Finset.mem_Ico.mp hnI).1 : (X : ℝ) ≤ (n : ℝ))
        have hhi := Real.log_le_log hn_pos (by exact_mod_cast (Finset.mem_Ico.mp hnI).2.le : (n : ℝ) ≤ 2 * (X : ℝ))
        rw [Real.log_mul (by norm_num) hX_pos.ne'] at hhi
        rw [abs_le]; constructor <;> linarith
      have hcomb : |(-decMu) * (j : ℝ) - (N - Real.log (m' : ℝ))| ≤
          (C_sum + C_tail + Real.log 4 + 2) * Real.sqrt (N * Real.log N) := by
        have hsp : (-decMu) * (j : ℝ) - (N - Real.log (m' : ℝ)) =
            (decS10 n j - decMu * (j : ℝ)) + (Real.log (m' : ℝ) - Real.log (n : ℝ) - decS10 n j) +
            (Real.log (n : ℝ) - N) := by ring
        rw [hsp]
        have h1 := (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add hS_j_dev hlog_nS)) hlog_nN)
        have hln4 : Real.log 2 + Real.log 2 = Real.log 4 := by
          rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        have h2 : Real.log 4 ≤ (Real.log 4 + 2) * Real.sqrt (N * Real.log N) := by
          have hln4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          nlinarith only [hln4_nn, hsqrt_ge1]
        linarith
      have hdiv : (j : ℝ) - (N - Real.log (m' : ℝ)) / (-decMu) =
          ((-decMu) * (j : ℝ) - (N - Real.log (m' : ℝ))) / (-decMu) := by
        symm; rw [sub_div, mul_div_cancel_left₀ _ hneg_mu_pos.ne']
      rw [hdiv, abs_div, abs_of_pos hneg_mu_pos]
      calc |(-decMu) * (j : ℝ) - (N - Real.log (m' : ℝ))| / (-decMu)
          ≤ ((C_sum + C_tail + Real.log 4 + 2) * Real.sqrt (N * Real.log N)) / (-decMu) :=
            div_le_div_of_nonneg_right hcomb hneg_mu_pos.le
        _ = ((C_sum + C_tail + Real.log 4 + 2) / (-decMu)) * Real.sqrt (N * Real.log N) := by ring
    have hprime_in_Icc : ∀ (p : ℕ) (ν : ℝ), 0 ≤ ν → ν ≤ 1 →
        (∀ r < s, |(T10PrimeExp p (stepI (recChain n r).1) (recChain n r).1 : ℝ) - ν * (stepI (recChain n r).1 : ℝ)| ≤
          C_A * Real.sqrt ((Nat.log 2 (recChain n r).1 : ℝ) * Real.log N)) →
        T10PrimeExp p j n ∈ Finset.Icc (⌊ν * ((N - Real.log (m' : ℝ)) / (-decMu))⌋₊ - W)
          (⌊ν * ((N - Real.log (m' : ℝ)) / (-decMu))⌋₊ + W) := by
      intro p ν hν0 hν1 hpr_step
      have hp_dev : |(T10PrimeExp p j n : ℝ) - ν * (j : ℝ)| ≤ (C_sum + C_tail) * Real.sqrt (N * Real.log N) := by
        apply hchain_dev (fun m i => (T10PrimeExp p i m : ℝ)) ν
          (fun m a b => by rw [T10PrimeExp_add, Nat.cast_add])
          (fun m => by simp [T10PrimeExp]) hpr_step
        have h1 : (T10PrimeExp p u ms : ℝ) ≤ 2 * (u : ℝ) := by exact_mod_cast T10PrimeExp_le_two_mul p u ms
        have hln9 : 0 ≤ Real.log 9 := Real.log_nonneg (by norm_num)
        have hu_nn : (0 : ℝ) ≤ (u : ℝ) := Nat.cast_nonneg u
        have hp_nn : (0 : ℝ) ≤ (T10PrimeExp p u ms : ℝ) := Nat.cast_nonneg _
        rw [abs_le]; constructor <;> nlinarith only [h1, hln9, hu_nn, hp_nn, hν0, hν1]
      set center_r : ℝ := ν * ((N - Real.log (m' : ℝ)) / (-decMu))
      have hcent_nn : 0 ≤ center_r := by
        have hm'_le_X : (m' : ℝ) ≤ (X : ℝ) := by
          have hoff_u := dec_rec_off_nat hlam ms u hurec
          have hU0 : decU10 lam ms u ≤ 0 := by
            by_cases h0 : u = 0
            · subst h0; simp [decU10, decS10, T10PrimeExp]
            · simpa [decU10, decS10, T10PrimeExp] using hurec 0 (by omega)
          have hS_le1 : Real.exp (decS10 ms u) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by unfold decU10 at hU0; linarith [mul_nonneg hlam.le (Nat.cast_nonneg u)])
          have h2' : (m' : ℝ) ≤ N ^ F + H_lam := by
            linarith [(abs_le.mp hoff_u).2, mul_le_mul_of_nonneg_left hS_le1 (Nat.cast_nonneg (α := ℝ) ms)]
          linarith
        have hlogm'_le_N : Real.log (m' : ℝ) ≤ N := Real.log_le_log (by linarith) hm'_le_X
        exact mul_nonneg hν0 (div_nonneg (by linarith) hneg_mu_pos.le)
      have hdiff_c : |(T10PrimeExp p j n : ℝ) - center_r| ≤ (C_W - 1) * Real.sqrt (N * Real.log N) := by
        have hsp : (T10PrimeExp p j n : ℝ) - center_r =
            ((T10PrimeExp p j n : ℝ) - ν * (j : ℝ)) + ν * ((j : ℝ) - (N - Real.log (m' : ℝ)) / (-decMu)) := by
          dsimp only [center_r]; ring
        rw [hsp]
        have hterm2 : |ν * ((j : ℝ) - (N - Real.log (m' : ℝ)) / (-decMu))| ≤
            ((C_sum + C_tail + Real.log 4 + 2) / (-decMu)) * Real.sqrt (N * Real.log N) := by
          rw [abs_mul, abs_of_nonneg hν0]
          have hcoef_nn : 0 ≤ ((C_sum + C_tail + Real.log 4 + 2) / (-decMu)) * Real.sqrt (N * Real.log N) :=
            mul_nonneg (div_nonneg (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]) hneg_mu_pos.le)
              (Real.sqrt_nonneg _)
          exact (mul_le_mul_of_nonneg_left hj_loc hν0).trans
            ((mul_le_mul_of_nonneg_right hν1 hcoef_nn).trans_eq (one_mul _))
        have h1 := (abs_add_le _ _).trans (add_le_add hp_dev hterm2)
        have hcw : C_sum + C_tail + (C_sum + C_tail + Real.log 4 + 2) / (-decMu) ≤ C_W - 1 := by
          dsimp only [C_W]
          have hln4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
          have hmul : (C_sum + C_tail + Real.log 4 + 2) * (1 + 1 / (-decMu)) =
              (C_sum + C_tail + Real.log 4 + 2) + (C_sum + C_tail + Real.log 4 + 2) / (-decMu) := by ring
          linarith
        have hcw_mul := mul_le_mul_of_nonneg_right hcw (Real.sqrt_nonneg (N * Real.log N))
        linarith
      have hfl_diff : |(⌊center_r⌋₊ : ℝ) - center_r| ≤ 1 := by
        have h1 : (⌊center_r⌋₊ : ℝ) ≤ center_r := Nat.floor_le hcent_nn
        have h2 : center_r < (⌊center_r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one center_r
        rw [abs_le]; constructor <;> linarith
      have hW_ge : C_W * Real.sqrt (N * Real.log N) ≤ (W : ℝ) := Nat.le_ceil _
      have hdist_W : |(T10PrimeExp p j n : ℝ) - (⌊center_r⌋₊ : ℝ)| ≤ (W : ℝ) := by
        have hsp : (T10PrimeExp p j n : ℝ) - (⌊center_r⌋₊ : ℝ) =
            ((T10PrimeExp p j n : ℝ) - center_r) - ((⌊center_r⌋₊ : ℝ) - center_r) := by ring
        rw [hsp]; linarith [(abs_sub _ _).trans (add_le_add hdiff_c hfl_diff)]
      have hbd := abs_le.mp hdist_W
      rw [Finset.mem_Icc]
      have hlo_n : ⌊center_r⌋₊ ≤ T10PrimeExp p j n + W := by
        have : (⌊center_r⌋₊ : ℝ) ≤ (T10PrimeExp p j n : ℝ) + (W : ℝ) := by linarith
        exact_mod_cast this
      have hhi_n : T10PrimeExp p j n ≤ ⌊center_r⌋₊ + W := by
        have : (T10PrimeExp p j n : ℝ) ≤ (⌊center_r⌋₊ : ℝ) + (W : ℝ) := by linarith
        exact_mod_cast this
      omega
    let k' : ℕ := Nat.log 2 m'
    have hk'_lo : ℓy ≤ k' := Nat.log_mono_right (by
      have h1 : (⌊y⌋₊ : ℝ) ≤ y := Nat.floor_le hy_pos.le
      exact_mod_cast (lt_of_le_of_lt h1 hm'y).le)
    have hk'_hi : k' ≤ ℓF := le_trans (Nat.log_mono_right hm'_le_4X) (Nat.le_succ _)
    refine Finset.mem_biUnion.mpr ⟨k', Finset.mem_Icc.mpr ⟨hk'_lo, hk'_hi⟩, ?_⟩
    refine Finset.mem_biUnion.mpr ⟨m', ?_, ?_⟩
    · simp only [ExcSh2, Finset.mem_filter, Finset.mem_Ico]
      have h1 := Nat.pow_log_le_self 2 (Nat.ne_of_gt (by exact_mod_cast (by linarith : (0 : ℝ) < (m' : ℝ)) : 0 < m'))
      have h2 : m' < 2 * 2 ^ k' := by rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) m'
      exact ⟨⟨h1, h2⟩, hm'y, hm'exc⟩
    · simp only [NarrowFib, Finset.mem_filter]
      refine ⟨hnI, j, hj_rec, hj_T, ?_⟩
      simp only [NarrowProd, Finset.mem_image, Finset.mem_product]
      refine ⟨(T10PrimeExp 3 j n, (T10PrimeExp 5 j n, T10PrimeExp 7 j n)), ⟨?_, ?_, ?_⟩, rfl⟩
      · exact hprime_in_Icc 3 (4 / 15) (by norm_num) (by norm_num)
          (fun r hr => ((hs_prev r hr).2.2 _ ((hstepI _).1 (hs_prev r hr)).2.1).2.1)
      · exact hprime_in_Icc 5 (1 / 6) (by norm_num) (by norm_num)
          (fun r hr => ((hs_prev r hr).2.2 _ ((hstepI _).1 (hs_prev r hr)).2.1).2.2.1)
      · exact hprime_in_Icc 7 (1 / 30) (by norm_num) (by norm_num)
          (fun r hr => ((hs_prev r hr).2.2 _ ((hstepI _).1 (hs_prev r hr)).2.1).2.2.2)
  have hNP_card : ∀ m' : ℕ, ((NarrowProd m').card : ℝ) ≤ C_box * (N * Real.log N) ^ ((3 / 2 : ℝ)) := by
    intro m'
    have hsub_set : (NarrowProd m' : Set ℕ) ⊆
        {A : ℕ | ∃ u3 u5 u7 : ℕ,
          c3Of m' ≤ u3 + W ∧ u3 ≤ c3Of m' + W ∧
          c5Of m' ≤ u5 + W ∧ u5 ≤ c5Of m' + W ∧
          c7Of m' ≤ u7 + W ∧ u7 ≤ c7Of m' + W ∧
          A = 3 ^ u3 * 5 ^ u5 * 7 ^ u7} := by
      intro A hA
      rw [Finset.mem_coe] at hA
      simp only [NarrowProd, Finset.mem_image, Finset.mem_product, Finset.mem_Icc] at hA
      obtain ⟨⟨u3, u5, u7⟩, ⟨⟨h3l, h3u⟩, ⟨h5l, h5u⟩, ⟨h7l, h7u⟩⟩, rfl⟩ := hA
      dsimp only at h3l h3u h5l h5u h7l h7u
      exact ⟨u3, u5, u7, by omega, h3u, by omega, h5u, by omega, h7u, rfl⟩
    have hfin : {A : ℕ | ∃ u3 u5 u7 : ℕ,
        c3Of m' ≤ u3 + W ∧ u3 ≤ c3Of m' + W ∧
        c5Of m' ≤ u5 + W ∧ u5 ≤ c5Of m' + W ∧
        c7Of m' ≤ u7 + W ∧ u7 ≤ c7Of m' + W ∧
        A = 3 ^ u3 * 5 ^ u5 * 7 ^ u7}.Finite :=
      (Finset.finite_toSet (NarrowProd m')).subset fun A hA => by
        rcases hA with ⟨u3, u5, u7, h3l, h3u, h5l, h5u, h7l, h7u, rfl⟩
        rw [Finset.mem_coe]; simp only [NarrowProd, Finset.mem_image, Finset.mem_product, Finset.mem_Icc]
        refine ⟨(u3, (u5, u7)), ?_, rfl⟩
        dsimp only
        exact ⟨⟨by omega, h3u⟩, ⟨by omega, h5u⟩, ⟨by omega, h7u⟩⟩
    have hcard_W : (NarrowProd m').card ≤ (2 * W + 1) ^ 3 := by
      rw [← Set.ncard_coe_finset]
      exact (Set.ncard_le_ncard hsub_set hfin).trans
        (decimal_polylog_window_and_prime_fiber_reduction.2.2 (c3Of m') (c5Of m') (c7Of m') W)
    have h2W1 : ((2 * W + 1 : ℕ) : ℝ) ≤ (2 * C_W + 3) * Real.sqrt (N * Real.log N) := by
      have hW_lt : (W : ℝ) < C_W * Real.sqrt (N * Real.log N) + 1 := Nat.ceil_lt_add_one (by positivity)
      push_cast; nlinarith only [hW_lt, hsqrt_ge1]
    have hpow3 : ((2 * W + 1 : ℕ) : ℝ) ^ 3 ≤ C_box * (N * Real.log N) ^ ((3 / 2 : ℝ)) := by
      have hsq3 : (Real.sqrt (N * Real.log N)) ^ (3 : ℕ) = (N * Real.log N) ^ ((3 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; congr 1; norm_num
      calc ((2 * W + 1 : ℕ) : ℝ) ^ 3
          ≤ ((2 * C_W + 3) * Real.sqrt (N * Real.log N)) ^ 3 := pow_le_pow_left₀ (by positivity) h2W1 3
        _ = C_box * (Real.sqrt (N * Real.log N)) ^ 3 := by rw [mul_pow]
        _ = C_box * (N * Real.log N) ^ ((3 / 2 : ℝ)) := by rw [hsq3]
    exact (by exact_mod_cast hcard_W : ((NarrowProd m').card : ℝ) ≤ ((2 * W + 1 : ℕ) : ℝ) ^ 3).trans hpow3
  have hNF_card : ∀ k ∈ Finset.Icc ℓy ℓF, ∀ m' ∈ ExcSh2 k,
      ((NarrowFib m').card : ℝ) ≤
        3 * (8 * H_lam + 4) * C_box * (N * Real.log N) ^ ((3 / 2 : ℝ)) * (X : ℝ) / (2 : ℝ) ^ k := by
    intro k _ m' hm'
    simp only [ExcSh2, Finset.mem_filter, Finset.mem_Ico] at hm'
    have hm'_ge2H : 2 * H_lam + 2 ≤ (m' : ℝ) := le_trans hy_ge2H hm'.2.1.le
    let Jmax : ℕ := ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊
    let FibA : ℕ → Finset ℕ := fun A =>
      @Finset.filter ℕ (fun n => ∃ j ≤ Jmax, (∀ i < j, decU10 lam n j ≤ decU10 lam n i) ∧ T10^[j] n = m' ∧
        3 ^ T10PrimeExp 3 j n * 5 ^ T10PrimeExp 5 j n * 7 ^ T10PrimeExp 7 j n = A)
        (Classical.decPred _) (Finset.Ico X (2 * X))
    have hsub_u : NarrowFib m' ⊆ (NarrowProd m').biUnion FibA := by
      intro n hn
      simp only [NarrowFib, Finset.mem_filter] at hn
      obtain ⟨hnI, j, hjrec, hjm, hA_mem⟩ := hn
      have hj_le : j ≤ Jmax := by
        have h1 := (h1a_fib X (by omega) m' hm'_ge2H).1 n hnI j hjrec hjm
        exact Nat.le_floor (h1.trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log (div_pos (by positivity) (by linarith : (0 : ℝ) < (m' : ℝ)))
            (div_le_self (by positivity) (by linarith))) (inv_nonneg.mpr hlam.le)))
      refine Finset.mem_biUnion.mpr ⟨_, hA_mem, ?_⟩
      simp only [FibA, Finset.mem_filter]; exact ⟨hnI, j, hj_le, hjrec, hjm, rfl⟩
    have hdiv : (X : ℝ) / (m' : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ k :=
      div_le_div_of_nonneg_left hX_pos.le (by positivity) (by exact_mod_cast hm'.1.1)
    calc ((NarrowFib m').card : ℝ)
        ≤ ∑ A ∈ NarrowProd m', ((FibA A).card : ℝ) := by
          exact_mod_cast (Finset.card_le_card hsub_u).trans Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ NarrowProd m', (3 * (8 * H_lam + 4) * (X : ℝ) / (m' : ℝ)) :=
          Finset.sum_le_sum fun A _ => thm1c_exc2_narrow_fib hlam hlam_lt_ln2 hσ hSpec (by omega) hm'_ge2H A
      _ = ((NarrowProd m').card : ℝ) * (3 * (8 * H_lam + 4) * ((X : ℝ) / (m' : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ (C_box * (N * Real.log N) ^ ((3 / 2 : ℝ))) * (3 * (8 * H_lam + 4) * ((X : ℝ) / (2 : ℝ) ^ k)) :=
          mul_le_mul (hNP_card m') (mul_le_mul_of_nonneg_left hdiv (by positivity)) (by positivity) (by positivity)
      _ = 3 * (8 * H_lam + 4) * C_box * (N * Real.log N) ^ ((3 / 2 : ℝ)) * (X : ℝ) / (2 : ℝ) ^ k := by ring
  have hExcSh2_card : ∀ k : ℕ, ((ExcSh2 k).card : ℝ) ≤ 20 * 100 * ((2 ^ k : ℕ) : ℝ) ^ (1 - σ) := by
    intro k
    let ExcZ : ℤ → Prop := fun z => ∀ i : ℕ, 1 ≤ i → i ≤ k →
      0 < (∑ r ∈ Finset.range i, Real.log (|(decA10 (T10Int^[r] z) : ℝ)| / 2)) + lam * (i : ℝ)
    have hper : ∀ m1 m2 : ℤ, m1 % ((10 * 2 ^ k : ℕ) : ℤ) = m2 % ((10 * 2 ^ k : ℕ) : ℤ) →
        (ExcZ m1 ↔ ExcZ m2) := fun m1 m2 hmod => by
      have hU := (h1a_per k).1 m1 m2 hmod
      constructor <;> intro h i hi1 hik
      · have hUi := hU i hik; dsimp only at hUi; rw [← hUi]; exact h i hi1 hik
      · have hUi := hU i hik; dsimp only at hUi; rw [hUi]; exact h i hi1 hik
    have hmark : ∀ r : Fin (10 * 2 ^ k), ExcZ (r.val : ℤ) →
        1 ≤ Real.exp ((27 / 250 : ℝ) * ((∑ i ∈ Finset.range k, Real.log (|(decA10 (T10Int^[i] (r.val : ℤ)) : ℝ)| / 2)) + lam * (k : ℝ))) := fun r hr => by
      apply Real.one_le_exp
      by_cases hk0 : k = 0
      · subst hk0; simp
      · exact mul_nonneg (by norm_num) (hr k (by omega) le_rfl).le
    have hcnt := signed_shell_exceptional_count_and_record_stopping.1 2 10 k (by decide) (by decide) (by decide)
      ExcZ (fun r => (∑ i ∈ Finset.range k, Real.log (|(decA10 (T10Int^[i] (r.val : ℤ)) : ℝ)| / 2)) + lam * (k : ℝ))
      (by norm_num : (0 : ℝ) < 27 / 250) (by norm_num : (0 : ℝ) ≤ (10 ^ 11 : ℝ) / (10 ^ 9 : ℝ))
      hper hmark (h1a_per k).2
    have hsub : (ExcSh2 k).image (fun m : ℕ => (m : ℤ)) ⊆
        @Finset.filter ℤ ExcZ (Classical.decPred _)
          (Finset.Ico ((2 ^ k : ℕ) : ℤ) ((2 * 2 ^ k : ℕ) : ℤ) ∪
            Finset.Ioc (-((2 * 2 ^ k : ℕ) : ℤ)) (-((2 ^ k : ℕ) : ℤ))) := by
      intro z hz
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hz
      simp only [ExcSh2, Finset.mem_filter, Finset.mem_Ico] at hm ⊢
      refine ⟨Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by exact_mod_cast hm.1.1, by exact_mod_cast hm.1.2⟩), ?_⟩
      intro i hi1 hik
      have h := hm.2.2 i hi1 hik
      simpa only [Int.toNat_natCast, decU10_eq_sum] using h
    have hcard_le : (ExcSh2 k).card ≤ _ :=
      (Finset.card_image_of_injective _ Int.ofNat_injective) ▸ Finset.card_le_card hsub
    dsimp only at hcnt
    have h100 : 2 * ((10 : ℕ) : ℝ) * ((10 ^ 11 : ℝ) / (10 ^ 9 : ℝ)) = 20 * 100 := by norm_num
    rw [h100] at hcnt
    exact (Nat.cast_le.mpr hcard_le).trans hcnt
  have hgeom_y : ∑ k ∈ Finset.Icc ℓy ℓF, ((2 : ℝ) ^ (-σ)) ^ k ≤
      ((2 : ℝ) ^ σ / (1 - (2 : ℝ) ^ (-σ))) * y ^ (-σ) := by
    have hq_pos : 0 < (2 : ℝ) ^ (-σ) := Real.rpow_pos_of_pos (by norm_num) _
    have hq_lt1 : (2 : ℝ) ^ (-σ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hIco : Finset.Icc ℓy ℓF = Finset.Ico ℓy (ℓF + 1) := by ext n; simp
    have hsum_le : ∑ k ∈ Finset.Icc ℓy ℓF, ((2 : ℝ) ^ (-σ)) ^ k ≤ ((2 : ℝ) ^ (-σ)) ^ ℓy / (1 - (2 : ℝ) ^ (-σ)) := by
      rw [hIco]; exact geom_sum_Ico_le_of_lt_one hq_pos.le hq_lt1
    have hy_lt : y < 2 * ((2 ^ ℓy : ℕ) : ℝ) := by
      have h1 : y < (⌊y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one y
      have h2 : ⌊y⌋₊ + 1 ≤ 2 ^ (ℓy + 1) := Nat.lt_pow_succ_log_self (by decide) ⌊y⌋₊
      have h3 : (⌊y⌋₊ : ℝ) + 1 ≤ ((2 ^ (ℓy + 1) : ℕ) : ℝ) := by exact_mod_cast h2
      rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat] at h3; linarith
    have hpow_ly : ((2 : ℝ) ^ (-σ)) ^ ℓy ≤ (2 : ℝ) ^ σ * y ^ (-σ) := by
      have h1 : (2 * ((2 ^ ℓy : ℕ) : ℝ)) ^ (-σ) ≤ y ^ (-σ) :=
        Real.rpow_le_rpow_of_nonpos hy_pos hy_lt.le (by linarith)
      have hpow_eq : (2 * ((2 ^ ℓy : ℕ) : ℝ)) ^ (-σ) = (2 : ℝ) ^ (-σ) * ((2 : ℝ) ^ (-σ)) ^ ℓy := by
        rw [Real.mul_rpow (by norm_num) (by positivity), Nat.cast_pow, Nat.cast_ofNat,
          ← Real.rpow_natCast (2 : ℝ) ℓy, ← Real.rpow_mul (by norm_num),
          mul_comm (ℓy : ℝ) (-σ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      rw [hpow_eq] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) σ).le
      rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_neg_cancel, Real.rpow_zero, one_mul] at hmul
      exact hmul
    calc ∑ k ∈ Finset.Icc ℓy ℓF, ((2 : ℝ) ^ (-σ)) ^ k
        ≤ ((2 : ℝ) ^ (-σ)) ^ ℓy / (1 - (2 : ℝ) ^ (-σ)) := hsum_le
      _ ≤ ((2 : ℝ) ^ σ * y ^ (-σ)) / (1 - (2 : ℝ) ^ (-σ)) :=
          div_le_div_of_nonneg_right hpow_ly (by linarith)
      _ = ((2 : ℝ) ^ σ / (1 - (2 : ℝ) ^ (-σ))) * y ^ (-σ) := by ring
  have hpow_alg : (N * Real.log N) ^ ((3 / 2 : ℝ)) * y ^ (-σ) =
      N ^ ((3 / 2 : ℝ) - B * σ) * (Real.log N) ^ ((3 / 2 : ℝ)) := by
    dsimp only [y]
    rw [Real.mul_rpow hN_pos.le hlogN_pos.le, ← Real.rpow_mul hN_pos.le, mul_right_comm, ← Real.rpow_add hN_pos]
    congr 2; ring
  calc (Exc2.card : ℝ)
      ≤ ∑ k ∈ Finset.Icc ℓy ℓF, (((ExcSh2 k).biUnion NarrowFib).card : ℝ) := by
        exact_mod_cast (Finset.card_le_card hcov2).trans Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.Icc ℓy ℓF, ∑ m' ∈ ExcSh2 k, ((NarrowFib m').card : ℝ) :=
        Finset.sum_le_sum fun k _ => by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ k ∈ Finset.Icc ℓy ℓF, ((ExcSh2 k).card : ℝ) *
          (3 * (8 * H_lam + 4) * C_box * (N * Real.log N) ^ ((3 / 2 : ℝ)) * (X : ℝ) / (2 : ℝ) ^ k) := by
        refine Finset.sum_le_sum fun k hk => ?_
        exact (Finset.sum_le_sum fun m' hm' => hNF_card k hk m' hm').trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ ∑ k ∈ Finset.Icc ℓy ℓF, (20 * 100 * ((2 ^ k : ℕ) : ℝ) ^ (1 - σ)) *
          (3 * (8 * H_lam + 4) * C_box * (N * Real.log N) ^ ((3 / 2 : ℝ)) * (X : ℝ) / (2 : ℝ) ^ k) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right (hExcSh2_card k) (by positivity)
    _ = (60 * 100 * (8 * H_lam + 4) * C_box * (N * Real.log N) ^ ((3 / 2 : ℝ)) * (X : ℝ)) *
          ∑ k ∈ Finset.Icc ℓy ℓF, ((2 : ℝ) ^ (-σ)) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
        have hcancel : ((2 ^ k : ℕ) : ℝ) ^ (1 - σ) / (2 : ℝ) ^ k = ((2 : ℝ) ^ (-σ)) ^ k := by
          rw [Real.rpow_sub h2k_pos, Real.rpow_one, Nat.cast_pow, Nat.cast_ofNat, div_div_cancel_left' (by positivity),
            ← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_neg (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-σ)) k,
            ← Real.rpow_mul (by norm_num)]
          congr 1; ring
        have hterm_eq : ∀ (A0 B0 C0 D0 E0 F0 : ℝ), (20 * 100 * A0) * (3 * B0 * C0 * D0 * E0 / F0) =
            (60 * 100 * B0 * C0 * D0 * E0) * (A0 / F0) := fun _ _ _ _ _ _ => by ring
        rw [hterm_eq, hcancel]
    _ ≤ (60 * 100 * (8 * H_lam + 4) * C_box * (N * Real.log N) ^ ((3 / 2 : ℝ)) * (X : ℝ)) *
          (((2 : ℝ) ^ σ / (1 - (2 : ℝ) ^ (-σ))) * y ^ (-σ)) :=
        mul_le_mul_of_nonneg_left hgeom_y (by positivity)
    _ = (60 * 100 * (8 * H_lam + 4) * C_box * ((2 : ℝ) ^ σ / (1 - (2 : ℝ) ^ (-σ)))) *
          ((N * Real.log N) ^ ((3 / 2 : ℝ)) * y ^ (-σ)) * (X : ℝ) := by
        have hre : ∀ (P Q R S T : ℝ), (P * Q * R) * (S * T) = (P * S) * (Q * T) * R := fun _ _ _ _ _ => by ring
        exact hre _ _ _ _ _
    _ = (60 * 100 * (8 * H_lam + 4) * C_box * ((2 : ℝ) ^ σ / (1 - (2 : ℝ) ^ (-σ)))) *
          N ^ ((3 / 2 : ℝ) - B * σ) * (Real.log N) ^ ((3 / 2 : ℝ)) * (X : ℝ) := by
        rw [hpow_alg]; simp only [mul_assoc]
    _ ≤ C_exc2 * N ^ ((3 / 2 : ℝ) - B * σ) * (Real.log N) ^ ((3 / 2 : ℝ)) * (X : ℝ) := by
        have : 60 * 100 * (8 * H_lam + 4) * C_box * ((2 : ℝ) ^ σ / (1 - (2 : ℝ) ^ (-σ))) ≤ C_exc2 := by
          dsimp only [C_exc2]; linarith
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this (by positivity)) (by positivity))
          hX_pos.le

private def decRecChain (stepI : ℕ → ℕ) (n : ℕ) : ℕ → ℕ × ℕ
  | 0 => (n, 0)
  | r + 1 => let p := decRecChain stepI n r; (T10^[stepI p.1] p.1, p.2 + stepI p.1)

set_option maxHeartbeats 600000 in
/-- Theorem 1(c) for decimal `T_10`. Write `μ = (4/15) log 3 + (1/6) log 5 + (1/30) log 7 - log 2`, `c_0 = (-μ - λ) / (2 log 2)`,
`S10 n i = ∑_{p ∈ {3,5,7}} T10PrimeExp p i n · log p - i log 2` and `U10 n i = S10 n i + λ i`. Assume the maximal-Azuma bound `hAzuma`, `0 < λ < -μ`, `σ > 0`, `B > 3/(2σ)`, `K ≥ 0`, `C_A > 0` and
`exp((27/250) λ) · barrierRNum / barrierRDen ≤ 2^{-σ}`. For large natural `X`, `N = log X`: (i) if `m ≥ N^F` and `|S10 m i - μ i| ≤ C_A √(ℓ log N)`
for `i ≤ ℓ = ⌊log_2 m⌋`, the earliest minimizer `i*` of `U10 m` on `0..ℓ` has `i* ≥ 1` and `log(T_10^[i*] m) ≤ (1 - c_0) log m`; (ii) outside a counted
set of starts `n ∈ [X, 2X)`, first passage `τ` to `≤ N^B` has `|log(T_10^[j] n) - (log n + μ j)| ≤ C_traj √(N log N)` for `j ≤ τ` and `|τ - (1/|μ|) log n|
≤ C_clk √(N log N)`. Proof steps only: the split at `N^F` and the `(2 W + 1)^3` box count of `decimal_polylog_window_and_prime_fiber_reduction`. -/
theorem thm1c_decimal_polylog_trajectory_and_clock
    {lam σ B K C_A : ℝ}
    (hlam : 0 < lam)
    (hlam_lt : lam < -((4 / 15 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 + (1 / 30 : ℝ) * Real.log 7 - Real.log 2))
    (hσ : 0 < σ) (hB : 3 / (2 * σ) < B) (hK : 0 ≤ K) (hCA : 0 < C_A)
    (hSpec : Real.exp ((27 / 250 : ℝ) * lam) * ((barrierRNum : ℝ) / (barrierRDen : ℝ)) ≤ (2 : ℝ) ^ (-σ))
    (hAzuma : ∀ (N_real : ℝ) (k : ℕ), 2 ≤ N_real → 1 ≤ k →
      let μ : ℝ := (4 / 15 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 + (1 / 30 : ℝ) * Real.log 7 - Real.log 2
      let S10 : ℕ → ℕ → ℝ := fun n i =>
        (T10PrimeExp 3 i n : ℝ) * Real.log 3 + (T10PrimeExp 5 i n : ℝ) * Real.log 5 +
        (T10PrimeExp 7 i n : ℝ) * Real.log 7 - (i : ℝ) * Real.log 2
      let Bad : Fin (5 * 2 ^ k) → Prop := fun r =>
        ∃ i ≤ k,
          C_A * Real.sqrt ((k : ℝ) * Real.log N_real) < |S10 r.val i - μ * (i : ℝ)| ∨
          C_A * Real.sqrt ((k : ℝ) * Real.log N_real) < |(T10PrimeExp 3 i r.val : ℝ) - (4 / 15 : ℝ) * (i : ℝ)| ∨
          C_A * Real.sqrt ((k : ℝ) * Real.log N_real) < |(T10PrimeExp 5 i r.val : ℝ) - (1 / 6 : ℝ) * (i : ℝ)| ∨
          C_A * Real.sqrt ((k : ℝ) * Real.log N_real) < |(T10PrimeExp 7 i r.val : ℝ) - (1 / 30 : ℝ) * (i : ℝ)|
      (((@Finset.filter (Fin (5 * 2 ^ k)) Bad (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) /
        ((5 * 2 ^ k : ℕ) : ℝ) ≤ N_real ^ (-K)) :
    let μ : ℝ := (4 / 15 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 + (1 / 30 : ℝ) * Real.log 7 - Real.log 2
    let c0 : ℝ := (-μ - lam) / (2 * Real.log 2)
    let S10 : ℕ → ℕ → ℝ := fun n i =>
      (T10PrimeExp 3 i n : ℝ) * Real.log 3 + (T10PrimeExp 5 i n : ℝ) * Real.log 5 +
      (T10PrimeExp 7 i n : ℝ) * Real.log 7 - (i : ℝ) * Real.log 2
    let U10 : ℕ → ℕ → ℝ := fun n i => S10 n i + lam * (i : ℝ)
    ∃ (F C_exc1 C_exc2 C_traj C_clk X0 : ℝ),
      B ≤ F ∧ 0 < C_exc1 ∧ 0 < C_exc2 ∧ 0 < C_traj ∧ 0 < C_clk ∧ 16 ≤ X0 ∧
      (∀ (X : ℕ), X0 ≤ (X : ℝ) →
        let N : ℝ := Real.log (X : ℝ)
        ∀ (m : ℕ), N ^ F ≤ (m : ℝ) →
          let ℓ : ℕ := Nat.log 2 m
          (∀ i ≤ ℓ, |S10 m i - μ * (i : ℝ)| ≤ C_A * Real.sqrt ((ℓ : ℝ) * Real.log N)) →
          ∃ i_star : ℕ, 1 ≤ i_star ∧ i_star ≤ ℓ ∧
            (∀ i < i_star, U10 m i_star < U10 m i) ∧
            (∀ i ≤ ℓ, U10 m i_star ≤ U10 m i) ∧
            Real.log ((T10^[i_star] m : ℕ) : ℝ) ≤ (1 - c0) * Real.log (m : ℝ)) ∧
      (∀ (X : ℕ), X0 ≤ (X : ℝ) →
        let N : ℝ := Real.log (X : ℝ)
        let y : ℝ := N ^ B
        let Good : ℕ → Prop := fun n =>
          ∃ τ : ℕ,
            ((T10^[τ] n : ℕ) : ℝ) ≤ y ∧
            y / 4 ≤ ((T10^[τ] n : ℕ) : ℝ) ∧
            (∀ j < τ, y < ((T10^[j] n : ℕ) : ℝ)) ∧
            (∀ j ≤ τ, |Real.log ((T10^[j] n : ℕ) : ℝ) - (Real.log (n : ℝ) + μ * (j : ℝ))| ≤
              C_traj * Real.sqrt (N * Real.log N)) ∧
            |(τ : ℝ) - (1 / (-μ)) * Real.log (n : ℝ)| ≤ C_clk * Real.sqrt (N * Real.log N)
        (((@Finset.filter ℕ (fun n => ¬ Good n) (Classical.decPred _) (Finset.Ico X (2 * X))).card : ℕ) : ℝ) ≤
          (C_exc1 * N ^ (4 - K) + C_exc2 * N ^ ((3 / 2 : ℝ) - B * σ) * (Real.log N) ^ ((3 / 2 : ℝ))) * (X : ℝ)) := by
  intro μ c0 S10 U10
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmu_bd := decimal_stationary_rates_and_log_R_bounds.2.2.2.1
  rw [← decimal_mu_eq_log_ratio] at hmu_bd
  have hneg_mu_pos : 0 < -decMu := by unfold decMu; linarith
  have hneg_mu_lt : -decMu < (1 / 10 : ℝ) := by unfold decMu; linarith
  have ha_pos : 0 < -decMu - lam := by unfold decMu; linarith
  have hlam_lt_ln2 : lam < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hc0_pos : 0 < (-decMu - lam) / (2 * Real.log 2) := div_pos ha_pos (by positivity)
  have hc0_lt_half : (-decMu - lam) / (2 * Real.log 2) < 1 / 2 := by
    rw [div_lt_iff₀ (by positivity)]; linarith [Real.log_two_gt_d9]
  have hc0_lt1 : (-decMu - lam) / (2 * Real.log 2) < 1 := by linarith
  have hB_gt1 : 1 < B := by
    have hR_gt_half : (1 / 2 : ℝ) < (barrierRNum : ℝ) / (barrierRDen : ℝ) := by
      unfold barrierRNum barrierRDen; norm_num
    have h2s_gt : (1 / 2 : ℝ) < (2 : ℝ) ^ (-σ) := by
      have hexp1 : 1 ≤ Real.exp ((27 / 250 : ℝ) * lam) := Real.one_le_exp (by positivity)
      have : (barrierRNum : ℝ) / (barrierRDen : ℝ) ≤
          Real.exp ((27 / 250 : ℝ) * lam) * ((barrierRNum : ℝ) / (barrierRDen : ℝ)) := by
        nlinarith [show (0 : ℝ) < (barrierRNum : ℝ) / (barrierRDen : ℝ) by linarith]
      linarith
    have hσ_lt1 : σ < 1 := by
      by_contra hge; push Not at hge
      have h1 : (2 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      rw [Real.rpow_neg_one, ← one_div] at h1; linarith
    have h32 : (3 / 2 : ℝ) < 3 / (2 * σ) := by
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  have hB_pos : 0 < B := by linarith
  let H_lam : ℝ := ((1 : ℝ) / 2) / (1 - Real.exp (-lam))
  have hH_pos : 0 < H_lam := div_pos (by norm_num) (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith)))
  let F : ℝ := max B (max 2 (64 * C_A ^ 2 * Real.log 2 / ((-decMu - lam) ^ 2) + 4))
  have hBF : B ≤ F := le_max_left _ _
  have hF_ge2 : 2 ≤ F := le_trans (le_max_left _ _) (le_max_right _ _)
  have hF_ca : 64 * C_A ^ 2 * Real.log 2 / ((-decMu - lam) ^ 2) ≤ F :=
    le_trans (by linarith) (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨X1, hX1_16, hX1_pow⟩ := log_rpow_lt_self_of_large (by positivity : 0 ≤ F)
  let M_thresh : ℝ := max 16 (max (2 * H_lam + 4)
    (max (Real.exp ((4 * Real.log 2 + 2 * (-decMu - lam)) / ((-decMu - lam) / (2 * Real.log 2))))
      ((2 * H_lam + 2) ^ (2 : ℕ))))
  let X0 : ℝ := max X1 (max (Real.exp (max 4 (M_thresh ^ (1 / B) + M_thresh))) (Real.exp 16))
  have hX0_ge16 : 16 ≤ X0 := le_trans hX1_16 (le_max_left _ _)
  have hX_props : ∀ X : ℕ, X0 ≤ (X : ℝ) →
      let N : ℝ := Real.log (X : ℝ)
      16 ≤ N ∧ 1 ≤ Real.log N ∧ 2 * H_lam + 4 ≤ N ^ B ∧ N ^ B ≤ N ^ F ∧ N ^ F < (X : ℝ) / 2 ∧
      M_thresh ≤ N ^ B := by
    intro X hX N
    have hX_ge_e16 : Real.exp 16 ≤ (X : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
    have hN16 : 16 ≤ N := by
      have h := Real.log_le_log (Real.exp_pos 16) hX_ge_e16; rwa [Real.log_exp] at h
    have hlogN1 : 1 ≤ Real.log N := by
      have h := Real.log_le_log (Real.exp_pos 1) (le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) hN16)
      rwa [Real.log_exp] at h
    have hN_ge_M : max 4 (M_thresh ^ (1 / B) + M_thresh) ≤ N := by
      have h1 : Real.exp (max 4 (M_thresh ^ (1 / B) + M_thresh)) ≤ (X : ℝ) :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
      have h2 := Real.log_le_log (Real.exp_pos _) h1; rwa [Real.log_exp] at h2
    have hM_pos : 0 < M_thresh := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have hM_le_NB : M_thresh ≤ N ^ B := by
      have h1 : M_thresh ^ (1 / B) ≤ N := by
        have : M_thresh ^ (1 / B) + M_thresh ≤ N := le_trans (le_max_right _ _) hN_ge_M; linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 hB_pos.le
      rwa [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hB_pos.ne', Real.rpow_one] at h2
    have h2H_NB : 2 * H_lam + 4 ≤ N ^ B :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM_le_NB
    have hNB_NF : N ^ B ≤ N ^ F := Real.rpow_le_rpow_of_exponent_le (by linarith) hBF
    have hNF_X : N ^ F < (X : ℝ) / 2 := hX1_pow (X : ℝ) (le_trans (le_max_left _ _) hX)
    exact ⟨hN16, hlogN1, h2H_NB, hNB_NF, hNF_X, hM_le_NB⟩
  have hPart1 : ∀ (X : ℕ), X0 ≤ (X : ℝ) →
      let N : ℝ := Real.log (X : ℝ)
      ∀ (m : ℕ), N ^ F ≤ (m : ℝ) →
        let ℓ : ℕ := Nat.log 2 m
        (∀ i ≤ ℓ, |decS10 m i - decMu * (i : ℝ)| ≤ C_A * Real.sqrt ((ℓ : ℝ) * Real.log N)) →
        ∃ i_star : ℕ, 1 ≤ i_star ∧ i_star ≤ ℓ ∧
          (∀ i < i_star, decU10 lam m i_star < decU10 lam m i) ∧
          (∀ i ≤ ℓ, decU10 lam m i_star ≤ decU10 lam m i) ∧
          Real.log ((T10^[i_star] m : ℕ) : ℝ) ≤ (1 - (-decMu - lam) / (2 * Real.log 2)) * Real.log (m : ℝ) := by
    intro X hX N m hmNF ℓ hdev
    obtain ⟨hN16, hlogN1, _, hNB_NF, _, hM_le_NB⟩ := hX_props X hX
    exact thm1c_step_minimizer hlam hCA ha_pos hF_ca (le_max_left _ _)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      hN16 hlogN1 hmNF (le_trans (hM_le_NB.trans hNB_NF) hmNF) hdev
  let C_E10 : ℝ := 1 + lam⁻¹ * Real.logb 2 9 * (1 + Real.log 4)
  have hCE10_pos : 0 < C_E10 := by
    have h1 : 0 ≤ Real.logb 2 9 := Real.logb_nonneg (by norm_num) (by norm_num)
    have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ lam⁻¹ * Real.logb 2 9 * (1 + Real.log 4) :=
      mul_nonneg (mul_nonneg (inv_nonneg.mpr hlam.le) h1) (by linarith)
    dsimp only [C_E10]; linarith
  let C_sum : ℝ := C_A * (Real.sqrt (2 / Real.log 2) / (1 - Real.sqrt (1 - (-decMu - lam) / (2 * Real.log 2))))
  have hCsum_pos : 0 < C_sum := by
    have hsq : Real.sqrt (1 - (-decMu - lam) / (2 * Real.log 2)) < Real.sqrt 1 :=
      Real.sqrt_lt_sqrt (by linarith) (by linarith)
    rw [Real.sqrt_one] at hsq
    exact mul_pos hCA (div_pos (Real.sqrt_pos.mpr (div_pos (by norm_num) hln2_pos)) (by linarith))
  let C_tail : ℝ := lam⁻¹ * (F + 2) * (Real.log 9 + 2)
  have hCtail_pos : 0 < C_tail :=
    mul_pos (mul_pos (inv_pos.mpr hlam) (by linarith)) (by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 9)])
  let C_W : ℝ := (C_sum + C_tail + Real.log 4 + 2) * (1 + 1 / (-decMu)) + 2
  have hCW_pos : 0 < C_W := by
    have h1 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have h2 : 0 < 1 + 1 / (-decMu) := by linarith [div_pos zero_lt_one hneg_mu_pos]
    have h3 : 0 < (C_sum + C_tail + Real.log 4 + 2) * (1 + 1 / (-decMu)) := mul_pos (by linarith) h2
    dsimp only [C_W]; linarith
  let C_box : ℝ := (2 * C_W + 3) ^ 3
  let C_exc1 : ℝ := 120 * (8 * H_lam + 4) * (2 * C_E10) ^ 3 * (2 / Real.log 2 + 1) + 1
  let C_exc2 : ℝ := 60 * 100 * (8 * H_lam + 4) * C_box * ((2 : ℝ) ^ σ / (1 - (2 : ℝ) ^ (-σ))) + 1
  let C_traj : ℝ := C_sum + C_tail + lam⁻¹ * (F + 4) + 4
  let C_clk : ℝ := (C_traj + B + Real.log 4 + 2) / (-decMu) + 1
  have hCexc1_pos : 0 < C_exc1 := by
    have h1 : 0 ≤ 120 * (8 * H_lam + 4) * (2 * C_E10) ^ 3 * (2 / Real.log 2 + 1) :=
      mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) 3))
        (by linarith [div_pos (by norm_num : (0 : ℝ) < 2) hln2_pos])
    dsimp only [C_exc1]; linarith
  have hCexc2_pos : 0 < C_exc2 := by
    have h1m : 0 < 1 - (2 : ℝ) ^ (-σ) :=
      sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    have hterm : 0 ≤ 60 * 100 * (8 * H_lam + 4) * C_box * ((2 : ℝ) ^ σ / (1 - (2 : ℝ) ^ (-σ))) :=
      mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) 3))
        (div_nonneg (Real.rpow_pos_of_pos (by norm_num) σ).le h1m.le)
    dsimp only [C_exc2]; linarith
  have hCtraj_pos : 0 < C_traj := by
    have h1 : 0 ≤ lam⁻¹ * (F + 4) := mul_nonneg (inv_nonneg.mpr hlam.le) (by linarith)
    dsimp only [C_traj]; linarith
  have hCclk_pos : 0 < C_clk := by
    have h1 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    have h2 : 0 ≤ (C_traj + B + Real.log 4 + 2) / (-decMu) := div_nonneg (by linarith) hneg_mu_pos.le
    dsimp only [C_clk]; linarith
  refine ⟨F, C_exc1, C_exc2, C_traj, C_clk, X0, hBF, hCexc1_pos, hCexc2_pos, hCtraj_pos, hCclk_pos,
    hX0_ge16, hPart1, ?_⟩
  intro X hX N y Good
  classical
  obtain ⟨hN16, hlogN1, h2H_NB, hNB_NF, hNF_X, _⟩ := hX_props X hX
  have hX16 : 16 ≤ X := by exact_mod_cast le_trans hX0_ge16 hX
  have hstep_ex : ∀ m : ℕ, ∃ i_s : ℕ,
      (N ^ F ≤ (m : ℝ) ∧ decGoodWin C_A N m →
        1 ≤ i_s ∧ i_s ≤ Nat.log 2 m ∧
        (∀ i < i_s, decU10 lam m i_s < decU10 lam m i) ∧
        (∀ i ≤ Nat.log 2 m, decU10 lam m i_s ≤ decU10 lam m i) ∧
        Real.log ((T10^[i_s] m : ℕ) : ℝ) ≤ (1 - c0) * Real.log (m : ℝ)) ∧
      (¬ (N ^ F ≤ (m : ℝ) ∧ decGoodWin C_A N m) → i_s = 0) := fun m => by
    by_cases hcond : N ^ F ≤ (m : ℝ) ∧ decGoodWin C_A N m
    · obtain ⟨i_s, h1, h2, h3, h4, h5⟩ := hPart1 X hX m hcond.1 (fun i hi => (hcond.2.2 i hi).1)
      exact ⟨i_s, fun _ => ⟨h1, h2, h3, h4, h5⟩, fun hn => absurd hcond hn⟩
    · exact ⟨0, fun hc => absurd hc hcond, fun _ => rfl⟩
  choose stepI hstepI using hstep_ex
  let recChain : ℕ → ℕ → ℕ × ℕ := decRecChain stepI
  have hchain_zero : ∀ m, recChain m 0 = (m, 0) := fun _ => rfl
  have hchain_succ : ∀ m r, recChain m (r + 1) =
      (T10^[stepI (recChain m r).1] (recChain m r).1, (recChain m r).2 + stepI (recChain m r).1) := fun _ _ => rfl
  have hchain_T : ∀ n r : ℕ, (recChain n r).1 = T10^[(recChain n r).2] n := by
    intro n r
    induction r with
    | zero => rfl
    | succ r ih =>
      rw [hchain_succ]; dsimp only; rw [ih, add_comm, Function.iterate_add_apply]
  have hchain_rec : ∀ n r : ℕ, ∀ j < (recChain n r).2, decU10 lam n (recChain n r).2 ≤ decU10 lam n j := by
    intro n r
    induction r with
    | zero => intro j hj; exact absurd hj (Nat.not_lt_zero j)
    | succ r ih =>
      intro j hj
      rw [hchain_succ] at hj ⊢
      dsimp only at hj ⊢
      set m := (recChain n r).1; set t := (recChain n r).2; set i_s := stepI m
      have hmt : m = T10^[t] n := hchain_T n r
      by_cases hcond : N ^ F ≤ (m : ℝ) ∧ decGoodWin C_A N m
      · obtain ⟨hi1, _, histr, _, _⟩ := (hstepI m).1 hcond
        have hU_neg : decU10 lam m i_s < 0 := by
          have h := histr 0 (by omega); simpa [decU10, decS10, T10PrimeExp] using h
        rw [decU10_add lam n t i_s, ← hmt]
        by_cases hjt : j < t
        · linarith [ih j hjt]
        · have hjeq : j = t + (j - t) := by omega
          rw [hjeq, decU10_add lam n t (j - t), ← hmt]
          linarith [histr (j - t) (by omega)]
      · have hi0 : i_s = 0 := (hstepI m).2 hcond
        rw [hi0, add_zero] at hj ⊢
        exact ih j hj
  have hterm_ex : ∀ n ∈ Finset.Ico X (2 * X),
      ∃ s : ℕ, ¬ (N ^ F ≤ ((recChain n s).1 : ℝ) ∧ decGoodWin C_A N (recChain n s).1) := by
    intro n hn
    by_contra hall; push Not at hall
    have hc0_pos' : 0 < c0 := hc0_pos
    have hc0_lt1' : c0 < 1 := hc0_lt1
    have hlog_dec : ∀ r : ℕ, Real.log ((recChain n r).1 : ℝ) ≤ (1 - c0) ^ r * Real.log (n : ℝ) := by
      intro r
      induction r with
      | zero => simp [hchain_zero]
      | succ r ih =>
        have hstep := (hstepI (recChain n r).1).1 (hall r)
        rw [hchain_succ]; dsimp only
        calc Real.log ((T10^[stepI (recChain n r).1] (recChain n r).1 : ℕ) : ℝ)
            ≤ (1 - c0) * Real.log ((recChain n r).1 : ℝ) := hstep.2.2.2.2
          _ ≤ (1 - c0) * ((1 - c0) ^ r * Real.log (n : ℝ)) := mul_le_mul_of_nonneg_left ih (by linarith)
          _ = (1 - c0) ^ (r + 1) * Real.log (n : ℝ) := by rw [pow_succ']; ring
    have h1mc_le : 1 - c0 ≤ Real.exp (-c0) := by linarith [Real.add_one_le_exp (-c0)]
    obtain ⟨r, hr⟩ := exists_nat_gt ((Real.log (2 * (X : ℝ))) / c0)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by have := (Finset.mem_Ico.mp hn).1; exact_mod_cast (by omega : 0 < n)
    have hr_pos : 1 ≤ Real.log (n : ℝ) := by
      have hnX : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
      have : Real.log 16 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by linarith [le_trans hX0_ge16 hX])
      have : 1 ≤ Real.log 16 := by
        have := Real.log_le_log (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num : (2.7182818286 : ℝ) ≤ 16))
        rwa [Real.log_exp] at this
      linarith
    have hlog_lt : Real.log ((recChain n r).1 : ℝ) < 1 := by
      have h1 : (1 - c0) ^ r ≤ Real.exp (-(c0 * (r : ℝ))) := by
        calc (1 - c0) ^ r ≤ (Real.exp (-c0)) ^ r := pow_le_pow_left₀ (by linarith) h1mc_le r
          _ = Real.exp (-(c0 * (r : ℝ))) := by rw [← Real.exp_nat_mul]; congr 1; ring
      have h2 : Real.log (n : ℝ) < Real.exp (c0 * (r : ℝ)) := by
        have hln : Real.log (n : ℝ) ≤ Real.log (2 * (X : ℝ)) :=
          Real.log_le_log hn_pos (by exact_mod_cast (Finset.mem_Ico.mp hn).2.le)
        have hcr : Real.log (2 * (X : ℝ)) < c0 * (r : ℝ) := by
          rw [mul_comm c0 (r : ℝ)]; exact (div_lt_iff₀ hc0_pos').mp hr
        linarith [Real.add_one_le_exp (c0 * (r : ℝ))]
      have h3 : (1 - c0) ^ r * Real.log (n : ℝ) < 1 := by
        calc (1 - c0) ^ r * Real.log (n : ℝ)
            ≤ Real.exp (-(c0 * (r : ℝ))) * Real.log (n : ℝ) := mul_le_mul_of_nonneg_right h1 (by linarith)
          _ < Real.exp (-(c0 * (r : ℝ))) * Real.exp (c0 * (r : ℝ)) := mul_lt_mul_of_pos_left h2 (Real.exp_pos _)
          _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      exact (hlog_dec r).trans_lt h3
    have hge1 : 1 ≤ Real.log ((recChain n r).1 : ℝ) := by
      have h1 : Real.exp 1 ≤ ((recChain n r).1 : ℝ) :=
        (Real.exp_one_lt_d9.le.trans (by linarith [h2H_NB, hNB_NF])).trans (hall r).1
      have h2 := Real.log_le_log (Real.exp_pos 1) h1
      rwa [Real.log_exp] at h2
    linarith
  let Exc1 : Finset ℕ := @Finset.filter ℕ (fun n =>
    ∃ h : n ∈ Finset.Ico X (2 * X), let s := Nat.find (hterm_ex n h); N ^ F ≤ ((recChain n s).1 : ℝ))
    (Classical.decPred _) (Finset.Ico X (2 * X))
  let Exc2 : Finset ℕ := @Finset.filter ℕ (fun n =>
    ∃ h : n ∈ Finset.Ico X (2 * X), let s := Nat.find (hterm_ex n h);
      ((recChain n s).1 : ℝ) < N ^ F ∧
      ∃ u : ℕ, (u : ℝ) ≤ lam⁻¹ * Real.log (4 * N ^ F) ∧
        (∀ i < u, decU10 lam (recChain n s).1 u ≤ decU10 lam (recChain n s).1 i) ∧
        y < ((T10^[u] (recChain n s).1 : ℕ) : ℝ) ∧
        decExcRec lam (Nat.log 2 (T10^[u] (recChain n s).1)) (T10^[u] (recChain n s).1 : ℤ))
    (Classical.decPred _) (Finset.Ico X (2 * X))
  have hnot_good_sub : @Finset.filter ℕ (fun n => ¬ Good n) (Classical.decPred _) (Finset.Ico X (2 * X)) ⊆
      Exc1 ∪ Exc2 := by
    intro n hn
    simp only [Finset.mem_filter] at hn
    obtain ⟨hnI, hnotG⟩ := hn
    by_contra hnotU
    simp only [Finset.mem_union, Exc1, Exc2, Finset.mem_filter, not_or] at hnotU
    let s : ℕ := Nat.find (hterm_ex n hnI)
    have hs_prev : ∀ r < s, N ^ F ≤ ((recChain n r).1 : ℝ) ∧ decGoodWin C_A N (recChain n r).1 := fun r hr => by
      have h := Nat.find_min (hterm_ex n hnI) hr; push Not at h; exact h
    have hms_lt : ((recChain n s).1 : ℝ) < N ^ F := by
      by_contra hge; push Not at hge; exact hnotU.1 ⟨hnI, ⟨hnI, hge⟩⟩
    have hno_exc2 : ∀ u : ℕ, (u : ℝ) ≤ lam⁻¹ * Real.log (4 * N ^ F) →
        (∀ i < u, decU10 lam (recChain n s).1 u ≤ decU10 lam (recChain n s).1 i) →
        y < ((T10^[u] (recChain n s).1 : ℕ) : ℝ) →
        ¬ decExcRec lam (Nat.log 2 (T10^[u] (recChain n s).1)) (T10^[u] (recChain n s).1 : ℤ) :=
      fun u hu1 hu2 hu3 hu4 => hnotU.2 ⟨hnI, ⟨hnI, hms_lt, u, hu1, hu2, hu3, hu4⟩⟩
    exact hnotG (thm1c_not_good_sub hlam hlam_lt_ln2 hσ hB_gt1 hCA hBF hF_ge2 hSpec
      hX16 hN16 hlogN1 h2H_NB hNB_NF hNF_X stepI hstepI ha_pos hneg_mu_pos hneg_mu_lt
      hc0_pos hc0_lt1 hnI recChain hchain_zero hchain_succ hchain_T hchain_rec hs_prev hms_lt hno_exc2)
  have hExc1_card : (Exc1.card : ℝ) ≤ C_exc1 * N ^ (4 - K) * (X : ℝ) :=
    thm1c_exc1_card hlam hlam_lt_ln2 hσ hSpec hAzuma hX16 hN16 h2H_NB hNB_NF Exc1 fun n hn => by
      simp only [Exc1, Finset.mem_filter] at hn
      obtain ⟨hnI, _, hms_ge⟩ := hn
      let s := Nat.find (hterm_ex n hnI)
      exact ⟨hnI, (recChain n s).1, (recChain n s).2, hms_ge,
        fun hG => Nat.find_spec (hterm_ex n hnI) ⟨hms_ge, hG⟩, (hchain_T n s).symm, hchain_rec n s⟩
  have hExc2_card : (Exc2.card : ℝ) ≤ C_exc2 * N ^ ((3 / 2 : ℝ) - B * σ) * (Real.log N) ^ ((3 / 2 : ℝ)) * (X : ℝ) :=
    thm1c_exc2_card hlam hlam_lt_ln2 hσ hB_gt1 hCA hBF hF_ge2 hSpec hX16 hN16 hlogN1 h2H_NB hNB_NF hNF_X
      stepI hstepI hneg_mu_pos hneg_mu_lt hc0_pos hc0_lt1 recChain hchain_zero hchain_succ hchain_T hchain_rec
      Exc2 fun n hn => by
        simp only [Exc2, Finset.mem_filter] at hn
        obtain ⟨hnI, _, hms_lt, u, hu1, hu2, hu3, hu4⟩ := hn
        let s := Nat.find (hterm_ex n hnI)
        exact ⟨hnI, s, u, fun r hr => by have h := Nat.find_min (hterm_ex n hnI) hr; push Not at h; exact h,
          hms_lt, hu1, hu2, hu3, hu4⟩
  have htot : (((@Finset.filter ℕ (fun n => ¬ Good n) (Classical.decPred _) (Finset.Ico X (2 * X))).card : ℕ) : ℝ) ≤
      (Exc1.card : ℝ) + (Exc2.card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hnot_good_sub).trans (Finset.card_union_le _ _)
  linarith

end CollatzBarriers

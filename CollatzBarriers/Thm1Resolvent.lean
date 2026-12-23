/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers.Defs
public import CollatzBarriers.Thm1Transport
public import CollatzBarriers.Thm1TransportExt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1(a) Resolvent Test Vector and Theorem 1(b) Positive-Shell Specialization

Pure-kernel Lean 4 formalization of the resolvent spectral-contraction construction for Theorem 1(a) and positive-shell Theorem 1(b):

1. `resolvent_test_vector_of_spectral_contraction`: for the finite nonnegative residue transfer operator
   `M_t` on `Fin L` (`L ≥ 1`) and any `R > 0` satisfying `∃ j0 ≥ 1, ∀ q, (M_t^[j0] 1) q < R ^ j0`
   (the Gelfand spectral-radius criterion `ρ(M_t) < R`, valid even for reducible chains), the
   resolvent series `v q = ∑' j, R ^ (-j) * (M_t^[j] 1) q` converges absolutely, obeys
   `1 ≤ v q ≤ vmax`, and satisfies the exact resolvent inequality `M_t v q = R * (v q - 1) ≤ R * v q`.
2. `thm1a_resolvent_finite_scale_bound`: Theorem 1(a) finite-scale bound without any manual test vector `v`, under the
   affine hypotheses of `thm1a_end_to_end_finite_scale_bound` (including `b ∣ L` and nonzero multipliers coprime to `b`;
   claim C75 of `fidelity.json`), `0 < λ < log b`, `t, σ, R > 0`, the contraction of item 1 and `e^{t λ} R ≤ b^{-σ}`. It
   derives `v` from the resolvent series, invokes that theorem, and exports `L b^ℓ`-periodicity, matrix-moment decay
   `≤ C_M b^{-σ ℓ}`, affine record offsets and signed record-fiber bounds for integers `|m| ≥ 2 H_λ + 2`, and the
   uniform `K_{1a}` finite-scale exceptional bounds on both signed shells and positive shells (`C_{1a}` is constrained
   only to `C_{1a} > 0` in the compared signature; the separate large-threshold `Y ≥ 2 H_λ + 2` bound with explicit
   coefficient `C_{1a}` is exported by `thm1a_end_to_end_finite_scale_bound`).
3. `thm1b_positive_shell_conditional_transport`: Theorem 1(b) on positive shells (Definition 16 convention, for
   positive-only maps such as `T_3` and `T_10`), under the affine and contraction hypotheses of item 2, with positive
   smooth supports `suppS (u^α) ⊆ [u^α, u^{α^2}]` and positive harmonic shells `Finset.Ico X' (2 * X')` with
   `harmonicShellWeight X'` (no manual `v`).
4. `thm1b_signed_resolvent_conditional_transport`: signed-shell Theorem 1(b) under the same affine and contraction
   hypotheses, using the resolvent test vector (no manual `v`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace CollatzBarriers

/-! ## 1. Resolvent Test Vector `∑_{j ≥ 0} (M_t / R)^j 1` for Finite Nonnegative Transfer Operators -/

private lemma transferOp_nonneg (T : ℤ → ℤ) (b L : ℕ) (hL : 1 ≤ L) (a : ℤ → ℤ) (t : ℝ)
    {w : Fin L → ℝ} (hw : ∀ q : Fin L, 0 ≤ w q) (q : Fin L) :
    0 ≤ ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
      ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩ := by
  apply mul_nonneg (by positivity)
  exact Finset.sum_nonneg fun k _ => mul_nonneg (Real.rpow_nonneg (by positivity) t) (hw _)

private lemma transferOp_mono (T : ℤ → ℤ) (b L : ℕ) (hL : 1 ≤ L) (a : ℤ → ℤ) (t : ℝ)
    {w₁ w₂ : Fin L → ℝ} (hle : ∀ q : Fin L, w₁ q ≤ w₂ q) (q : Fin L) :
    ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
      ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        w₁ ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩ ≤
    ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
      ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        w₂ ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩ := by
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_of_nonneg_left (hle _) (Real.rpow_nonneg (by positivity) t)

private lemma transferOp_smul (T : ℤ → ℤ) (b L : ℕ) (hL : 1 ≤ L) (a : ℤ → ℤ) (t c : ℝ)
    (w : Fin L → ℝ) (q : Fin L) :
    ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
      ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        (c * w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩) =
    c * (((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
      ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩) := by
  have h1 : ∀ k : Fin b,
      ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        (c * w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩) =
      c * (((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩) := fun _ => by ring
  simp_rw [h1, ← Finset.mul_sum]
  ring

private lemma transferOp_tsum (T : ℤ → ℤ) (b L : ℕ) (hL : 1 ≤ L) (a : ℤ → ℤ) (t : ℝ)
    (f : ℕ → Fin L → ℝ) (hsum : ∀ q : Fin L, Summable (fun j => f j q)) (q : Fin L) :
    ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
      ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        (∑' j : ℕ, f j ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩) =
    ∑' j : ℕ, (((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
      ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        f j ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩) := by
  have hterm : ∀ k : Fin b,
      ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        (∑' j : ℕ, f j ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩) =
      ∑' j : ℕ, ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        f j ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩ := fun k =>
    (tsum_mul_left).symm
  have hsumm_k : ∀ k ∈ (Finset.univ : Finset (Fin b)),
      Summable (fun j => ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        f j ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩) := fun k _ =>
    (hsum _).mul_left _
  simp_rw [hterm]
  rw [← Summable.tsum_finsetSum hsumm_k, ← tsum_mul_left]

/-- **Resolvent test vector `v = ∑_{j ≥ 0} (M_t / R)^j 1` (Paper 4, Theorem 1(a)):**
For any residue-class affine transfer operator `M_t` on `Fin L` (`L ≥ 1`) and any `R > 0`
satisfying the Gelfand spectral-radius contraction `∃ j0 ≥ 1, ∀ q, (M_t^[j0] 1) q < R ^ j0`
(valid for arbitrary reducible or irreducible chains), the resolvent series
`v q := ∑' j : ℕ, R ^ (-(j : ℤ)) * (M_t^[j] 1) q` converges, satisfies `1 ≤ v q ≤ vmax`, and obeys
the exact identity `M_t v q = R * (v q - 1) ≤ R * v q` for every `q : Fin L`. -/
theorem resolvent_test_vector_of_spectral_contraction
    (T : ℤ → ℤ) (b L : ℕ) (hL : 1 ≤ L) (a : ℤ → ℤ) {t R : ℝ} (hR : 0 < R)
    (hContr :
      let M_t : (Fin L → ℝ) → (Fin L → ℝ) := fun w q =>
        ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
          ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
            w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
              Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩
      ∃ j0 : ℕ, 1 ≤ j0 ∧ ∀ q : Fin L, (M_t^[j0] (fun _ => (1 : ℝ))) q < R ^ j0) :
    let M_t : (Fin L → ℝ) → (Fin L → ℝ) := fun w q =>
      ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
        ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
          w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
            Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩
    let v : Fin L → ℝ := fun q => ∑' j : ℕ, (R ^ j)⁻¹ * (M_t^[j] (fun _ => (1 : ℝ))) q
    (∀ q : Fin L, Summable (fun j : ℕ => (R ^ j)⁻¹ * (M_t^[j] (fun _ => (1 : ℝ))) q)) ∧
    ∃ vmax : ℝ, 1 ≤ vmax ∧
      (∀ q : Fin L, 1 ≤ v q ∧ v q ≤ vmax) ∧
      (∀ q : Fin L, M_t v q = R * (v q - 1) ∧ M_t v q ≤ R * v q) := by
  intro M_t v
  obtain ⟨j0, hj0, hM_lt⟩ := hContr
  have : Nonempty (Fin L) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hL⟩⟩
  have : Nonempty (Fin j0) := ⟨⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one hj0⟩⟩
  let TR : (Fin L → ℝ) → (Fin L → ℝ) := fun w q => R⁻¹ * M_t w q
  have hTR_nonneg : ∀ {w : Fin L → ℝ}, (∀ q, 0 ≤ w q) → ∀ q, 0 ≤ TR w q := fun hw q =>
    mul_nonneg (inv_nonneg.mpr hR.le) (transferOp_nonneg T b L hL a t hw q)
  have hTR_mono : ∀ {w₁ w₂ : Fin L → ℝ}, (∀ q, w₁ q ≤ w₂ q) → ∀ q, TR w₁ q ≤ TR w₂ q :=
    fun hle q => mul_le_mul_of_nonneg_left (transferOp_mono T b L hL a t hle q) (inv_nonneg.mpr hR.le)
  have hTR_smul : ∀ (c : ℝ) (w : Fin L → ℝ) (q : Fin L), TR (fun q' => c * w q') q = c * TR w q := by
    intro c w q
    dsimp only [TR, M_t]
    rw [transferOp_smul T b L hL]
    ring
  have hTR_iter_eq : ∀ (j : ℕ) (w : Fin L → ℝ) (q : Fin L),
      (TR^[j] w) q = (R ^ j)⁻¹ * (M_t^[j] w) q := by
    intro j
    induction j with
    | zero => intro w q; simp
    | succ j ih =>
      intro w q
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfun : TR^[j] w = fun q' => (R ^ j)⁻¹ * (M_t^[j] w) q' := funext (ih w)
      rw [hfun, hTR_smul]
      dsimp only [TR]
      rw [pow_succ', mul_inv]
      ring
  have hTR_iter_nonneg : ∀ (j : ℕ) {w : Fin L → ℝ}, (∀ q, 0 ≤ w q) → ∀ q, 0 ≤ (TR^[j] w) q := by
    intro j
    induction j with
    | zero => intro w hw q; exact hw q
    | succ j ih =>
      intro w hw q
      rw [Function.iterate_succ_apply']
      exact hTR_nonneg (ih hw) q
  have hTR_iter_mono : ∀ (j : ℕ) {w₁ w₂ : Fin L → ℝ}, (∀ q, w₁ q ≤ w₂ q) →
      ∀ q, (TR^[j] w₁) q ≤ (TR^[j] w₂) q := by
    intro j
    induction j with
    | zero => intro w₁ w₂ hle q; exact hle q
    | succ j ih =>
      intro w₁ w₂ hle q
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact hTR_mono (ih hle) q
  have hTR_iter_smul : ∀ (j : ℕ) (c : ℝ) (w : Fin L → ℝ) (q : Fin L),
      (TR^[j] (fun q' => c * w q')) q = c * (TR^[j] w) q := by
    intro j
    induction j with
    | zero => intro c w q; simp
    | succ j ih =>
      intro c w q
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have hfun : TR^[j] (fun q' => c * w q') = fun q' => c * (TR^[j] w) q' := funext (ih c w)
      rw [hfun, hTR_smul]
  have hTR_j0_lt : ∀ q : Fin L, (TR^[j0] (fun _ => (1 : ℝ))) q < 1 := by
    intro q
    rw [hTR_iter_eq, inv_mul_lt_iff₀ (pow_pos hR j0), mul_one]
    exact hM_lt q
  let θ : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun q : Fin L => (TR^[j0] (fun _ => (1 : ℝ))) q)
  have hθ_nn : 0 ≤ θ := le_trans (hTR_iter_nonneg j0 (fun _ => zero_le_one) ⟨0, by omega⟩)
    (Finset.le_sup' (fun q : Fin L => (TR^[j0] (fun _ => (1 : ℝ))) q) (Finset.mem_univ _))
  have hθ_lt1 : θ < 1 := by
    dsimp only [θ]
    rw [Finset.sup'_lt_iff]
    intro q _
    exact hTR_j0_lt q
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  let K : ℝ := Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin j0 × Fin L => (TR^[p.1.val] (fun _ => (1 : ℝ))) p.2)
  have hK_ge1 : 1 ≤ K := by
    have h0 : (TR^[0] (fun _ => (1 : ℝ))) ⟨0, by omega⟩ = 1 := rfl
    rw [← h0]
    exact Finset.le_sup' (fun p : Fin j0 × Fin L => (TR^[p.1.val] (fun _ => (1 : ℝ))) p.2)
      (Finset.mem_univ (⟨0, by omega⟩, ⟨0, by omega⟩))
  have hK_pos : 0 < K := by linarith
  have hblock_le : ∀ (m r : ℕ), r < j0 → ∀ q : Fin L,
      (TR^[m * j0 + r] (fun _ => (1 : ℝ))) q ≤ K * θ ^ m := by
    intro m
    induction m with
    | zero =>
      intro r hr q
      simp only [zero_mul, zero_add, pow_zero, mul_one]
      exact Finset.le_sup' (fun p : Fin j0 × Fin L => (TR^[p.1.val] (fun _ => (1 : ℝ))) p.2)
        (Finset.mem_univ (⟨r, hr⟩, q))
    | succ m ih =>
      intro r hr q
      have hexp : (m + 1) * j0 + r = j0 + (m * j0 + r) := by ring
      rw [hexp, Function.iterate_add_apply]
      have h1 : (TR^[j0] (TR^[m * j0 + r] (fun _ => (1 : ℝ)))) q ≤
          (TR^[j0] (fun _ => (K * θ ^ m) * (1 : ℝ))) q := by
        apply hTR_iter_mono j0
        intro q'
        simpa only [mul_one] using ih r hr q'
      rw [hTR_iter_smul] at h1
      have hqθ : (TR^[j0] (fun _ => (1 : ℝ))) q ≤ θ :=
        Finset.le_sup' (fun q' : Fin L => (TR^[j0] (fun _ => (1 : ℝ))) q') (Finset.mem_univ q)
      calc (TR^[j0] (TR^[m * j0 + r] (fun _ => (1 : ℝ)))) q
          ≤ (K * θ ^ m) * (TR^[j0] (fun _ => (1 : ℝ))) q := h1
        _ ≤ (K * θ ^ m) * θ := mul_le_mul_of_nonneg_left hqθ (mul_nonneg hK_pos.le (pow_nonneg hθ_nn m))
        _ = K * θ ^ (m + 1) := by rw [pow_succ]; ring
  let vmax : ℝ := (j0 : ℝ) * K / (1 - θ)
  have hvmax_ge1 : 1 ≤ vmax := by
    dsimp only [vmax]
    rw [le_div_iff₀ h1mθ_pos]
    have hj0_r : (1 : ℝ) ≤ (j0 : ℝ) := by exact_mod_cast hj0
    nlinarith
  have hpart_le : ∀ (q : Fin L) (N : ℕ),
      ∑ j ∈ Finset.range N, (R ^ j)⁻¹ * (M_t^[j] (fun _ => (1 : ℝ))) q ≤ vmax := by
    intro q N
    have hterm_le : ∀ j : ℕ, (R ^ j)⁻¹ * (M_t^[j] (fun _ => (1 : ℝ))) q ≤ K * θ ^ (j / j0) := by
      intro j
      rw [← hTR_iter_eq]
      have hdiv : (j / j0) * j0 + (j % j0) = j := by
        rw [mul_comm]; exact Nat.div_add_mod j j0
      conv_lhs => rw [← hdiv]
      exact hblock_le (j / j0) (j % j0) (Nat.mod_lt j (by omega)) q
    have hsub : Finset.range N ⊆ Finset.range (N * j0) := by
      intro j hj
      rw [Finset.mem_range] at hj ⊢
      exact lt_of_lt_of_le hj (Nat.le_mul_of_pos_right N (by omega))
    have hnn : ∀ j : ℕ, 0 ≤ (R ^ j)⁻¹ * (M_t^[j] (fun _ => (1 : ℝ))) q := fun j => by
      rw [← hTR_iter_eq]; exact hTR_iter_nonneg j (fun _ => zero_le_one) q
    have hsum1 : ∑ j ∈ Finset.range N, (R ^ j)⁻¹ * (M_t^[j] (fun _ => (1 : ℝ))) q ≤
        ∑ j ∈ Finset.range (N * j0), K * θ ^ (j / j0) := by
      calc ∑ j ∈ Finset.range N, (R ^ j)⁻¹ * (M_t^[j] (fun _ => (1 : ℝ))) q
          ≤ ∑ j ∈ Finset.range (N * j0), (R ^ j)⁻¹ * (M_t^[j] (fun _ => (1 : ℝ))) q :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hnn j
        _ ≤ ∑ j ∈ Finset.range (N * j0), K * θ ^ (j / j0) :=
            Finset.sum_le_sum fun j _ => hterm_le j
    have hsum_blk : ∑ j ∈ Finset.range (N * j0), K * θ ^ (j / j0) =
        ((j0 : ℝ) * K) * ∑ m ∈ Finset.range N, θ ^ m := by
      have hbi : ∑ m ∈ Finset.range N, ∑ r ∈ Finset.range j0, K * θ ^ m =
          ∑ j ∈ Finset.range (N * j0), K * θ ^ (j / j0) := by
        rw [← Finset.sum_product']
        refine Finset.sum_bij (fun p _ => p.1 * j0 + p.2) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_range] at hp ⊢
          nlinarith
        · intro p₁ hp₁ p₂ hp₂ heq
          simp only [Finset.mem_product, Finset.mem_range] at hp₁ hp₂
          have hq1 : (p₁.1 * j0 + p₁.2) / j0 = p₁.1 := by
            rw [mul_comm p₁.1 j0, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp₁.2, add_zero]
          have hq2 : (p₂.1 * j0 + p₂.2) / j0 = p₂.1 := by
            rw [mul_comm p₂.1 j0, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp₂.2, add_zero]
          have hr1 : (p₁.1 * j0 + p₁.2) % j0 = p₁.2 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp₁.2]
          have hr2 : (p₂.1 * j0 + p₂.2) % j0 = p₂.2 := by
            rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hp₂.2]
          have hdiv_eq := congrArg (· / j0) heq
          have hmod_eq := congrArg (· % j0) heq
          ext <;> omega
        · intro j hj
          rw [Finset.mem_range] at hj
          refine ⟨(j / j0, j % j0), ?_, ?_⟩
          · simp only [Finset.mem_product, Finset.mem_range]
            exact ⟨Nat.div_lt_of_lt_mul (by rwa [mul_comm]), Nat.mod_lt j (by omega)⟩
          · rw [mul_comm]; exact Nat.div_add_mod j j0
        · intro p hp
          simp only [Finset.mem_product, Finset.mem_range] at hp
          congr 2
          rw [mul_comm p.1 j0, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp.2, add_zero]
      rw [← hbi]
      simp_rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    have hgeom : ∑ m ∈ Finset.range N, θ ^ m ≤ 1 / (1 - θ) := by
      rw [geom_sum_eq hθ_lt1.ne]
      have hnum : θ ^ N - 1 ≥ -1 := by linarith [pow_nonneg hθ_nn N]
      have hden : θ - 1 < 0 := by linarith
      rw [show (θ ^ N - 1) / (θ - 1) = (1 - θ ^ N) / (1 - θ) by field_simp [hden.ne, h1mθ_pos.ne']; ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hθ_nn N]) h1mθ_pos.le
    calc ∑ j ∈ Finset.range N, (R ^ j)⁻¹ * (M_t^[j] (fun _ => (1 : ℝ))) q
        ≤ ((j0 : ℝ) * K) * ∑ m ∈ Finset.range N, θ ^ m := hsum_blk ▸ hsum1
      _ ≤ ((j0 : ℝ) * K) * (1 / (1 - θ)) := mul_le_mul_of_nonneg_left hgeom (by positivity)
      _ = vmax := by dsimp only [vmax]; ring
  have hsum : ∀ q : Fin L, Summable (fun j : ℕ => (R ^ j)⁻¹ * (M_t^[j] (fun _ => (1 : ℝ))) q) := by
    intro q
    apply summable_of_sum_range_le (c := vmax)
    · intro j; rw [← hTR_iter_eq]; exact hTR_iter_nonneg j (fun _ => zero_le_one) q
    · exact hpart_le q
  refine ⟨hsum, vmax, hvmax_ge1, ?_, ?_⟩
  · intro q
    refine ⟨?_, (hsum q).tsum_le_of_sum_range_le (hpart_le q)⟩
    have h0 : (1 : ℝ) = (R ^ 0)⁻¹ * (M_t^[0] (fun _ => (1 : ℝ))) q := by simp
    rw [h0]
    exact (hsum q).le_tsum 0 fun j _ => by
      rw [← hTR_iter_eq]; exact hTR_iter_nonneg j (fun _ => zero_le_one) q
  · intro q
    have hMv_eq : M_t v q = R * (v q - 1) := by
      have h1 : M_t v q = ∑' j : ℕ, (R ^ j)⁻¹ * (M_t^[j + 1] (fun _ => (1 : ℝ))) q := by
        dsimp only [v, M_t]
        rw [transferOp_tsum T b L hL a t (fun j q' => (R ^ j)⁻¹ * (M_t^[j] (fun _ => (1 : ℝ))) q') hsum q]
        congr 1; ext j
        rw [transferOp_smul T b L hL]
        change (R ^ j)⁻¹ * M_t (M_t^[j] (fun _ => (1 : ℝ))) q = (R ^ j)⁻¹ * (M_t^[j + 1] (fun _ => (1 : ℝ))) q
        rw [Function.iterate_succ_apply']
      have h2 : ∑' j : ℕ, (R ^ j)⁻¹ * (M_t^[j + 1] (fun _ => (1 : ℝ))) q =
          R * ∑' j : ℕ, (R ^ (j + 1))⁻¹ * (M_t^[j + 1] (fun _ => (1 : ℝ))) q := by
        rw [← tsum_mul_left]
        congr 1; ext j
        rw [pow_succ', mul_inv]
        field_simp [hR.ne']
      have h3 : v q = 1 + ∑' j : ℕ, (R ^ (j + 1))⁻¹ * (M_t^[j + 1] (fun _ => (1 : ℝ))) q := by
        dsimp only [v]
        rw [(hsum q).tsum_eq_zero_add]
        simp
      rw [h1, h2, h3]
      ring
    exact ⟨hMv_eq, by linarith⟩

/-- **Theorem 1(a) Resolvent Finite-Scale Bound (no manual test vector `v`, Paper 4 Thm. 1(a)):**
For residue-class affine maps `T x = (a x * x + c x) / b` with `b ∣ L`, `L`-periodic `a`, `c`, and nonzero
multipliers `a x` coprime to `b` (all affine hypotheses of `thm1a_end_to_end_finite_scale_bound`; claim C75 of
`fidelity.json`), under the Gelfand spectral-radius contraction `∃ j0 ≥ 1, ∀ q, (M_t^[j0] 1) q < R ^ j0` (valid
even for reducible chains) of `(M_t w)(q) = (1/b) ∑_{k<b} (|a q|/b)^t w(T(q + k L) mod L)`, `0 < λ < log b`, `t, σ, R > 0` and `e^{t λ} R ≤ b^{-σ}`, constructs the positive test
vector via the resolvent series `v = ∑_{j ≥ 0} (M_t / R)^j 1` and exports `L b^ℓ`-periodicity, matrix-moment decay
`≤ C_M b^{-σ ℓ}`, affine record offsets and signed record-fiber bounds for integers `|m| ≥ 2 H_λ + 2` (`H_λ = (C/b) / (1 - e^{-λ})`), and the
uniform `K_{1a}` finite-scale exceptional bounds (`≤ K_{1a} (1 + log X)^r X Y^{-σ}` for all natural `X ≥ 1` and
real `Y ≥ 1`) on BOTH signed shells `[X, 2X) ∪ (-2X, -X]` and positive shells `[X, 2X)` (`C_{1a}` is constrained
only to `C_{1a} > 0` in this compared signature; the separate large-threshold `Y ≥ 2 H_λ + 2` bound with explicit
coefficient `C_{1a}` is exported by the manual-vector theorem `thm1a_end_to_end_finite_scale_bound`). -/
theorem thm1a_resolvent_finite_scale_bound
    (T : ℤ → ℤ) (b L : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) (hbL : b ∣ L)
    (a c : ℤ → ℤ) (ha_ne : ∀ x : ℤ, a x ≠ 0) (ha_cop : ∀ x : ℤ, Nat.gcd (a x).natAbs b = 1)
    (ha_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y)
    (hc_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y)
    (hT_aff : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x)
    {C : ℝ} (hC : 0 ≤ C) (hc_bd : ∀ x : ℤ, |(c x : ℝ)| ≤ C)
    (r : ℕ) (P : Fin r → ℕ) (hP : ∀ s : Fin r, 2 ≤ P s) (Amax : ℕ) (hAmax : 2 ≤ Amax)
    (ha_bd : ∀ x : ℤ, (a x).natAbs ≤ Amax)
    (ha_supp : ∀ x : ℤ, ∃ e : Fin r → ℕ, (a x).natAbs = ∏ s : Fin r, (P s) ^ (e s))
    {lam t σ R : ℝ} (hlam : 0 < lam) (hlam_lt : lam < Real.log (b : ℝ))
    (ht : 0 < t) (hσ : 0 < σ) (hR : 0 < R)
    (hContr :
      let M_t : (Fin L → ℝ) → (Fin L → ℝ) := fun w q =>
        ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
          ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
            w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
              Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩
      ∃ j0 : ℕ, 1 ≤ j0 ∧ ∀ q : Fin L, (M_t^[j0] (fun _ => (1 : ℝ))) q < R ^ j0)
    (hSpec : Real.exp (t * lam) * R ≤ (b : ℝ) ^ (-σ)) :
    let H_lam : ℝ := (C / (b : ℝ)) / (1 - Real.exp (-lam))
    let S : ℤ → ℕ → ℝ := fun n j => ∑ i ∈ Finset.range j, Real.log (|(a (T^[i] n) : ℝ)| / (b : ℝ))
    let U : ℤ → ℕ → ℝ := fun n j => S n j + lam * (j : ℝ)
    let isRec : ℤ → ℕ → Prop := fun n j => ∀ i < j, U n j ≤ U n i
    let D : ℤ → ℕ → ℤ := fun n j => ∏ i ∈ Finset.range j, a (T^[i] n)
    ∃ (C_M C_1a K_1a : ℝ), 1 ≤ C_M ∧ 0 < C_1a ∧ 0 < K_1a ∧
      (∀ ℓ : ℕ,
        (∀ m1 m2 : ℤ, m1 % ((L * b ^ ℓ : ℕ) : ℤ) = m2 % ((L * b ^ ℓ : ℕ) : ℤ) → ∀ i ≤ ℓ, U m1 i = U m2 i) ∧
        ((1 : ℝ) / ((L * b ^ ℓ : ℕ) : ℝ)) * ∑ x : Fin (L * b ^ ℓ), Real.exp (t * U (x.val : ℤ) ℓ) ≤
          C_M * (b : ℝ) ^ (-σ * (ℓ : ℝ))) ∧
      (∀ (X : ℕ), 1 ≤ X → ∀ (m : ℤ), 2 * H_lam + 2 ≤ (|m| : ℝ) →
        let Shell : Finset ℤ := Finset.Ico (X : ℤ) (2 * (X : ℤ)) ∪ Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))
        let E_X : ℕ := ⌊lam⁻¹ * Real.log (4 * (X : ℝ)) * Real.logb 2 (Amax : ℝ)⌋₊
        (∀ n ∈ Shell, ∀ j : ℕ, isRec n j → T^[j] n = m →
          |(m : ℝ) - (n : ℝ) * ((D n j : ℝ) / (b : ℝ) ^ j)| ≤ H_lam ∧
          (j : ℝ) ≤ lam⁻¹ * Real.log (4 * (X : ℝ) / (|m| : ℝ))) ∧
        (((@Finset.filter ℤ (fun n => ∃ j : ℕ, isRec n j ∧ T^[j] n = m) (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤
          12 * (8 * H_lam + 4) * ((E_X + 1 : ℕ) : ℝ) ^ r * (X : ℝ) / (|m| : ℝ)) ∧
      (∀ (X : ℕ), 1 ≤ X → ∀ (Y : ℝ), 1 ≤ Y →
        let Shell : Finset ℤ := Finset.Ico (X : ℤ) (2 * (X : ℤ)) ∪ Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))
        (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊) (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤
          K_1a * (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * Y ^ (-σ)) ∧
      (∀ (X : ℕ), 1 ≤ X → ∀ (Y : ℝ), 1 ≤ Y →
        (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊) (Classical.decPred _)
          (Finset.Ico (X : ℤ) (2 * (X : ℤ)))).card : ℕ) : ℝ) ≤
          K_1a * (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * Y ^ (-σ)) := by
  intro H_lam S U isRec D
  let M_t : (Fin L → ℝ) → (Fin L → ℝ) := fun w q =>
    ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
      ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩
  let v : Fin L → ℝ := fun q => ∑' j : ℕ, (R ^ j)⁻¹ * (M_t^[j] (fun _ => (1 : ℝ))) q
  obtain ⟨_, vmax, hvmax1, hv_bd, hMv_both⟩ :=
    resolvent_test_vector_of_spectral_contraction T b L hL a hR hContr
  have h1a := thm1a_end_to_end_finite_scale_bound T b L hb hL hbL a c ha_ne ha_cop ha_per hc_per
    hT_aff hC hc_bd r P hP Amax hAmax ha_bd ha_supp hlam hlam_lt ht hσ hR
    (by norm_num : (0 : ℝ) < 1) hvmax1 v hv_bd (fun q => (hMv_both q).2) hSpec
  let C_E : ℝ := 1 + lam⁻¹ * Real.logb 2 (Amax : ℝ) * (1 + Real.log 4)
  let C_1a : ℝ := 24 * (L : ℝ) * (vmax / 1) * (8 * H_lam + 4) * C_E ^ r * ((b : ℝ) ^ σ / (1 - (b : ℝ) ^ (-σ)))
  let K_1a : ℝ := max C_1a (2 * (2 * H_lam + 2) ^ σ)
  have hH_nn : 0 ≤ H_lam := div_nonneg (div_nonneg hC (by positivity))
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))).le
  have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hCE_pos : 0 < C_E := by
    have h1 : 0 ≤ Real.logb 2 (Amax : ℝ) := Real.logb_nonneg (by norm_num) (by exact_mod_cast (by omega : 1 ≤ Amax))
    have h2 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ lam⁻¹ * Real.logb 2 (Amax : ℝ) * (1 + Real.log 4) := by positivity
    dsimp only [C_E]; linarith
  have h1m_pos : 0 < 1 - (b : ℝ) ^ (-σ) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hb_gt1 (by linarith))
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  have hC1a_pos : 0 < C_1a := by
    dsimp only [C_1a]
    have hv1 : 0 < vmax / 1 := by linarith
    have h8H : 0 < 8 * H_lam + 4 := by linarith
    have hbp : 0 < (b : ℝ) ^ σ := Real.rpow_pos_of_pos (by linarith) σ
    positivity
  have hK1a_pos : 0 < K_1a := lt_of_lt_of_le hC1a_pos (le_max_left _ _)
  refine ⟨vmax, C_1a, K_1a, hvmax1, hC1a_pos, hK1a_pos, ?_, h1a.2.1, h1a.2.2.2, ?_⟩
  · intro ℓ
    have hℓ := h1a.1 ℓ
    simpa only [div_one] using hℓ
  · intro X hX Y hY
    have hsub : @Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊)
          (Classical.decPred _) (Finset.Ico (X : ℤ) (2 * (X : ℤ))) ⊆
        @Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊)
          (Classical.decPred _) (Finset.Ico (X : ℤ) (2 * (X : ℤ)) ∪ Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨Finset.mem_union_left _ hn.1, hn.2⟩
    exact le_trans (by exact_mod_cast Finset.card_le_card hsub) (h1a.2.2.2 X hX Y hY)

/-! ## 2. Theorem 1(b) Positive-Shell Specialization and Signed Resolvent Wrapper -/

private lemma pos_large_y_guard {α η y : ℝ} (hα : 1 < α) (hη : 0 < η)
    (hy_ge : max 3 ((2 * α / η) ^ (2 / η) + 1) ≤ y) :
    y ≤ (Real.exp (y ^ η)) ^ (1 / α) := by
  have hy3 : 3 ≤ y := le_trans (le_max_left _ _) hy_ge
  have hy_pos : 0 < y := by linarith
  have hα_pos : 0 < α := by linarith
  have hpow_ge : (2 * α / η) ≤ y ^ (η / 2) := by
    have h1 : (2 * α / η) ^ (2 / η) ≤ y := le_trans (by linarith [le_max_right (3 : ℝ) ((2 * α / η) ^ (2 / η) + 1)]) hy_ge
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by positivity : 0 ≤ η / 2)
    rwa [← Real.rpow_mul (by positivity), show (2 / η) * (η / 2) = 1 by field_simp [hη.ne'], Real.rpow_one] at h2
  have hlog_le : Real.log y ≤ y ^ η / α := by
    have hlog_half : Real.log y ≤ (2 / η) * y ^ (η / 2) := by
      have h1 : (η / 2) * Real.log y ≤ y ^ (η / 2) := by
        have h2 := Real.add_one_le_exp ((η / 2) * Real.log y)
        have hexp : Real.exp ((η / 2) * Real.log y) = y ^ (η / 2) := by
          rw [Real.rpow_def_of_pos hy_pos, mul_comm]
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / η)
      have hcancel : (2 / η) * ((η / 2) * Real.log y) = Real.log y := by field_simp [hη.ne']
      linarith
    have hprod : (2 / η) * y ^ (η / 2) ≤ (y ^ (η / 2) / α) * y ^ (η / 2) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hy_pos _).le
      rw [le_div_iff₀ hα_pos]; linarith [show (2 / η) * α = 2 * α / η by ring]
    have hsq : (y ^ (η / 2) / α) * y ^ (η / 2) = y ^ η / α := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hy_pos, show η / 2 + η / 2 = η by ring]
    linarith
  rw [← Real.exp_mul, mul_one_div]
  calc y = Real.exp (Real.log y) := (Real.exp_log hy_pos).symm
    _ ≤ Real.exp (y ^ η / α) := Real.exp_le_exp.mpr hlog_le

set_option maxHeartbeats 600000 in
/-- **Theorem 1(b) Positive-Shell Conditional Transport (Paper 4, Def. 16 & Thm. 1(b)):**
Positive-source specialization of Theorem 1(b) for positive-only maps (such as `T_3` and `T_10`, where positive
multipliers `a_i > 0` and nonnegative offsets `c_i ≥ 0` keep positive orbits positive). Assumes the affine and Gelfand
contraction hypotheses of `thm1a_resolvent_finite_scale_bound` (including `b ∣ L` and nonzero multipliers coprime to
`b`; no manual test vector `v`) and positive-shell `(T)` (no negative-shell assumptions), with positive smooth supports
`suppS (u^α) ⊆ [u^α, u^{α^2}]` and positive harmonic shells `Finset.Ico X' (2 * X')` with `harmonicShellWeight X'`
(claim C76 of `fidelity.json`) and exponent gaps `δ + r η ≤ σ`, `0 < δ ≤ η D`, and concludes the uniform fixed-height bound
`#{1 ≤ n ≤ ⌊X⌋ : staysAbove T ⌊Y⌋ ⌈C_dead log(2X)⌉₊ n} ≤ K_δ X Y^{-δ}` for all real `X, Y ≥ 1`. -/
theorem thm1b_positive_shell_conditional_transport
    (T : ℤ → ℤ) (b L : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) (hbL : b ∣ L)
    (a c : ℤ → ℤ) (ha_ne : ∀ x : ℤ, a x ≠ 0) (ha_cop : ∀ x : ℤ, Nat.gcd (a x).natAbs b = 1)
    (ha_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y)
    (hc_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y)
    (hT_aff : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x)
    {C : ℝ} (hC : 0 ≤ C) (hc_bd : ∀ x : ℤ, |(c x : ℝ)| ≤ C)
    (r : ℕ) (P : Fin r → ℕ) (hP : ∀ s : Fin r, 2 ≤ P s) (Amax : ℕ) (hAmax : 2 ≤ Amax)
    (ha_bd : ∀ x : ℤ, (a x).natAbs ≤ Amax)
    (ha_supp : ∀ x : ℤ, ∃ e : Fin r → ℕ, (a x).natAbs = ∏ s : Fin r, (P s) ^ (e s))
    {lam t σ R : ℝ} (hlam : 0 < lam) (hlam_lt : lam < Real.log (b : ℝ))
    (ht : 0 < t) (hσ : 0 < σ) (hR : 0 < R)
    (hContr :
      let M_t : (Fin L → ℝ) → (Fin L → ℝ) := fun w q =>
        ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
          ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
            w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
              Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩
      ∃ j0 : ℕ, 1 ≤ j0 ∧ ∀ q : Fin L, (M_t^[j0] (fun _ => (1 : ℝ))) q < R ^ j0)
    (hSpec : Real.exp (t * lam) * R ≤ (b : ℝ) ^ (-σ))
    {α D C_step C_TV C_late C_H C_w c_late δ η : ℝ}
    (hα : 1 < α) (hD : 0 < D) (hC_step : 0 < C_step) (hC_TV : 0 ≤ C_TV) (hC_late : 0 ≤ C_late)
    (hC_H : 1 ≤ C_H) (hC_w : 0 ≤ C_w) (hc_late : 0 < c_late) (hδ : 0 < δ) (hη : 0 < η)
    (hδ_gap : δ + (r : ℝ) * η ≤ σ) (hδD : δ ≤ η * D)
    (suppS : ℝ → Finset ℤ) (wS : ℝ → ℤ → ℝ) (hwS_nn : ∀ (z : ℝ) (n : ℤ), 0 ≤ wS z n)
    (hSuppS_pos : ∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), u ^ α ≤ (n : ℝ) ∧ (n : ℝ) ≤ u ^ (α ^ (2 : ℕ)))
    (hwS_bound : ∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), wS (u ^ α) n ≤ C_w / ((n : ℝ) * Real.log u))
    (hTV : ∀ v : ℝ, 2 ≤ v → ∀ E : Set (Option ℤ),
      pushforwardProb T ⌊v⌋ (suppS (v ^ (α ^ (2 : ℕ)))) (wS (v ^ (α ^ (2 : ℕ)))) E ≤
        pushforwardProb T ⌊v⌋ (suppS (v ^ α)) (wS (v ^ α)) E + C_TV * (Real.log v) ^ (-D))
    (hNarrowPos : ∀ X' : ℕ, 2 ≤ X' → ∀ E : Set (Option ℤ),
      let x : ℝ := (X' : ℝ) ^ (1 / α)
      pushforwardProb T ⌊x⌋ (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) (harmonicShellWeight X') E ≤
        C_H * pushforwardProb T ⌊x⌋ (suppS (x ^ α)) (wS (x ^ α)) E + C_TV * (Real.log x) ^ (-D))
    (hLateS : ∀ v : ℝ, 2 ≤ v → ∑ n ∈ suppS (v ^ (α ^ (2 : ℕ))),
      @ite ℝ (staysAbove T ⌊v⌋ ⌈C_step * Real.log v⌉₊ n) (Classical.propDecidable _)
        (wS (v ^ (α ^ (2 : ℕ))) n) 0 ≤ C_late * v ^ (-c_late))
    (hLateHPos : ∀ X' : ℕ, 2 ≤ X' →
      let x : ℝ := (X' : ℝ) ^ (1 / α)
      ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
        @ite ℝ (staysAbove T ⌊x⌋ ⌈C_step * Real.log x⌉₊ n) (Classical.propDecidable _)
          (harmonicShellWeight X' n) 0 ≤ C_late * x ^ (-c_late)) :
    let C_dead : ℝ := max 2 (α ^ (2 : ℕ)) * lam⁻¹ + (Real.log 2)⁻¹ + (C_step + α) / (α - 1)
    ∃ K_δ : ℝ, 0 < K_δ ∧ ∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y →
      (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊)
        (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋)).card : ℕ) : ℝ) ≤ K_δ * X * Y ^ (-δ) := by
  intro C_dead
  classical
  obtain ⟨_, _, K_1a, _, _, hK1a_pos, _, _, _, h1a_pos⟩ :=
    thm1a_resolvent_finite_scale_bound T b L hb hL hbL a c ha_ne ha_cop ha_per hc_per
      hT_aff hC hc_bd r P hP Amax hAmax ha_bd ha_supp hlam hlam_lt ht hσ hR hContr hSpec
  have hα_pos : 0 < α := by linarith
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C_fin : ℝ := max 2 (α ^ (2 : ℕ)) * lam⁻¹
  have hCfin_pos : 0 < C_fin := mul_pos (lt_of_lt_of_le (by norm_num) (le_max_left _ _)) (inv_pos.mpr hlam)
  let C_base : ℝ := max (K_1a * (2 : ℝ) ^ r)
    (C_w * ((α ^ (2 : ℕ) - α) / Real.log 2 + 3 * α) * K_1a * (1 + α ^ (2 : ℕ)) ^ r)
  have hCbase_nn : 0 ≤ C_base := le_trans (by positivity) (le_max_left _ _)
  let m_late : ℕ := ⌈δ / η⌉₊
  let K_late : ℝ := (m_late.factorial : ℝ) * (α / c_late) ^ m_late
  let rLate : ℝ := Real.exp (-(c_late * (α - 1) / α))
  let K_shell : ℝ := max C_base
    (2 * (C_H * (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - rLate)) +
      C_TV * α ^ D + C_late * K_late))
  let Y0 : ℝ := max 3 ((2 * α / η) ^ (2 / η) + 1)
  have hY0_ge3 : 3 ≤ Y0 := le_max_left _ _
  let K_δ : ℝ := max (2 * K_shell * (2 : ℝ) ^ δ) (Y0 ^ δ) + 1
  have hKδ_pos : 0 < K_δ := by
    have : 0 ≤ max (2 * K_shell * (2 : ℝ) ^ δ) (Y0 ^ δ) :=
      le_trans (by positivity) (le_max_right _ _)
    linarith
  refine ⟨K_δ, hKδ_pos, fun X Y hX1 hY1 => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by linarith
  by_cases hY_small : Y < Y0
  · have hcard_le : (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊)
          (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋)).card : ℕ) : ℝ) ≤ X := by
      have h1 : (@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊)
          (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋)).card ≤ (Finset.Icc (1 : ℤ) ⌊X⌋).card :=
        Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).1)
      have h2 : ((Finset.Icc (1 : ℤ) ⌊X⌋).card : ℝ) ≤ X := by
        rw [Int.card_Icc]
        have hfl_ge1 : (1 : ℤ) ≤ ⌊X⌋ := Int.le_floor.mpr (by exact_mod_cast hX1)
        have hto : ((⌊X⌋ + 1 - 1).toNat : ℝ) = (⌊X⌋ : ℝ) := by
          have h : ((⌊X⌋ + 1 - 1).toNat : ℤ) = ⌊X⌋ := by omega
          exact_mod_cast h
        rw [hto]
        exact Int.floor_le X
      exact le_trans (by exact_mod_cast h1) h2
    have hY0_pow : (1 : ℝ) ≤ Y0 ^ δ * Y ^ (-δ) := by
      rw [Real.rpow_neg hY_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hY_pos δ)]
      exact Real.rpow_le_rpow hY_pos.le hY_small.le hδ.le
    have hK_ge : Y0 ^ δ ≤ K_δ := by linarith [le_max_right (2 * K_shell * (2 : ℝ) ^ δ) (Y0 ^ δ)]
    calc (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊)
            (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋)).card : ℕ) : ℝ)
        ≤ X * 1 := by linarith
      _ ≤ X * (Y0 ^ δ * Y ^ (-δ)) := mul_le_mul_of_nonneg_left hY0_pow hX_pos.le
      _ = Y0 ^ δ * X * Y ^ (-δ) := by ring
      _ ≤ K_δ * X * Y ^ (-δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_ge hX_pos.le)
            (Real.rpow_pos_of_pos hY_pos (-δ)).le
  · push Not at hY_small
    let Y_int : ℤ := ⌊Y⌋
    let X_nat : ℕ := ⌊X⌋₊
    have hXnat_ge1 : 1 ≤ X_nat := Nat.le_floor (by simpa using hX1)
    have hXnat_leX : (X_nat : ℝ) ≤ X := Nat.floor_le hX_pos.le
    have hXnat_eq : (X_nat : ℤ) = ⌊X⌋ := Int.natCast_floor_eq_floor hX_pos.le
    have hYint_ge2 : (2 : ℝ) ≤ (Y_int : ℝ) := by
      have h1 : Y - 1 < (Y_int : ℝ) := Int.sub_one_lt_floor Y
      linarith [hY0_ge3]
    have hYint_ge1_z : 1 ≤ Y_int := by
      have : (1 : ℝ) ≤ (Y_int : ℝ) := by linarith
      exact_mod_cast this
    have hYint_ge1 : (1 : ℝ) ≤ (Y_int : ℝ) := by linarith
    have hYint_pos : (0 : ℝ) < (Y_int : ℝ) := by linarith
    have hY_le_2Yint : Y ≤ 2 * (Y_int : ℝ) := by
      have h1 : Y - 1 < (Y_int : ℝ) := Int.sub_one_lt_floor Y
      linarith
    have hYint_guard : (Y_int : ℝ) ≤ (Real.exp ((Y_int : ℝ) ^ η)) ^ (1 / α) := by
      by_cases hYint_big : Y0 ≤ (Y_int : ℝ)
      · exact pos_large_y_guard hα hη hYint_big
      · have hgt : Y0 - 1 ≤ (Y_int : ℝ) := by linarith [Int.sub_one_lt_floor Y]
        have hY_g := pos_large_y_guard hα hη hY_small
        have h1 : (Y_int : ℝ) ≤ (Real.exp ((Y_int : ℝ) ^ η)) ^ (1 / α) := by
          have hYint_ge_max : max 3 ((2 * α / η) ^ (2 / η) + 1) - 1 ≤ (Y_int : ℝ) := hgt
          have h3' : (2 : ℝ) ≤ (Y_int : ℝ) := hYint_ge2
          have hpow_ge : 2 * α / η ≤ (Y_int : ℝ) ^ (η / 2) := by
            have h1' : (2 * α / η) ^ (2 / η) ≤ (Y_int : ℝ) := by
              have : (2 * α / η) ^ (2 / η) + 1 ≤ Y0 := le_max_right _ _
              linarith
            have h2' := Real.rpow_le_rpow (by positivity) h1' (by positivity : 0 ≤ η / 2)
            rwa [← Real.rpow_mul (by positivity), show (2 / η) * (η / 2) = 1 by field_simp [hη.ne'], Real.rpow_one] at h2'
          have hlog_le : Real.log (Y_int : ℝ) ≤ (Y_int : ℝ) ^ η / α := by
            have hlog_half : Real.log (Y_int : ℝ) ≤ (2 / η) * (Y_int : ℝ) ^ (η / 2) := by
              have h1' : (η / 2) * Real.log (Y_int : ℝ) ≤ (Y_int : ℝ) ^ (η / 2) := by
                have h2' := Real.add_one_le_exp ((η / 2) * Real.log (Y_int : ℝ))
                have hexp : Real.exp ((η / 2) * Real.log (Y_int : ℝ)) = (Y_int : ℝ) ^ (η / 2) := by
                  rw [Real.rpow_def_of_pos hYint_pos, mul_comm]
                linarith
              have h2' := mul_le_mul_of_nonneg_left h1' (by positivity : 0 ≤ 2 / η)
              have hcancel : (2 / η) * ((η / 2) * Real.log (Y_int : ℝ)) = Real.log (Y_int : ℝ) := by field_simp [hη.ne']
              linarith
            have hprod : (2 / η) * (Y_int : ℝ) ^ (η / 2) ≤ ((Y_int : ℝ) ^ (η / 2) / α) * (Y_int : ℝ) ^ (η / 2) := by
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hYint_pos _).le
              rw [le_div_iff₀ hα_pos]; linarith [show (2 / η) * α = 2 * α / η by ring]
            have hsq : ((Y_int : ℝ) ^ (η / 2) / α) * (Y_int : ℝ) ^ (η / 2) = (Y_int : ℝ) ^ η / α := by
              rw [div_mul_eq_mul_div, ← Real.rpow_add hYint_pos, show η / 2 + η / 2 = η by ring]
            linarith
          rw [← Real.exp_mul, mul_one_div]
          calc (Y_int : ℝ) = Real.exp (Real.log (Y_int : ℝ)) := (Real.exp_log hYint_pos).symm
            _ ≤ Real.exp ((Y_int : ℝ) ^ η / α) := Real.exp_le_exp.mpr hlog_le
        exact h1
    let Z : ℝ := Real.exp ((Y_int : ℝ) ^ η)
    have hB_ge1 : (1 : ℝ) ≤ (Y_int : ℝ) ^ η := Real.one_le_rpow hYint_ge1 hη.le
    have hB_pos : (0 : ℝ) < (Y_int : ℝ) ^ η := by linarith
    have hZ_pos : 0 < Z := Real.exp_pos _
    have hlogZ : Real.log Z = (Y_int : ℝ) ^ η := Real.log_exp _
    have hZ_inv_pos : 0 < Z ^ (1 / α) := Real.rpow_pos_of_pos hZ_pos _
    have hZ_inv_ge2 : (2 : ℝ) ≤ Z ^ (1 / α) := le_trans hYint_ge2 hYint_guard
    have hY_pow_sig : (Y_int : ℝ) ^ ((r : ℝ) * η) * (Y_int : ℝ) ^ (-σ) ≤ (Y_int : ℝ) ^ (-δ) := by
      rw [← Real.rpow_add hYint_pos]
      exact Real.rpow_le_rpow_of_exponent_le hYint_ge1 (by linarith)
    -- Finite-range positive shell bound `hFinShell` from resolvent Theorem 1(a)
    have hFinShell : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ Z →
        (((@Finset.filter ℤ (staysAbove T Y_int ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊)
          (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
          C_base * (X' : ℝ) * (Y_int : ℝ) ^ (-δ) := by
      intro X' hX' hX'Z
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
      have hsub : @Finset.filter ℤ (staysAbove T Y_int ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊)
            (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) ⊆
          @Finset.filter ℤ (staysAbove T ⌊(Y_int : ℝ)⌋ ⌊lam⁻¹ * Real.log (4 * (X' : ℝ))⌋₊)
            (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) := by
        intro n hn
        simp only [Finset.mem_filter, Int.floor_intCast] at hn ⊢
        exact ⟨hn.1, fun j hj => hn.2 j (le_trans hj hdead)⟩
      have h1aX := h1a_pos X' hX' (Y_int : ℝ) hYint_ge1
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
              (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ)
          ≤ K_1a * (1 + Real.log (X' : ℝ)) ^ r * (X' : ℝ) * (Y_int : ℝ) ^ (-σ) :=
            le_trans (by exact_mod_cast Finset.card_le_card hsub) h1aX
        _ ≤ K_1a * ((2 : ℝ) ^ r * (Y_int : ℝ) ^ ((r : ℝ) * η)) * (X' : ℝ) * (Y_int : ℝ) ^ (-σ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_r hK1a_pos.le) hX'_pos.le)
              (by positivity)
        _ = (K_1a * (2 : ℝ) ^ r) * (X' : ℝ) * ((Y_int : ℝ) ^ ((r : ℝ) * η) * (Y_int : ℝ) ^ (-σ)) := by ring
        _ ≤ C_base * (X' : ℝ) * (Y_int : ℝ) ^ (-δ) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hX'_pos.le)
              hY_pow_sig (by positivity) (by positivity)
    -- Positive smooth-support base bound `hBaseS` on `suppS (u ^ α) ⊆ [u^α, u^{α^2}]`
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
          n ∈ Finset.Ico ((2 ^ k : ℕ) : ℤ) (2 * ((2 ^ k : ℕ) : ℤ)) := by
        intro n hn
        obtain ⟨hn_lo, hn_hi⟩ := hSuppS_pos u hu_gt1 n hn
        have hn_pos : (1 : ℝ) ≤ (n : ℝ) := le_trans (Real.one_le_rpow hu_gt1.le hα_pos.le) hn_lo
        have hn_z1 : (1 : ℤ) ≤ n := by exact_mod_cast hn_pos
        let k : ℕ := Nat.log 2 n.toNat
        have hnto_r : (n.toNat : ℝ) = (n : ℝ) := by
          have : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
          exact_mod_cast this
        have hk_lo : klo ≤ k := by
          apply Nat.log_mono_right
          have h1 : (⌊u ^ α⌋₊ : ℝ) ≤ u ^ α := Nat.floor_le (by positivity)
          exact_mod_cast (h1.trans (hnto_r ▸ hn_lo))
        have hk_hi : k ≤ khi := by
          apply Nat.log_mono_right
          exact Nat.le_floor (hnto_r.symm ▸ hn_hi)
        refine ⟨k, Finset.mem_Icc.mpr ⟨hk_lo, hk_hi⟩, ?_⟩
        have h2k_le : 2 ^ k ≤ n.toNat := Nat.pow_log_le_self 2 (by omega)
        have hlt2k : n.toNat < 2 * 2 ^ k := by
          rw [← pow_succ']; exact Nat.lt_pow_succ_log_self (by decide) n.toNat
        rw [Finset.mem_Ico]; omega
      let BadS : Finset ℤ := @Finset.filter ℤ (staysAbove T Y_int ⌈C_fin * Real.log (2 * u)⌉₊)
        (Classical.decPred _) (suppS (u ^ α))
      have hsum_eq : ∑ n ∈ suppS (u ^ α),
          @ite ℝ (staysAbove T Y_int ⌈C_fin * Real.log (2 * u)⌉₊ n) (Classical.propDecidable _)
            (wS (u ^ α) n) 0 = ∑ n ∈ BadS, wS (u ^ α) n := by
        dsimp only [BadS]; rw [Finset.sum_filter]
      let sliceK : ℕ → Finset ℤ := fun k =>
        @Finset.filter ℤ (staysAbove T ⌊(Y_int : ℝ)⌋ ⌊lam⁻¹ * Real.log (4 * ((2 ^ k : ℕ) : ℝ))⌋₊)
          (Classical.decPred _) (Finset.Ico ((2 ^ k : ℕ) : ℤ) (2 * ((2 ^ k : ℕ) : ℤ)))
      have hsum_shells : ∑ n ∈ BadS, wS (u ^ α) n ≤
          ∑ k ∈ Finset.Icc klo khi, (C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u)) * ((sliceK k).card : ℝ) := by
        have hterm_le : ∀ n ∈ BadS, wS (u ^ α) n ≤
            ∑ k ∈ Finset.Icc klo khi,
              if n ∈ sliceK k then C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u) else 0 := by
          intro n hn
          simp only [BadS, Finset.mem_filter] at hn
          obtain ⟨hnS, hstay⟩ := hn
          obtain ⟨k, hkI, hnk⟩ := hshell_cov n hnS
          have h2k_le_n : ((2 ^ k : ℕ) : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (Finset.mem_Ico.mp hnk).1
          have h2k_le_u2 : ((2 ^ k : ℕ) : ℝ) ≤ u ^ (α ^ (2 : ℕ)) :=
            h2k_le_n.trans (hSuppS_pos u hu_gt1 n hnS).2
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
          have hw_le : wS (u ^ α) n ≤ C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u) := by
            calc wS (u ^ α) n ≤ C_w / ((n : ℝ) * Real.log u) := hwS_bound u hu_gt1 n hnS
              _ ≤ C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u) :=
                  div_le_div_of_nonneg_left hC_w (by positivity) (mul_le_mul_of_nonneg_right h2k_le_n hlogu_pos.le)
          have hsingle : (if n ∈ sliceK k then C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u) else 0) ≤
              ∑ k' ∈ Finset.Icc klo khi,
                if n ∈ sliceK k' then C_w / (((2 ^ k' : ℕ) : ℝ) * Real.log u) else 0 :=
            Finset.single_le_sum (f := fun k' => if n ∈ sliceK k' then C_w / (((2 ^ k' : ℕ) : ℝ) * Real.log u) else 0)
              (fun k' _ => by split_ifs <;> positivity) hkI
          simp only [hn_slice, ↓reduceIte] at hsingle
          exact hw_le.trans hsingle
        calc ∑ n ∈ BadS, wS (u ^ α) n
            ≤ ∑ n ∈ BadS, ∑ k ∈ Finset.Icc klo khi,
                if n ∈ sliceK k then C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u) else 0 :=
              Finset.sum_le_sum hterm_le
          _ = ∑ k ∈ Finset.Icc klo khi, ∑ n ∈ BadS,
                if n ∈ sliceK k then C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u) else 0 :=
              Finset.sum_comm
          _ ≤ ∑ k ∈ Finset.Icc klo khi,
                (C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u)) * ((sliceK k).card : ℝ) := by
              refine Finset.sum_le_sum fun k _ => ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
              exact mul_le_mul_of_nonneg_left
                (by exact_mod_cast Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2))
                (by positivity)
      have hterm_k : ∀ k ∈ Finset.Icc klo khi,
          (C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u)) * ((sliceK k).card : ℝ) ≤
            (C_w / Real.log u) * K_1a * (1 + α ^ (2 : ℕ)) ^ r * (Y_int : ℝ) ^ ((r : ℝ) * η) * (Y_int : ℝ) ^ (-σ) := by
        intro k hk
        have h2k_ge1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
        have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 ^ k)
        have h1aK := h1a_pos (2 ^ k) h2k_ge1 (Y_int : ℝ) hYint_ge1
        have h2k_le_u2 : ((2 ^ k : ℕ) : ℝ) ≤ u ^ (α ^ (2 : ℕ)) := by
          have hk_le : k ≤ khi := (Finset.mem_Icc.mp hk).2
          have h1 : 2 ^ k ≤ 2 ^ khi := Nat.pow_le_pow_right (by decide) hk_le
          have h2 : 2 ^ khi ≤ ⌊u ^ (α ^ (2 : ℕ))⌋₊ := Nat.pow_log_le_self 2 (by
            have h1le : (1 : ℝ) ≤ u ^ (α ^ (2 : ℕ)) := Real.one_le_rpow hu_gt1.le (by positivity)
            have hfl1 : 1 ≤ ⌊u ^ (α ^ (2 : ℕ))⌋₊ := Nat.le_floor (by simpa using h1le)
            omega)
          exact le_trans (by exact_mod_cast h1.trans h2) (Nat.floor_le (by positivity))
        have hlog2k : Real.log ((2 ^ k : ℕ) : ℝ) ≤ α ^ (2 : ℕ) * (Y_int : ℝ) ^ η := by
          have h1 := Real.log_le_log h2k_pos h2k_le_u2
          rw [Real.log_rpow hu_pos] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hlogu_le (by positivity))
        have h1p : 1 + Real.log ((2 ^ k : ℕ) : ℝ) ≤ (1 + α ^ (2 : ℕ)) * (Y_int : ℝ) ^ η := by
          nlinarith [hB_ge1]
        have hpow_r : (1 + Real.log ((2 ^ k : ℕ) : ℝ)) ^ r ≤
            (1 + α ^ (2 : ℕ)) ^ r * (Y_int : ℝ) ^ ((r : ℝ) * η) := by
          calc (1 + Real.log ((2 ^ k : ℕ) : ℝ)) ^ r
              ≤ ((1 + α ^ (2 : ℕ)) * (Y_int : ℝ) ^ η) ^ r :=
                pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast h2k_ge1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ))]) h1p r
            _ = (1 + α ^ (2 : ℕ)) ^ r * ((Y_int : ℝ) ^ η) ^ r := mul_pow _ _ _
            _ = (1 + α ^ (2 : ℕ)) ^ r * (Y_int : ℝ) ^ ((r : ℝ) * η) := by
                rw [← Real.rpow_natCast ((Y_int : ℝ) ^ η) r, ← Real.rpow_mul hYint_pos.le, mul_comm η (r : ℝ)]
        have hcancel : (C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u)) *
            (K_1a * (1 + Real.log ((2 ^ k : ℕ) : ℝ)) ^ r * ((2 ^ k : ℕ) : ℝ) * (Y_int : ℝ) ^ (-σ)) =
            (C_w / Real.log u) * K_1a * (1 + Real.log ((2 ^ k : ℕ) : ℝ)) ^ r * (Y_int : ℝ) ^ (-σ) := by
          field_simp [h2k_pos.ne', hlogu_pos.ne']
        calc (C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u)) * ((sliceK k).card : ℝ)
            ≤ (C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u)) *
                (K_1a * (1 + Real.log ((2 ^ k : ℕ) : ℝ)) ^ r * ((2 ^ k : ℕ) : ℝ) * (Y_int : ℝ) ^ (-σ)) :=
              mul_le_mul_of_nonneg_left h1aK (by positivity)
          _ = (C_w / Real.log u) * K_1a * (1 + Real.log ((2 ^ k : ℕ) : ℝ)) ^ r * (Y_int : ℝ) ^ (-σ) := hcancel
          _ ≤ (C_w / Real.log u) * K_1a * ((1 + α ^ (2 : ℕ)) ^ r * (Y_int : ℝ) ^ ((r : ℝ) * η)) * (Y_int : ℝ) ^ (-σ) := by
              have h0 : 0 ≤ (C_w / Real.log u) * K_1a := by positivity
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_r h0) (by positivity)
          _ = (C_w / Real.log u) * K_1a * (1 + α ^ (2 : ℕ)) ^ r * (Y_int : ℝ) ^ ((r : ℝ) * η) * (Y_int : ℝ) ^ (-σ) := by ring
      have hcard_Icc : ((Finset.Icc klo khi).card : ℝ) ≤
          ((α ^ (2 : ℕ) - α) / Real.log 2 + 3 * α) * Real.log u := by
        have hkhi_le : (khi : ℝ) ≤ α ^ (2 : ℕ) * Real.log u / Real.log 2 := by
          have h1 : 2 ^ khi ≤ ⌊u ^ (α ^ (2 : ℕ))⌋₊ := Nat.pow_log_le_self 2 (by
            have h1le : (1 : ℝ) ≤ u ^ (α ^ (2 : ℕ)) := Real.one_le_rpow hu_gt1.le (by positivity)
            have hfl1 : 1 ≤ ⌊u ^ (α ^ (2 : ℕ))⌋₊ := Nat.le_floor (by simpa using h1le)
            omega)
          have h2 : (2 : ℝ) ^ khi ≤ u ^ (α ^ (2 : ℕ)) := le_trans (by exact_mod_cast h1) (Nat.floor_le (by positivity))
          have h3 := Real.log_le_log (by positivity) h2
          rw [Real.log_pow, Real.log_rpow hu_pos] at h3
          rw [le_div_iff₀ hln2_pos]; linarith
        have hklo_ge : α * Real.log u / Real.log 2 - 2 ≤ (klo : ℝ) := by
          have h1 : (⌊u ^ α⌋₊ : ℝ) < (2 : ℝ) ^ (klo + 1) := by
            exact_mod_cast Nat.lt_pow_succ_log_self (by decide) ⌊u ^ α⌋₊
          have hu_a : (2 : ℝ) ≤ u ^ α := le_trans hu_gt2.le (by
            simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu_gt1.le hα.le)
          have h2 : u ^ α / 2 < (2 : ℝ) ^ (klo + 1) := by
            have := Nat.lt_floor_add_one (u ^ α)
            linarith
          have h3 := Real.log_lt_log (by positivity) h2
          rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hu_pos, Real.log_pow] at h3
          push_cast at h3
          have h4 : α * Real.log u - Real.log 2 < ((klo : ℝ) + 1) * Real.log 2 := h3
          rw [sub_le_iff_le_add, div_le_iff₀ hln2_pos]
          linarith
        have h3le : (3 : ℝ) ≤ 3 * α * Real.log u := by
          have : (1 : ℝ) / α < Real.log u := lt_of_le_of_lt (div_le_div_of_nonneg_right hB_ge1 hα_pos.le) hlogu_gt
          have : (1 : ℝ) < α * Real.log u := by rwa [div_lt_iff₀ hα_pos, mul_comm] at this
          linarith
        by_cases hle : klo ≤ khi
        · rw [Nat.card_Icc]
          have hsub : ((khi + 1 - klo : ℕ) : ℝ) = (khi : ℝ) - (klo : ℝ) + 1 := by
            have : khi + 1 - klo + klo = khi + 1 := by omega
            have hcast : ((khi + 1 - klo : ℕ) : ℝ) + (klo : ℝ) = (khi : ℝ) + 1 := by exact_mod_cast this
            linarith
          rw [hsub]
          have hdiff : (khi : ℝ) - (klo : ℝ) + 1 ≤ (α ^ (2 : ℕ) - α) * Real.log u / Real.log 2 + 3 := by
            have : (α ^ (2 : ℕ) - α) * Real.log u / Real.log 2 =
                α ^ (2 : ℕ) * Real.log u / Real.log 2 - α * Real.log u / Real.log 2 := by ring
            linarith
          have hring : ((α ^ (2 : ℕ) - α) / Real.log 2 + 3 * α) * Real.log u =
              (α ^ (2 : ℕ) - α) * Real.log u / Real.log 2 + 3 * α * Real.log u := by ring
          linarith
        · have hempty : Finset.Icc klo khi = ∅ := Finset.Icc_eq_empty hle
          rw [hempty, Finset.card_empty, Nat.cast_zero]
          have : 0 ≤ α ^ (2 : ℕ) - α := by nlinarith
          positivity
      calc ∑ n ∈ suppS (u ^ α),
            @ite ℝ (staysAbove T Y_int ⌈C_fin * Real.log (2 * u)⌉₊ n) (Classical.propDecidable _)
              (wS (u ^ α) n) 0
          = ∑ n ∈ BadS, wS (u ^ α) n := hsum_eq
        _ ≤ ∑ k ∈ Finset.Icc klo khi,
              (C_w / (((2 ^ k : ℕ) : ℝ) * Real.log u)) * ((sliceK k).card : ℝ) := hsum_shells
        _ ≤ ∑ _k ∈ Finset.Icc klo khi,
              (C_w / Real.log u) * K_1a * (1 + α ^ (2 : ℕ)) ^ r * (Y_int : ℝ) ^ ((r : ℝ) * η) * (Y_int : ℝ) ^ (-σ) :=
            Finset.sum_le_sum hterm_k
        _ = ((Finset.Icc klo khi).card : ℝ) *
              ((C_w / Real.log u) * K_1a * (1 + α ^ (2 : ℕ)) ^ r * (Y_int : ℝ) ^ ((r : ℝ) * η) * (Y_int : ℝ) ^ (-σ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (((α ^ (2 : ℕ) - α) / Real.log 2 + 3 * α) * Real.log u) *
              ((C_w / Real.log u) * K_1a * (1 + α ^ (2 : ℕ)) ^ r * (Y_int : ℝ) ^ ((r : ℝ) * η) * (Y_int : ℝ) ^ (-σ)) :=
            mul_le_mul_of_nonneg_right hcard_Icc (by positivity)
        _ = (C_w * ((α ^ (2 : ℕ) - α) / Real.log 2 + 3 * α) * K_1a * (1 + α ^ (2 : ℕ)) ^ r) *
              ((Y_int : ℝ) ^ ((r : ℝ) * η) * (Y_int : ℝ) ^ (-σ)) := by
            field_simp [hlogu_pos.ne']
        _ ≤ C_base * (Y_int : ℝ) ^ (-δ) :=
            mul_le_mul (le_max_right _ _) hY_pow_sig (by positivity) hCbase_nn
    -- Compose directly with `conditional_scale_tower_transfer` on positive shells!
    have hZ_inv_ge2' : ∀ v : ℝ, Z ^ (1 / α) ≤ v → 2 ≤ v := fun v hv => le_trans hZ_inv_ge2 hv
    have hX'_ge2 : ∀ X' : ℕ, Z < (X' : ℝ) → 2 ≤ X' := by
      intro X' hX'Z
      have h1 : (2 : ℝ) < (X' : ℝ) := lt_of_le_of_lt (by
        have h := Real.add_one_le_exp ((Y_int : ℝ) ^ η); linarith) hX'Z
      have : (2 : ℕ) < X' := by exact_mod_cast h1
      omega
    have htower := (conditional_scale_tower_transfer T hYint_ge1_z hα hD hC_step hC_TV hC_late hC_H
      hCfin_pos.le hCbase_nn hc_late hδ hη hδD hYint_guard suppS wS hwS_nn
      (fun v hv => hTV v (hZ_inv_ge2' v hv))
      (fun X' hX' => hNarrowPos X' (hX'_ge2 X' hX'))
      (fun v hv => hLateS v (hZ_inv_ge2' v hv))
      (fun X' hX' => hLateHPos X' (hX'_ge2 X' hX'))
      hFinShell hBaseS).2 X_nat hXnat_ge1
    have hdead_le : ⌈C_dead * Real.log (2 * (X_nat : ℝ))⌉₊ ≤ ⌈C_dead * Real.log (2 * X)⌉₊ := by
      have hCdead_pos : 0 < C_dead := by
        dsimp only [C_dead]
        have : 0 < (Real.log 2)⁻¹ := inv_pos.mpr hln2_pos
        have : 0 < (C_step + α) / (α - 1) := div_pos (by linarith) (by linarith)
        linarith
      exact Nat.ceil_mono (mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hCdead_pos.le)
    have hsub_dead : @Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊)
          (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋) ⊆
        @Finset.filter ℤ (staysAbove T Y_int ⌈C_dead * Real.log (2 * (X_nat : ℝ))⌉₊)
          (Classical.decPred _) (Finset.Icc (1 : ℤ) (X_nat : ℤ)) := by
      rw [hXnat_eq]
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, fun j hj => hn.2 j (le_trans hj hdead_le)⟩
    have hY_pow_conv : (Y_int : ℝ) ^ (-δ) ≤ (2 : ℝ) ^ δ * Y ^ (-δ) := by
      have h1 : Y ^ δ ≤ (2 * (Y_int : ℝ)) ^ δ := Real.rpow_le_rpow hY_pos.le hY_le_2Yint hδ.le
      rw [Real.mul_rpow (by norm_num) hYint_pos.le] at h1
      rw [Real.rpow_neg hYint_pos.le, Real.rpow_neg hY_pos.le, ← div_eq_mul_inv,
        inv_le_iff_one_le_mul₀ (Real.rpow_pos_of_pos hYint_pos δ), div_mul_eq_mul_div,
        one_le_div (Real.rpow_pos_of_pos hY_pos δ)]
      exact h1
    have hKshell_nn : 0 ≤ K_shell := le_trans hCbase_nn (le_max_left _ _)
    have hK_ge : 2 * K_shell * (2 : ℝ) ^ δ ≤ K_δ := by
      linarith [le_max_left (2 * K_shell * (2 : ℝ) ^ δ) (Y0 ^ δ)]
    calc (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊)
            (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋)).card : ℕ) : ℝ)
        ≤ (((@Finset.filter ℤ (staysAbove T Y_int ⌈C_dead * Real.log (2 * (X_nat : ℝ))⌉₊)
            (Classical.decPred _) (Finset.Icc (1 : ℤ) (X_nat : ℤ))).card : ℕ) : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub_dead
      _ ≤ 2 * K_shell * (X_nat : ℝ) * (Y_int : ℝ) ^ (-δ) := htower
      _ ≤ 2 * K_shell * X * ((2 : ℝ) ^ δ * Y ^ (-δ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hXnat_leX (by positivity)) hY_pow_conv (by positivity) (by positivity)
      _ = (2 * K_shell * (2 : ℝ) ^ δ) * X * Y ^ (-δ) := by ring
      _ ≤ K_δ * X * Y ^ (-δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK_ge hX_pos.le)
            (Real.rpow_pos_of_pos hY_pos (-δ)).le

/-- **Theorem 1(b) Signed-Shell Resolvent Conditional Transport (no manual `v`):**
Combines `resolvent_test_vector_of_spectral_contraction` with `thm1b_complete_conditional_transport`, keeping its affine
and signed `(T)` hypotheses, so signed-shell Theorem 1(b) also needs no manual test vector `v`. -/
theorem thm1b_signed_resolvent_conditional_transport
    (T : ℤ → ℤ) (b L : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) (hbL : b ∣ L)
    (a c : ℤ → ℤ) (ha_ne : ∀ x : ℤ, a x ≠ 0) (ha_cop : ∀ x : ℤ, Nat.gcd (a x).natAbs b = 1)
    (ha_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y)
    (hc_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y)
    (hT_aff : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x)
    {C : ℝ} (hC : 0 ≤ C) (hc_bd : ∀ x : ℤ, |(c x : ℝ)| ≤ C)
    (r : ℕ) (P : Fin r → ℕ) (hP : ∀ s : Fin r, 2 ≤ P s) (Amax : ℕ) (hAmax : 2 ≤ Amax)
    (ha_bd : ∀ x : ℤ, (a x).natAbs ≤ Amax)
    (ha_supp : ∀ x : ℤ, ∃ e : Fin r → ℕ, (a x).natAbs = ∏ s : Fin r, (P s) ^ (e s))
    {lam t σ R : ℝ} (hlam : 0 < lam) (hlam_lt : lam < Real.log (b : ℝ))
    (ht : 0 < t) (hσ : 0 < σ) (hR : 0 < R)
    (hContr :
      let M_t : (Fin L → ℝ) → (Fin L → ℝ) := fun w q =>
        ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
          ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
            w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
              Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩
      ∃ j0 : ℕ, 1 ≤ j0 ∧ ∀ q : Fin L, (M_t^[j0] (fun _ => (1 : ℝ))) q < R ^ j0)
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
  let M_t : (Fin L → ℝ) → (Fin L → ℝ) := fun w q =>
    ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
      ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
        w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
          Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩
  let v : Fin L → ℝ := fun q => ∑' j : ℕ, (R ^ j)⁻¹ * (M_t^[j] (fun _ => (1 : ℝ))) q
  obtain ⟨_, vmax, hvmax1, hv_bd, hMv_both⟩ :=
    resolvent_test_vector_of_spectral_contraction T b L hL a hR hContr
  exact thm1b_complete_conditional_transport T b L hb hL hbL a c ha_ne ha_cop ha_per hc_per
    hT_aff hC hc_bd r P hP Amax hAmax ha_bd ha_supp hlam hlam_lt ht hσ hR
    (by norm_num : (0 : ℝ) < 1) hvmax1 v hv_bd (fun q => (hMv_both q).2) hSpec
    hα hD hC_step hC_TV hC_late hC_H hC_w hc_late hδ hη hδ_gap hδD
    suppS wS hwS_nn hSuppS_range hwS_bound hTV hNarrowSigned hLateS hLateHSigned

end CollatzBarriers

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import CollatzBarriers.OriginalReductions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Group.Embedding
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Theorem 11 Cores: Complete Cap-24 Ceiling (`s ≥ 135/139`) & Decimal `93/80`

Pure-kernel Lean 4 formalization of the inverse-tree reserve cores of Paper 4,
Theorem 11 (*Inverse-Tree Height-Reserve Ceiling and Decimal First-Moment*):

1. `cap24_reserve_inequality_forces_zero_135_139`: scalar 25-row cap-24 height-reserve
   impossibility for all `s ≥ 135/139` via the exact 25-row contraction witness and diagonal
   `2^{-(s - 135/139) h / 4}` rescaling (combined with
   `cap24_shared_lift_projection_forces_zero_135_139` below to rule out positive shared-lift
   cap-24 certificates across the modulus family `Q = 3^k`, `k ≥ 1`).
2. `reserve_step_and_decimal_93_80`: exact classical reserve step identity,
   `3 · 2^{-7/4} < 9/10`, and exact decimal escape first-moment series `93/80`.
3. `cap24_shared_lift_projection_forces_zero_135_139`: all-`Q = 3^k` modulus-summing
   shared-lift projection onto the 25-row system.
4. `cap24_tree_count_from_row_inequalities`: classical inverse-tree cardinality bound
   and surplus exponent bump (for valuation cutoff `V ≤ 42` and `m_star ≤ S`) directly from
   height-0 lower bound and atomic row inequalities.
5. `unrestricted_operator_ceiling`: reserve-free transfer-operator ceiling
   `s ≤ 1 - 1 / (48 k 3^k)` on feasible exponents `s > 0` admitting an admissible weight table
   `W : Fin (3^k) → ℝ` (positive on unit residues mod `3^k`, zero on multiples of `3`, satisfying
   `W (x mod 3^k) ≤ unrestrictedOp k s W x` on all unit lifts mod `3^{k+1}`); the `s ≤ 0` case
   satisfies the scalar inequality directly without evaluating the series.
6. `decimal_escape_first_moment_ge_93_80`: decimal escaping-orbit truncated natural-excess first
   moment `≥ 93 / 80` directly from any escaping `T_10` orbit.

Generated and checked by AI systems.
-/

@[expose] public section

namespace CollatzBarriers

/-- Exact 25-row height-ceiling witness vector `u_h` (`h ∈ {0, ..., 24}`) at `s = 135 / 139`. -/
private def ceilingWitness (h : Fin 25) : ℕ :=
  match h.val with
  | 0 => 2489245248 | 1 => 2732141315 | 2 => 3156226213 | 3 => 4551601967 | 4 => 4880169976
  | 5 => 5356368171 | 6 => 6187787408 | 7 => 6511643008 | 8 => 6920463943 | 9 => 7443163808
  | 10 => 7721210423 | 11 => 8037786797 | 12 => 8377901860 | 13 => 8597110039 | 14 => 8828443573
  | 15 => 9052993516 | 16 => 9213356026 | 17 => 9373720131 | 18 => 9520525281 | 19 => 9631225012
  | 20 => 9733229485 | 21 => 9823489062 | 22 => 9893738773 | 23 => 9955393695 | _ => 10000000000

private def cap24FirstCap (h : Fin 25) : ℕ := max 1 ((34 - h.val) / 4)
private def cap24Scale : ℕ := 2 ^ 40
private def cap24PrefNum : ℕ := 1065294582659
private def cap24RatNum : ℕ := 560831714488

private def cap24RowSumNat (h : Fin 25) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | v, n + 1 =>
      cap24RatNum ^ v * cap24Scale ^ (cap24FirstCap h - v) * ceilingWitness (cap24NextH h v) +
        cap24RowSumNat h (v + 1) n

private theorem cap24RowSumNat_eq_sum (h : Fin 25) : ∀ (a n : ℕ),
    cap24RowSumNat h a n =
      ∑ v ∈ Finset.Ico a (a + n),
        cap24RatNum ^ v * cap24Scale ^ (cap24FirstCap h - v) * ceilingWitness (cap24NextH h v)
  | a, 0 => by simp [cap24RowSumNat]
  | a, n + 1 => by
      have hico : Finset.Ico a (a + (n + 1)) = insert a (Finset.Ico (a + 1) ((a + 1) + n)) := by
        ext v; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hnotmem : a ∉ Finset.Ico (a + 1) ((a + 1) + n) := by simp
      rw [cap24RowSumNat, hico, Finset.sum_insert hnotmem, cap24RowSumNat_eq_sum h (a + 1) n]

private theorem cap24_nat_certificate :
    cap24Scale ^ 139 ≤ cap24PrefNum ^ 139 * 3 ^ 4 ∧
    cap24Scale ^ 139 ≤ cap24RatNum ^ 139 * 2 ^ 135 ∧
    cap24RatNum < cap24Scale ∧
    (∀ h : Fin 25,
      cap24PrefNum *
        (cap24RowSumNat h (cap24FirstV h) (cap24FirstCap h - cap24FirstV h) *
          (cap24Scale - cap24RatNum) +
         cap24RatNum ^ (cap24FirstCap h) * cap24Scale * ceilingWitness ⟨24, by decide⟩) *
        10 ^ 7 ≤
      9999993 * ceilingWitness h *
        cap24Scale ^ (cap24FirstCap h + 1) * (cap24Scale - cap24RatNum)) := by
  decide +kernel

private theorem three_mul_two_pow_neg_seven_fourths_lt :
    (3 : ℝ) * (2 : ℝ) ^ (-(7 / 4 : ℝ)) < 9 / 10 := by
  have hnat : 3 ^ 4 * 10 ^ 4 < 9 ^ 4 * 2 ^ 7 := by decide
  have hpow : ((3 : ℝ) * (2 : ℝ) ^ (-(7 / 4 : ℝ))) ^ (4 : ℕ) < ((9 : ℝ) / 10) ^ (4 : ℕ) := by
    rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(7 / 4 : ℝ))) 4, ← Real.rpow_mul (by norm_num),
      show (-(7 / 4 : ℝ)) * ((4 : ℕ) : ℝ) = -(7 : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, div_pow, ← div_eq_mul_inv,
      div_lt_div_iff₀ (pow_pos (by norm_num) 7) (pow_pos (by norm_num) 4)]
    have hr : ((3 ^ 4 * 10 ^ 4 : ℕ) : ℝ) < ((9 ^ 4 * 2 ^ 7 : ℕ) : ℝ) := by exact_mod_cast hnat
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
    linarith
  exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow

/-- **Complete Cap-24 Height-Reserve Ceiling (`s ≥ 135 / 139`, Paper 4, Theorem 11):**
For EVERY real exponent `s ≥ 135 / 139` and EVERY nonnegative 25-vector `m : Fin 25 → ℝ`
obeying the summed cap-24 shared-lift transfer inequality (obtained by summing any modulus
`Q = 3^k` height-reserve certificate across unit residues modulo `3^k`), we necessarily have
`m h = 0` for all `h : Fin 25`. Thus no modulus `Q = 3^k` at reserve cap `H = 24` can certify
any exponent `s ≥ 135 / 139`. -/
theorem cap24_reserve_inequality_forces_zero_135_139 {s : ℝ} (hs : (135 : ℝ) / 139 ≤ s)
    (m : Fin 25 → ℝ) (hm_nn : ∀ h : Fin 25, 0 ≤ m h)
    (hm_le : ∀ h : Fin 25,
      m h ≤ ∑' k : ℕ,
        (3 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (-s * ((cap24FirstV h + k : ℕ) : ℝ)) *
          m (cap24NextH h (cap24FirstV h + k))) :
    ∀ h : Fin 25, m h = 0 := by
  let δ : ℝ := s - 135 / 139
  have hδ : 0 ≤ δ := sub_nonneg.mpr hs
  let m' : Fin 25 → ℝ := fun h => (2 : ℝ) ^ (-(δ * (h.val : ℝ) / 4)) * m h
  have hm'_nn : ∀ h : Fin 25, 0 ≤ m' h := fun h =>
    mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le (hm_nn h)
  have hw_pos : ∀ h : Fin 25, (0 : ℝ) < (ceilingWitness h : ℝ) := by
    intro h; fin_cases h <;> norm_num [ceilingWitness]
  have hsc_pos : (0 : ℝ) < (cap24Scale : ℝ) := by
    unfold cap24Scale; exact_mod_cast Nat.two_pow_pos 40
  have hpref_num_pos : (0 : ℝ) < (cap24PrefNum : ℝ) := by unfold cap24PrefNum; norm_num
  have hrat_num_pos : (0 : ℝ) < (cap24RatNum : ℝ) := by unfold cap24RatNum; norm_num
  have hpref_le : (3 : ℝ) ^ ((135 : ℝ) / 139 - 1) ≤ (cap24PrefNum : ℝ) / (cap24Scale : ℝ) := by
    have hpow : ((3 : ℝ) ^ (-(4 / 139 : ℝ))) ^ (139 : ℕ) ≤
        ((cap24PrefNum : ℝ) / (cap24Scale : ℝ)) ^ (139 : ℕ) := by
      rw [← Real.rpow_natCast _ 139, ← Real.rpow_mul (by norm_num),
        show (-(4 / 139 : ℝ)) * ((139 : ℕ) : ℝ) = -(4 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, div_pow, inv_eq_one_div,
        div_le_div_iff₀ (pow_pos (by norm_num) 4) (pow_pos hsc_pos 139)]
      have hr : ((cap24Scale ^ 139 : ℕ) : ℝ) ≤ ((cap24PrefNum ^ 139 * 3 ^ 4 : ℕ) : ℝ) := by
        exact_mod_cast cap24_nat_certificate.1
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
      linarith
    have hle := le_of_pow_le_pow_left₀ (by decide : 139 ≠ 0)
      (div_nonneg hpref_num_pos.le hsc_pos.le) hpow
    rwa [show ((135 : ℝ) / 139 - 1) = -(4 / 139 : ℝ) by norm_num]
  have hrat_le : (2 : ℝ) ^ (-(135 / 139 : ℝ)) ≤ (cap24RatNum : ℝ) / (cap24Scale : ℝ) := by
    have hpow : ((2 : ℝ) ^ (-(135 / 139 : ℝ))) ^ (139 : ℕ) ≤
        ((cap24RatNum : ℝ) / (cap24Scale : ℝ)) ^ (139 : ℕ) := by
      rw [← Real.rpow_natCast _ 139, ← Real.rpow_mul (by norm_num),
        show (-(135 / 139 : ℝ)) * ((139 : ℕ) : ℝ) = -(135 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), show (135 : ℝ) = ((135 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, div_pow, inv_eq_one_div,
        div_le_div_iff₀ (pow_pos (by norm_num) 135) (pow_pos hsc_pos 139)]
      have hr : ((cap24Scale ^ 139 : ℕ) : ℝ) ≤ ((cap24RatNum ^ 139 * 2 ^ 135 : ℕ) : ℝ) := by
        exact_mod_cast cap24_nat_certificate.2.1
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
      linarith
    exact le_of_pow_le_pow_left₀ (by decide : 139 ≠ 0)
      (div_nonneg hrat_num_pos.le hsc_pos.le) hpow
  let pref : ℝ := (cap24PrefNum : ℝ) / (cap24Scale : ℝ)
  let rat : ℝ := (cap24RatNum : ℝ) / (cap24Scale : ℝ)
  have hrat_pos : 0 < rat := div_pos hrat_num_pos hsc_pos
  have hrat_lt1 : rat < 1 := by
    dsimp [rat]; rw [div_lt_one hsc_pos]
    exact_mod_cast cap24_nat_certificate.2.2.1
  have hpref_pos : 0 < pref := div_pos hpref_num_pos hsc_pos
  obtain ⟨hstar, _, hstar_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin 25))
      (fun h => m' h / (ceilingWitness h : ℝ)) Finset.univ_nonempty
  let M : ℝ := m' hstar / (ceilingWitness hstar : ℝ)
  have hM_nn : 0 ≤ M := div_nonneg (hm'_nn hstar) (hw_pos hstar).le
  have hm'_le_Mw : ∀ h : Fin 25, m' h ≤ M * (ceilingWitness h : ℝ) := by
    intro h
    have h1 := hstar_max h (Finset.mem_univ h)
    exact (div_le_iff₀ (hw_pos h)).mp h1
  have hstep_contr : ∀ h : Fin 25,
      m' h ≤ M * ((9999993 : ℝ) / 10 ^ 7) * (ceilingWitness h : ℝ) := by
    intro h
    have hscale_pos : 0 < (2 : ℝ) ^ (-(δ * (h.val : ℝ) / 4)) := Real.rpow_pos_of_pos (by norm_num) _
    have hm'_bound : m' h ≤ ∑' k : ℕ,
        (2 : ℝ) ^ (-(δ * (h.val : ℝ) / 4)) *
          ((3 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (-s * ((cap24FirstV h + k : ℕ) : ℝ)) *
            m (cap24NextH h (cap24FirstV h + k))) := by
      rw [tsum_mul_left]
      exact mul_le_mul_of_nonneg_left (hm_le h) hscale_pos.le
    let f : ℕ → ℝ := fun k =>
      (2 : ℝ) ^ (-(δ * (h.val : ℝ) / 4)) *
        ((3 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (-s * ((cap24FirstV h + k : ℕ) : ℝ)) *
          m (cap24NextH h (cap24FirstV h + k)))
    let g : ℕ → ℝ := fun k =>
      M * pref * rat ^ (cap24FirstV h + k) * (ceilingWitness (cap24NextH h (cap24FirstV h + k)) : ℝ)
    have hfg : ∀ k : ℕ, f k ≤ g k := by
      intro k
      let v : ℕ := cap24FirstV h + k
      let h' : Fin 25 := cap24NextH h v
      have hv_ge : 7 ≤ h.val + 4 * v := by
        have hv1 : cap24FirstV h ≤ v := Nat.le_add_right _ _
        unfold cap24FirstV at hv1; omega
      have hh'_le : (h'.val : ℝ) - (h.val : ℝ) ≤ 4 * (v : ℝ) - 7 := by
        have hnat : h'.val ≤ h.val + 4 * v - 7 := Nat.min_le_right 24 _
        have hnat' : h'.val + 7 ≤ h.val + 4 * v := by omega
        have hr : (h'.val : ℝ) + 7 ≤ (h.val : ℝ) + 4 * (v : ℝ) := by exact_mod_cast hnat'
        linarith
      have hfactor_eq :
          (2 : ℝ) ^ (-(δ * (h.val : ℝ) / 4)) *
            ((3 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (-s * (v : ℝ)) * m h') =
          (3 : ℝ) ^ ((135 : ℝ) / 139 - 1) * ((2 : ℝ) ^ (-(135 / 139 : ℝ))) ^ v *
            ((3 : ℝ) ^ δ * (2 : ℝ) ^ (δ * (((h'.val : ℝ) - (h.val : ℝ)) / 4 - (v : ℝ)))) *
            m' h' := by
        have h3split : (3 : ℝ) ^ (s - 1) = (3 : ℝ) ^ ((135 : ℝ) / 139 - 1) * (3 : ℝ) ^ δ := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; dsimp [δ]; ring
        have h2v : ((2 : ℝ) ^ (-(135 / 139 : ℝ))) ^ v = (2 : ℝ) ^ (-(135 / 139 : ℝ) * (v : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        have h2comb :
            (2 : ℝ) ^ (-(δ * (h.val : ℝ) / 4)) * (2 : ℝ) ^ (-s * (v : ℝ)) =
            (2 : ℝ) ^ (-(135 / 139 : ℝ) * (v : ℝ)) *
              (2 : ℝ) ^ (δ * (((h'.val : ℝ) - (h.val : ℝ)) / 4 - (v : ℝ))) *
              (2 : ℝ) ^ (-(δ * (h'.val : ℝ) / 4)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
            ← Real.rpow_add (by norm_num)]
          congr 1; dsimp [δ]; ring
        dsimp [m']
        rw [h3split, h2v]
        calc (2 : ℝ) ^ (-(δ * (h.val : ℝ) / 4)) *
              ((3 : ℝ) ^ ((135 : ℝ) / 139 - 1) * (3 : ℝ) ^ δ * (2 : ℝ) ^ (-s * (v : ℝ)) * m h')
            = (3 : ℝ) ^ ((135 : ℝ) / 139 - 1) * (3 : ℝ) ^ δ *
              ((2 : ℝ) ^ (-(δ * (h.val : ℝ) / 4)) * (2 : ℝ) ^ (-s * (v : ℝ))) * m h' := by ring
          _ = (3 : ℝ) ^ ((135 : ℝ) / 139 - 1) * (3 : ℝ) ^ δ *
              ((2 : ℝ) ^ (-(135 / 139 : ℝ) * (v : ℝ)) *
                (2 : ℝ) ^ (δ * (((h'.val : ℝ) - (h.val : ℝ)) / 4 - (v : ℝ))) *
                (2 : ℝ) ^ (-(δ * (h'.val : ℝ) / 4))) * m h' := by rw [h2comb]
          _ = (3 : ℝ) ^ ((135 : ℝ) / 139 - 1) * (2 : ℝ) ^ (-(135 / 139 : ℝ) * (v : ℝ)) *
              ((3 : ℝ) ^ δ * (2 : ℝ) ^ (δ * (((h'.val : ℝ) - (h.val : ℝ)) / 4 - (v : ℝ)))) *
              ((2 : ℝ) ^ (-(δ * (h'.val : ℝ) / 4)) * m h') := by ring
      have hdecay_le1 :
          (3 : ℝ) ^ δ * (2 : ℝ) ^ (δ * (((h'.val : ℝ) - (h.val : ℝ)) / 4 - (v : ℝ))) ≤ 1 := by
        have hexp : δ * (((h'.val : ℝ) - (h.val : ℝ)) / 4 - (v : ℝ)) ≤ δ * (-(7 / 4 : ℝ)) := by
          have : ((h'.val : ℝ) - (h.val : ℝ)) / 4 - (v : ℝ) ≤ -(7 / 4 : ℝ) := by linarith
          exact mul_le_mul_of_nonneg_left this hδ
        have h2le : (2 : ℝ) ^ (δ * (((h'.val : ℝ) - (h.val : ℝ)) / 4 - (v : ℝ))) ≤
            (2 : ℝ) ^ (δ * (-(7 / 4 : ℝ))) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        have hprod_eq : (3 : ℝ) ^ δ * (2 : ℝ) ^ (δ * (-(7 / 4 : ℝ))) =
            ((3 : ℝ) * (2 : ℝ) ^ (-(7 / 4 : ℝ))) ^ δ := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _).le,
            ← Real.rpow_mul (by norm_num), mul_comm (-(7 / 4 : ℝ)) δ]
        have hbase_le1 : (3 : ℝ) * (2 : ℝ) ^ (-(7 / 4 : ℝ)) ≤ 1 :=
          le_trans three_mul_two_pow_neg_seven_fourths_lt.le (by norm_num)
        have hbase_pos : 0 < (3 : ℝ) * (2 : ℝ) ^ (-(7 / 4 : ℝ)) :=
          mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
        calc (3 : ℝ) ^ δ * (2 : ℝ) ^ (δ * (((h'.val : ℝ) - (h.val : ℝ)) / 4 - (v : ℝ)))
            ≤ (3 : ℝ) ^ δ * (2 : ℝ) ^ (δ * (-(7 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left h2le (Real.rpow_pos_of_pos (by norm_num) _).le
          _ = ((3 : ℝ) * (2 : ℝ) ^ (-(7 / 4 : ℝ))) ^ δ := hprod_eq
          _ ≤ ((3 : ℝ) * (2 : ℝ) ^ (-(7 / 4 : ℝ))) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le1 hδ
          _ = 1 := Real.rpow_zero _
      have hrat_pow : ((2 : ℝ) ^ (-(135 / 139 : ℝ))) ^ v ≤ rat ^ v :=
        pow_le_pow_left₀ (Real.rpow_pos_of_pos (by norm_num) _).le hrat_le v
      dsimp only [f, g]
      rw [hfactor_eq]
      calc (3 : ℝ) ^ ((135 : ℝ) / 139 - 1) * ((2 : ℝ) ^ (-(135 / 139 : ℝ))) ^ v *
            ((3 : ℝ) ^ δ * (2 : ℝ) ^ (δ * (((h'.val : ℝ) - (h.val : ℝ)) / 4 - (v : ℝ)))) * m' h'
          ≤ pref * rat ^ v * 1 * (M * (ceilingWitness h' : ℝ)) := by
            have h1 : (3 : ℝ) ^ ((135 : ℝ) / 139 - 1) * ((2 : ℝ) ^ (-(135 / 139 : ℝ))) ^ v ≤
                pref * rat ^ v :=
              mul_le_mul hpref_le hrat_pow
                (pow_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le _) hpref_pos.le
            have h2 : (3 : ℝ) ^ ((135 : ℝ) / 139 - 1) * ((2 : ℝ) ^ (-(135 / 139 : ℝ))) ^ v *
                ((3 : ℝ) ^ δ * (2 : ℝ) ^ (δ * (((h'.val : ℝ) - (h.val : ℝ)) / 4 - (v : ℝ)))) ≤
                pref * rat ^ v * 1 :=
              mul_le_mul h1 hdecay_le1
                (mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
                  (Real.rpow_pos_of_pos (by norm_num) _).le)
                (mul_nonneg hpref_pos.le (pow_nonneg hrat_pos.le _))
            exact mul_le_mul h2 (hm'_le_Mw h') (hm'_nn h')
              (mul_nonneg (mul_nonneg hpref_pos.le (pow_nonneg hrat_pos.le _)) (by norm_num))
        _ = M * pref * rat ^ v * (ceilingWitness h' : ℝ) := by ring
    have hw_ub : ∀ h' : Fin 25, (ceilingWitness h' : ℝ) ≤ (10 ^ 10 : ℝ) := by
      intro h'; fin_cases h' <;> norm_num [ceilingWitness]
    have hg_sum : Summable g := by
      have hdom : Summable (fun k : ℕ => (M * pref * rat ^ (cap24FirstV h) * (10 ^ 10 : ℝ)) * rat ^ k) :=
        (summable_geometric_of_lt_one hrat_pos.le hrat_lt1).mul_left _
      refine Summable.of_nonneg_of_le (fun k => by dsimp [g]; positivity) (fun k => ?_) hdom
      dsimp only [g]
      rw [pow_add]
      have hw := hw_ub (cap24NextH h (cap24FirstV h + k))
      have hcoeff : 0 ≤ M * pref * rat ^ (cap24FirstV h) * rat ^ k := by positivity
      calc M * pref * (rat ^ (cap24FirstV h) * rat ^ k) *
            (ceilingWitness (cap24NextH h (cap24FirstV h + k)) : ℝ)
          = (M * pref * rat ^ (cap24FirstV h) * rat ^ k) *
            (ceilingWitness (cap24NextH h (cap24FirstV h + k)) : ℝ) := by ring
        _ ≤ (M * pref * rat ^ (cap24FirstV h) * rat ^ k) * (10 ^ 10 : ℝ) :=
            mul_le_mul_of_nonneg_left hw hcoeff
        _ = (M * pref * rat ^ (cap24FirstV h) * (10 ^ 10 : ℝ)) * rat ^ k := by ring
    have hf_sum : Summable f :=
      Summable.of_nonneg_of_le
        (fun k => mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
          (mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
            (Real.rpow_pos_of_pos (by norm_num) _).le) (hm_nn _)))
        hfg hg_sum
    have htsum_le : ∑' k, f k ≤ ∑' k, g k := hf_sum.tsum_le_tsum hfg hg_sum
    let K : ℕ := cap24FirstCap h - cap24FirstV h
    have hfv_le_fc : cap24FirstV h ≤ cap24FirstCap h := by
      unfold cap24FirstV cap24FirstCap; omega
    have hsplit : ∑' k, g k = (∑ k ∈ Finset.range K, g k) + ∑' k, g (k + K) :=
      (hg_sum.sum_add_tsum_nat_add K).symm
    have htail : ∑' k, g (k + K) =
        M * pref * rat ^ (cap24FirstCap h) * (ceilingWitness ⟨24, by decide⟩ : ℝ) / (1 - rat) := by
      have hge_cap : ∀ k : ℕ, cap24NextH h (cap24FirstV h + (k + K)) = ⟨24, by decide⟩ := by
        intro k
        ext; dsimp only [cap24NextH]
        have hfc_eq : cap24FirstV h + K = cap24FirstCap h := by dsimp [K]; omega
        have hcap_ge : 24 ≤ h.val + 4 * (cap24FirstCap h) - 7 := by
          unfold cap24FirstCap; omega
        have : 24 ≤ h.val + 4 * (cap24FirstV h + (k + K)) - 7 := by omega
        exact Nat.min_eq_left this
      have hterm_eq : ∀ k : ℕ, g (k + K) =
          (M * pref * rat ^ (cap24FirstCap h) * (ceilingWitness ⟨24, by decide⟩ : ℝ)) * rat ^ k := by
        intro k
        dsimp only [g]
        rw [hge_cap k]
        have hexp : cap24FirstV h + (k + K) = cap24FirstCap h + k := by dsimp [K]; omega
        rw [hexp, pow_add]; ring
      simp_rw [hterm_eq]
      rw [tsum_mul_left, tsum_geometric_of_lt_one hrat_pos.le hrat_lt1, div_eq_mul_inv]
    have hfin_eq : ∑ k ∈ Finset.range K, g k =
        M * pref * ∑ v ∈ Finset.Ico (cap24FirstV h) (cap24FirstCap h),
          rat ^ v * (ceilingWitness (cap24NextH h v) : ℝ) := by
      rw [Finset.mul_sum]
      have hico : Finset.Ico (cap24FirstV h) (cap24FirstCap h) =
          (Finset.range K).map (addLeftEmbedding (cap24FirstV h)) := by
        ext v
        simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨v - cap24FirstV h, by dsimp [K]; omega, by omega⟩
        · rintro ⟨k, hk, rfl⟩; dsimp [K] at hk; omega
      rw [hico, Finset.sum_map]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [g]
      rw [addLeftEmbedding_apply]
      ring
    have hrow_ineq :
        pref * ((∑ v ∈ Finset.Ico (cap24FirstV h) (cap24FirstCap h),
            rat ^ v * (ceilingWitness (cap24NextH h v) : ℝ)) +
          rat ^ (cap24FirstCap h) * (ceilingWitness ⟨24, by decide⟩ : ℝ) / (1 - rat)) ≤
        ((9999993 : ℝ) / 10 ^ 7) * (ceilingWitness h : ℝ) := by
      have hnat_h :
          cap24PrefNum *
            ((∑ v ∈ Finset.Ico (cap24FirstV h) (cap24FirstCap h),
                cap24RatNum ^ v * cap24Scale ^ (cap24FirstCap h - v) *
                  ceilingWitness (cap24NextH h v)) *
              (cap24Scale - cap24RatNum) +
             cap24RatNum ^ (cap24FirstCap h) * cap24Scale * ceilingWitness ⟨24, by decide⟩) *
            10 ^ 7 ≤
          9999993 * ceilingWitness h *
            cap24Scale ^ (cap24FirstCap h + 1) * (cap24Scale - cap24RatNum) := by
        have hraw := cap24_nat_certificate.2.2.2 h
        rw [cap24RowSumNat_eq_sum h (cap24FirstV h) (cap24FirstCap h - cap24FirstV h),
          Nat.add_sub_of_le hfv_le_fc] at hraw
        exact hraw
      have hdiff_pos : (0 : ℝ) < ((cap24Scale - cap24RatNum : ℕ) : ℝ) := by
        have : 0 < cap24Scale - cap24RatNum := Nat.sub_pos_of_lt cap24_nat_certificate.2.2.1
        exact_mod_cast this
      have hdiff_eq : ((cap24Scale - cap24RatNum : ℕ) : ℝ) = (cap24Scale : ℝ) - (cap24RatNum : ℝ) :=
        Nat.cast_sub cap24_nat_certificate.2.2.1.le
      have hmul_pos : (0 : ℝ) <
          (10 ^ 7 : ℝ) * (cap24Scale : ℝ) ^ (cap24FirstCap h + 1) *
            ((cap24Scale : ℝ) - (cap24RatNum : ℝ)) := by
        rw [← hdiff_eq]
        exact mul_pos (mul_pos (by norm_num) (pow_pos hsc_pos _)) hdiff_pos
      apply le_of_mul_le_mul_right _ hmul_pos
      have hsum_clear :
          (∑ v ∈ Finset.Ico (cap24FirstV h) (cap24FirstCap h),
            rat ^ v * (ceilingWitness (cap24NextH h v) : ℝ)) *
          (cap24Scale : ℝ) ^ (cap24FirstCap h) =
          ∑ v ∈ Finset.Ico (cap24FirstV h) (cap24FirstCap h),
            (cap24RatNum : ℝ) ^ v * (cap24Scale : ℝ) ^ (cap24FirstCap h - v) *
              (ceilingWitness (cap24NextH h v) : ℝ) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro v hv
        have hv_lt : v ≤ cap24FirstCap h := (Finset.mem_Ico.mp hv).2.le
        have hsc_split : (cap24Scale : ℝ) ^ (cap24FirstCap h) =
            (cap24Scale : ℝ) ^ v * (cap24Scale : ℝ) ^ (cap24FirstCap h - v) := by
          rw [← pow_add, Nat.add_sub_of_le hv_lt]
        dsimp only [rat]
        rw [div_pow, hsc_split]
        field_simp [hsc_pos.ne']
      have hlhs_eq :
          pref * ((∑ v ∈ Finset.Ico (cap24FirstV h) (cap24FirstCap h),
              rat ^ v * (ceilingWitness (cap24NextH h v) : ℝ)) +
            rat ^ (cap24FirstCap h) * (ceilingWitness ⟨24, by decide⟩ : ℝ) / (1 - rat)) *
          ((10 ^ 7 : ℝ) * (cap24Scale : ℝ) ^ (cap24FirstCap h + 1) *
            ((cap24Scale : ℝ) - (cap24RatNum : ℝ))) =
          (cap24PrefNum : ℝ) *
            ((∑ v ∈ Finset.Ico (cap24FirstV h) (cap24FirstCap h),
                (cap24RatNum : ℝ) ^ v * (cap24Scale : ℝ) ^ (cap24FirstCap h - v) *
                  (ceilingWitness (cap24NextH h v) : ℝ)) *
              ((cap24Scale : ℝ) - (cap24RatNum : ℝ)) +
             (cap24RatNum : ℝ) ^ (cap24FirstCap h) * (cap24Scale : ℝ) *
               (ceilingWitness ⟨24, by decide⟩ : ℝ)) *
            (10 ^ 7 : ℝ) := by
        have h1m : 1 - rat = ((cap24Scale : ℝ) - (cap24RatNum : ℝ)) / (cap24Scale : ℝ) := by
          dsimp [rat]; field_simp [hsc_pos.ne']
        have hdiff_ne : (cap24Scale : ℝ) - (cap24RatNum : ℝ) ≠ 0 := by rw [← hdiff_eq]; exact hdiff_pos.ne'
        rw [← hsum_clear]
        dsimp only [pref, rat]
        rw [h1m, div_pow, pow_succ]
        field_simp [hsc_pos.ne', hdiff_ne]; ring
      have hrhs_eq :
          ((9999993 : ℝ) / 10 ^ 7) * (ceilingWitness h : ℝ) *
            ((10 ^ 7 : ℝ) * (cap24Scale : ℝ) ^ (cap24FirstCap h + 1) *
              ((cap24Scale : ℝ) - (cap24RatNum : ℝ))) =
          9999993 * (ceilingWitness h : ℝ) *
            (cap24Scale : ℝ) ^ (cap24FirstCap h + 1) * ((cap24Scale : ℝ) - (cap24RatNum : ℝ)) := by
        ring
      rw [hlhs_eq, hrhs_eq, ← hdiff_eq]
      have hr : ((cap24PrefNum *
          ((∑ v ∈ Finset.Ico (cap24FirstV h) (cap24FirstCap h),
              cap24RatNum ^ v * cap24Scale ^ (cap24FirstCap h - v) *
                ceilingWitness (cap24NextH h v)) *
            (cap24Scale - cap24RatNum) +
           cap24RatNum ^ (cap24FirstCap h) * cap24Scale * ceilingWitness ⟨24, by decide⟩) *
          10 ^ 7 : ℕ) : ℝ) ≤
        ((9999993 * ceilingWitness h *
          cap24Scale ^ (cap24FirstCap h + 1) * (cap24Scale - cap24RatNum) : ℕ) : ℝ) := by
        exact_mod_cast hnat_h
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat] at hr
      exact hr
    have hcombine : ∑' k, g k ≤ M * ((9999993 : ℝ) / 10 ^ 7) * (ceilingWitness h : ℝ) := by
      rw [hsplit, hfin_eq, htail]
      have hl : M * pref * (∑ v ∈ Finset.Ico (cap24FirstV h) (cap24FirstCap h),
          rat ^ v * (ceilingWitness (cap24NextH h v) : ℝ)) +
          M * pref * rat ^ (cap24FirstCap h) * (ceilingWitness ⟨24, by decide⟩ : ℝ) / (1 - rat) =
          M * (pref * ((∑ v ∈ Finset.Ico (cap24FirstV h) (cap24FirstCap h),
              rat ^ v * (ceilingWitness (cap24NextH h v) : ℝ)) +
            rat ^ (cap24FirstCap h) * (ceilingWitness ⟨24, by decide⟩ : ℝ) / (1 - rat))) := by ring
      rw [hl, mul_assoc]
      exact mul_le_mul_of_nonneg_left hrow_ineq hM_nn
    exact hm'_bound.trans (htsum_le.trans hcombine)
  have hM_zero : M = 0 := by
    have hstar_ineq := hstep_contr hstar
    have hstar_eq : m' hstar = M * (ceilingWitness hstar : ℝ) :=
      (div_eq_iff (hw_pos hstar).ne').mp rfl
    rw [hstar_eq] at hstar_ineq
    have hw_s := hw_pos hstar
    nlinarith
  intro h
  have hm'_le0 : m' h ≤ 0 := by simpa [hM_zero] using hm'_le_Mw h
  have hm'_eq0 : m' h = 0 := le_antisymm hm'_le0 (hm'_nn h)
  have hscale_ne : (2 : ℝ) ^ (-(δ * (h.val : ℝ) / 4)) ≠ 0 :=
    (Real.rpow_pos_of_pos (by norm_num) _).ne'
  exact (mul_eq_zero.mp hm'_eq0).resolve_left hscale_ne

private theorem cap24LiftEligible_iff (k v : ℕ) (x : Fin (3 * 3 ^ k)) :
    cap24LiftEligible k v x = true ↔
      (2 ^ v * x.val) % 3 = 1 ∧ ((2 ^ v * x.val - 1) / 3) % 3 ≠ 0 := by
  simp [cap24LiftEligible]

/-- **Modulus-Summing Shared-Lift Projection and All-`Q = 3^k` Cap-24 Ceiling
(Paper 4, Theorem 11 / U4):**
For every `k ≥ 1`, every real exponent `s ≥ 135 / 139`, and every nonnegative weight table
`W : Fin 25 → Fin (3^k) → ℝ` satisfying the cap-24 shared-lift certificate inequality on every
unit lift `x : Fin (3 · 3^k)` (`x % 3 ≠ 0`):
1. Summing over all `3` lifts modulo `3^{k+1}` of every unit residue modulo `3^k` projects `W`
   onto the 25-row mass vector `m h = ∑_{r % 3 ≠ 0} W h r`, which obeys `m ≤ A_s m`;
2. Consequently `W h r = 0` for every `h : Fin 25` and every unit residue `r : Fin (3^k)`. -/
theorem cap24_shared_lift_projection_forces_zero_135_139 {k : ℕ} (hk : 1 ≤ k) {s : ℝ}
    (hs : (135 : ℝ) / 139 ≤ s) (W : Fin 25 → Fin (3 ^ k) → ℝ)
    (hW_nn : ∀ (h : Fin 25) (r : Fin (3 ^ k)), 0 ≤ W h r)
    (hW_le : ∀ (h : Fin 25) (x : Fin (3 * 3 ^ k)), x.val % 3 ≠ 0 →
      W h ⟨x.val % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ ≤
        ∑' j : ℕ,
          let v := cap24FirstV h + j
          if cap24LiftEligible k v x then
            (3 : ℝ) ^ s * (2 : ℝ) ^ (-s * (v : ℝ)) *
              W (cap24NextH h v) (cap24LiftChild k v x)
          else 0) :
    (let m : Fin 25 → ℝ := fun h =>
       ∑ r : Fin (3 ^ k), if r.val % 3 = 0 then 0 else W h r
     ∀ h : Fin 25,
       m h ≤ ∑' j : ℕ,
         (3 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (-s * ((cap24FirstV h + j : ℕ) : ℝ)) *
           m (cap24NextH h (cap24FirstV h + j))) ∧
    (∀ (h : Fin 25) (r : Fin (3 ^ k)), r.val % 3 ≠ 0 → W h r = 0) := by
  let Q : ℕ := 3 ^ k
  have hQ_pos : 0 < Q := Nat.pow_pos (by decide)
  have h3Q_pos : 0 < 3 * Q := by omega
  have h3_dvd_Q : 3 ∣ Q := dvd_pow_self 3 (by omega)
  have hmod3_Q : ∀ n : ℕ, (n % Q) % 3 = n % 3 := fun n => Nat.mod_mod_of_dvd n h3_dvd_Q
  let m : Fin 25 → ℝ := fun h => ∑ r : Fin (3 ^ k), if r.val % 3 = 0 then 0 else W h r
  have hm_nn : ∀ h : Fin 25, 0 ≤ m h := by
    intro h
    refine Finset.sum_nonneg fun r _ => ?_
    split_ifs
    · exact le_rfl
    · exact hW_nn h r
  have hsum_lifts : ∀ h : Fin 25,
      ∑ x : Fin (3 * 3 ^ k),
        (if x.val % 3 = 0 then (0 : ℝ)
         else W h ⟨x.val % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩) =
      3 * m h := by
    intro h
    let e : (Fin 3 × Fin (3 ^ k)) ≃ Fin (3 * 3 ^ k) :=
      { toFun := fun p => ⟨p.1.val * 3 ^ k + p.2.val, by
          have h1 : p.1.val ≤ 2 := by omega
          have h2 : p.2.val < 3 ^ k := p.2.isLt
          nlinarith⟩
        invFun := fun x =>
          (⟨x.val / 3 ^ k, Nat.div_lt_of_lt_mul (show x.val < 3 ^ k * 3 by have hlt := x.isLt; linarith)⟩,
           ⟨x.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩)
        left_inv := by
          rintro ⟨t, r⟩
          ext
          · dsimp only
            rw [mul_comm t.val (3 ^ k), Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
          · dsimp only
            rw [mul_comm t.val (3 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
        right_inv := by
          intro x
          ext
          dsimp only
          rw [mul_comm, Nat.div_add_mod] }
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type]
    have hconst : ∀ t : Fin 3,
        ∑ r : Fin (3 ^ k),
          (if (e (t, r)).val % 3 = 0 then (0 : ℝ)
           else W h ⟨(e (t, r)).val % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩) =
        m h := by
      intro t
      dsimp only [m]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hmodQ : (e (t, r)).val % 3 ^ k = r.val := by
        show (t.val * 3 ^ k + r.val) % 3 ^ k = r.val
        rw [mul_comm t.val (3 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      have hmod3 : (e (t, r)).val % 3 = r.val % 3 := by
        rw [← hmod3_Q (e (t, r)).val, hmodQ]
      have hfin : (⟨(e (t, r)).val % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ :
          Fin (3 ^ k)) = r := Fin.ext hmodQ
      rw [hmod3, hfin]
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have hsum_children : ∀ (v : ℕ) (f : Fin (3 ^ k) → ℝ),
      ∑ x : Fin (3 * 3 ^ k),
        (if cap24LiftEligible k v x then f (cap24LiftChild k v x) else 0) =
      ∑ z : Fin (3 ^ k), if z.val % 3 = 0 then 0 else f z := by
    intro v f
    have hcop : Nat.Coprime (2 ^ v) (3 * 3 ^ k) :=
      Nat.Coprime.pow_left v
        ((by decide : Nat.Coprime 2 3).mul_right ((by decide : Nat.Coprime 2 3).pow_right k))
    have hmul_inj : Function.Injective (fun x : Fin (3 * 3 ^ k) =>
        (⟨(2 ^ v * x.val) % (3 * 3 ^ k), Nat.mod_lt _ h3Q_pos⟩ : Fin (3 * 3 ^ k))) := by
      intro x₁ x₂ heq
      have hmod : 2 ^ v * x₁.val ≡ 2 ^ v * x₂.val [MOD 3 * 3 ^ k] := congrArg Fin.val heq
      have hxmod : x₁.val ≡ x₂.val [MOD 3 * 3 ^ k] :=
        Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
      exact Fin.ext (by
        change x₁.val % (3 * 3 ^ k) = x₂.val % (3 * 3 ^ k) at hxmod
        rwa [Nat.mod_eq_of_lt x₁.isLt, Nat.mod_eq_of_lt x₂.isLt] at hxmod)
    have hmul_surj : Function.Surjective (fun x : Fin (3 * 3 ^ k) =>
        (⟨(2 ^ v * x.val) % (3 * 3 ^ k), Nat.mod_lt _ h3Q_pos⟩ : Fin (3 * 3 ^ k))) :=
      Finite.injective_iff_surjective.mp hmul_inj
    have hlhs : ∑ x : Fin (3 * 3 ^ k),
          (if cap24LiftEligible k v x then f (cap24LiftChild k v x) else 0) =
        ∑ x ∈ Finset.univ.filter (fun x : Fin (3 * 3 ^ k) => cap24LiftEligible k v x = true),
          f (cap24LiftChild k v x) := by
      rw [Finset.sum_filter]
    have hrhs : ∑ z : Fin (3 ^ k), (if z.val % 3 = 0 then 0 else f z) =
        ∑ z ∈ Finset.univ.filter (fun z : Fin (3 ^ k) => z.val % 3 ≠ 0), f z := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun z _ => ?_
      by_cases hz : z.val % 3 = 0 <;> simp [hz]
    rw [hlhs, hrhs]
    refine Finset.sum_bij (fun x _ => cap24LiftChild k v x) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      obtain ⟨h1, h2⟩ := (cap24LiftEligible_iff k v x).mp hx.2
      refine ⟨Finset.mem_univ _, ?_⟩
      change (((2 ^ v * x.val - 1) / 3) % 3 ^ k) % 3 ≠ 0
      rwa [hmod3_Q]
    · intro x₁ hx₁ x₂ hx₂ hchild
      rw [Finset.mem_filter] at hx₁ hx₂
      obtain ⟨h1₁, _⟩ := (cap24LiftEligible_iff k v x₁).mp hx₁.2
      obtain ⟨h1₂, _⟩ := (cap24LiftEligible_iff k v x₂).mp hx₂.2
      have hqeq : ((2 ^ v * x₁.val - 1) / 3) % 3 ^ k = ((2 ^ v * x₂.val - 1) / 3) % 3 ^ k :=
        congrArg Fin.val hchild
      have hdecomp1 : 2 ^ v * x₁.val = 3 * ((2 ^ v * x₁.val - 1) / 3) + 1 := by omega
      have hdecomp2 : 2 ^ v * x₂.val = 3 * ((2 ^ v * x₂.val - 1) / 3) + 1 := by omega
      have hmod1 : (2 ^ v * x₁.val) % (3 * 3 ^ k) =
          3 * (((2 ^ v * x₁.val - 1) / 3) % 3 ^ k) + 1 := by
        set q := (2 ^ v * x₁.val - 1) / 3
        have hq : q = 3 ^ k * (q / 3 ^ k) + q % 3 ^ k := (Nat.div_add_mod q (3 ^ k)).symm
        have hlt : 3 * (q % 3 ^ k) + 1 < 3 * 3 ^ k := by
          have := Nat.mod_lt q hQ_pos; omega
        have hrw : 3 * (3 ^ k * (q / 3 ^ k) + q % 3 ^ k) + 1 =
            (3 * (q % 3 ^ k) + 1) + (3 * 3 ^ k) * (q / 3 ^ k) := by ring
        conv_lhs => rw [hdecomp1, hq]
        rw [hrw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      have hmod2 : (2 ^ v * x₂.val) % (3 * 3 ^ k) =
          3 * (((2 ^ v * x₂.val - 1) / 3) % 3 ^ k) + 1 := by
        set q := (2 ^ v * x₂.val - 1) / 3
        have hq : q = 3 ^ k * (q / 3 ^ k) + q % 3 ^ k := (Nat.div_add_mod q (3 ^ k)).symm
        have hlt : 3 * (q % 3 ^ k) + 1 < 3 * 3 ^ k := by
          have := Nat.mod_lt q hQ_pos; omega
        have hrw : 3 * (3 ^ k * (q / 3 ^ k) + q % 3 ^ k) + 1 =
            (3 * (q % 3 ^ k) + 1) + (3 * 3 ^ k) * (q / 3 ^ k) := by ring
        conv_lhs => rw [hdecomp2, hq]
        rw [hrw, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      exact hmul_inj (Fin.ext (by dsimp only; rw [hmod1, hmod2, hqeq]))
    · intro z hz
      rw [Finset.mem_filter] at hz
      have h3z1_lt : 3 * z.val + 1 < 3 * 3 ^ k := by have := z.isLt; omega
      obtain ⟨x, hx⟩ := hmul_surj ⟨3 * z.val + 1, h3z1_lt⟩
      have hxval : (2 ^ v * x.val) % (3 * 3 ^ k) = 3 * z.val + 1 := congrArg Fin.val hx
      have hxdiv : 2 ^ v * x.val = (3 * 3 ^ k) * (2 ^ v * x.val / (3 * 3 ^ k)) + (3 * z.val + 1) := by
        rw [← hxval, Nat.div_add_mod]
      have hxdiv' : 2 ^ v * x.val = 3 * (3 ^ k * (2 ^ v * x.val / (3 * 3 ^ k)) + z.val) + 1 := by
        linarith
      have hqeq : (2 ^ v * x.val - 1) / 3 = 3 ^ k * (2 ^ v * x.val / (3 * 3 ^ k)) + z.val := by
        omega
      have hmod3_1 : (2 ^ v * x.val) % 3 = 1 := by omega
      have hqmodQ : ((2 ^ v * x.val - 1) / 3) % 3 ^ k = z.val := by
        rw [hqeq, Nat.mul_add_mod, Nat.mod_eq_of_lt z.isLt]
      have hqmod3 : ((2 ^ v * x.val - 1) / 3) % 3 ≠ 0 := by
        rw [← hmod3_Q, hqmodQ]; exact hz.2
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (cap24LiftEligible_iff k v x).mpr ⟨hmod3_1, hqmod3⟩⟩, Fin.ext hqmodQ⟩
  have hM_exists : ∃ M : ℝ, 0 ≤ M ∧ ∀ (h : Fin 25) (r : Fin (3 ^ k)), W h r ≤ M := by
    let S : Finset (Fin 25 × Fin (3 ^ k)) := Finset.univ
    have hne : S.Nonempty := ⟨(⟨0, by decide⟩, ⟨0, hQ_pos⟩), Finset.mem_univ _⟩
    obtain ⟨p, _, hp_max⟩ := Finset.exists_max_image S (fun q => W q.1 q.2) hne
    exact ⟨W p.1 p.2, hW_nn p.1 p.2, fun h r => hp_max (h, r) (Finset.mem_univ _)⟩
  obtain ⟨M, hM_nn, hW_le_M⟩ := hM_exists
  have hs_pos : (0 : ℝ) < s := by linarith
  have h2ms_pos : (0 : ℝ) < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by norm_num) _
  have h2ms_lt1 : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hm_le : ∀ h : Fin 25,
      m h ≤ ∑' j : ℕ,
        (3 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (-s * ((cap24FirstV h + j : ℕ) : ℝ)) *
          m (cap24NextH h (cap24FirstV h + j)) := by
    intro h
    let term : Fin (3 * 3 ^ k) → ℕ → ℝ := fun x j =>
      if cap24LiftEligible k (cap24FirstV h + j) x then
        (3 : ℝ) ^ s * (2 : ℝ) ^ (-s * ((cap24FirstV h + j : ℕ) : ℝ)) *
          W (cap24NextH h (cap24FirstV h + j)) (cap24LiftChild k (cap24FirstV h + j) x)
      else 0
    have hterm_nn : ∀ x j, 0 ≤ term x j := by
      intro x j
      dsimp only [term]
      split_ifs
      · exact mul_nonneg (mul_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le
          (Real.rpow_pos_of_pos (by norm_num) _).le) (hW_nn _ _)
      · exact le_rfl
    have hterm_sum : ∀ x : Fin (3 * 3 ^ k), Summable (term x) := by
      intro x
      have hdom : Summable (fun j : ℕ => ((3 : ℝ) ^ s * M) * ((2 : ℝ) ^ (-s)) ^ j) :=
        (summable_geometric_of_lt_one h2ms_pos.le h2ms_lt1).mul_left _
      refine Summable.of_nonneg_of_le (hterm_nn x) (fun j => ?_) hdom
      dsimp only [term]
      split_ifs
      · have hpow : (2 : ℝ) ^ (-s * ((cap24FirstV h + j : ℕ) : ℝ)) ≤ ((2 : ℝ) ^ (-s)) ^ j := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-s)) j, ← Real.rpow_mul (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hle : (j : ℝ) ≤ ((cap24FirstV h + j : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left j _
          nlinarith
        calc (3 : ℝ) ^ s * (2 : ℝ) ^ (-s * ((cap24FirstV h + j : ℕ) : ℝ)) *
              W (cap24NextH h (cap24FirstV h + j)) (cap24LiftChild k (cap24FirstV h + j) x)
            ≤ (3 : ℝ) ^ s * ((2 : ℝ) ^ (-s)) ^ j * M := by
              have h1 := mul_le_mul_of_nonneg_left hpow
                (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) s).le
              exact mul_le_mul h1 (hW_le_M _ _) (hW_nn _ _) (by positivity)
          _ = ((3 : ℝ) ^ s * M) * ((2 : ℝ) ^ (-s)) ^ j := by ring
      · positivity
    have hpoint_le : ∀ x : Fin (3 * 3 ^ k),
        (if x.val % 3 = 0 then (0 : ℝ)
         else W h ⟨x.val % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩) ≤
        ∑' j : ℕ, term x j := by
      intro x
      by_cases hx0 : x.val % 3 = 0
      · simp only [hx0, ↓reduceIte]
        exact tsum_nonneg (hterm_nn x)
      · simp only [hx0, ↓reduceIte]
        exact hW_le h x hx0
    have hsum_ineq : 3 * m h ≤ ∑' j : ℕ, ∑ x : Fin (3 * 3 ^ k), term x j := by
      rw [← hsum_lifts h]
      calc ∑ x : Fin (3 * 3 ^ k),
            (if x.val % 3 = 0 then (0 : ℝ)
             else W h ⟨x.val % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩)
          ≤ ∑ x : Fin (3 * 3 ^ k), ∑' j : ℕ, term x j :=
            Finset.sum_le_sum fun x _ => hpoint_le x
        _ = ∑' j : ℕ, ∑ x : Fin (3 * 3 ^ k), term x j :=
            (Summable.tsum_finsetSum (fun x _ => hterm_sum x)).symm
    have hinner : ∀ j : ℕ,
        ∑ x : Fin (3 * 3 ^ k), term x j =
        3 * ((3 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (-s * ((cap24FirstV h + j : ℕ) : ℝ)) *
          m (cap24NextH h (cap24FirstV h + j))) := by
      intro j
      let v : ℕ := cap24FirstV h + j
      let c : ℝ := (3 : ℝ) ^ s * (2 : ℝ) ^ (-s * (v : ℝ))
      have hfactor : ∑ x : Fin (3 * 3 ^ k), term x j =
          c * ∑ x : Fin (3 * 3 ^ k),
            (if cap24LiftEligible k v x then W (cap24NextH h v) (cap24LiftChild k v x) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        dsimp only [term, c, v]
        split_ifs <;> ring
      rw [hfactor, hsum_children v (W (cap24NextH h v))]
      have h3pow : (3 : ℝ) ^ s = 3 * (3 : ℝ) ^ (s - 1) := by
        have h1 : s = 1 + (s - 1) := by ring
        conv_lhs => rw [h1, Real.rpow_add (by norm_num), Real.rpow_one]
      dsimp only [c, m, v]
      rw [h3pow]
      ring
    simp_rw [hinner] at hsum_ineq
    rw [tsum_mul_left] at hsum_ineq
    linarith
  have hm_zero : ∀ h : Fin 25, m h = 0 :=
    cap24_reserve_inequality_forces_zero_135_139 hs m hm_nn hm_le
  refine ⟨hm_le, fun h r hr => ?_⟩
  have hsum0 : ∑ z : Fin (3 ^ k), (if z.val % 3 = 0 then (0 : ℝ) else W h z) = 0 := hm_zero h
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => by
    split_ifs
    · exact le_rfl
    · exact hW_nn h z)).mp hsum0 r (Finset.mem_univ r)
  simpa [hr] using hall

/-- **Classical Reserve Step Identity, `3 · 2^{-7/4} < 9/10`, and Decimal `93/80` First-Moment
(Paper 4, Theorem 11):**
1. Exact height-reserve lift identity `3(z - 1) = 2^v(x - 1) + (2^v - 4)` whenever `3z + 1 = 2^v x`;
2. Exact reserve contraction constant `3 · 2^{-7/4} < 9/10`;
3. Exact decimal escape first-moment infinite series
   `(16 / 15) · (1 + 1/16 + (7/512) ∑_{h ≥ 0} 2^{-h}) = 93 / 80`. -/
theorem reserve_step_and_decimal_93_80 :
    (∀ (x z : ℤ) (v : ℕ), 3 * z + 1 = (2 : ℤ) ^ v * x →
      3 * (z - 1) = (2 : ℤ) ^ v * (x - 1) + ((2 : ℤ) ^ v - 4)) ∧
    (3 : ℝ) * (2 : ℝ) ^ (-(7 / 4 : ℝ)) < 9 / 10 ∧
    ((16 / 15 : ℝ) * (1 + 1 / 16 + (7 / 512) * ∑' h : ℕ, ((1 / 2 : ℝ) ^ h)) = 93 / 80) := by
  refine ⟨fun x z v h => by linarith, three_mul_two_pow_neg_seven_fourths_lt, ?_⟩
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

/-! ## Conditional Deductions for Theorem 11 (Tree Count, Unrestricted Ceiling, Decimal First Moment) -/

private theorem bernoulli_ge_one_add_t11 {α : ℝ} (hα : 1 < α) (n : ℕ) :
    1 + (n : ℝ) * (α - 1) ≤ α ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]; push_cast
    have hα0 : 0 ≤ α := by linarith
    have hstep : (1 + (n : ℝ) * (α - 1)) * α ≤ α ^ n * α :=
      mul_le_mul_of_nonneg_right ih hα0
    have hrem : 0 ≤ (n : ℝ) * ((α - 1) * (α - 1)) :=
      mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (by linarith) (by linarith))
    have heq : (1 + (n : ℝ) * (α - 1)) * α =
        1 + ((n : ℝ) + 1) * (α - 1) + (n : ℝ) * ((α - 1) * (α - 1)) := by ring
    linarith

private theorem sum_biUnion_le_t11 {α β : Type*} [DecidableEq β]
    {s : Finset α} {t : α → Finset β} {f : β → ℝ} (hf : ∀ b, 0 ≤ f b) :
    ∑ b ∈ s.biUnion t, f b ≤ ∑ a ∈ s, ∑ b ∈ t a, f b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hu := Finset.sum_union_inter (s₁ := t a) (s₂ := s.biUnion t) (f := f)
    have hnn : 0 ≤ ∑ b ∈ t a ∩ s.biUnion t, f b := Finset.sum_nonneg fun b _ => hf b
    linarith

private theorem oddPartAux_of_odd {fuel n : ℕ} (hodd : n % 2 = 1) : oddPartAux fuel n = n := by
  cases fuel with
  | zero => rfl
  | succ f => simp [oddPartAux, hodd]

private theorem oddPartAux_eq_of_ge : ∀ n f1 f2 : ℕ, n ≤ f1 → n ≤ f2 →
    oddPartAux f1 n = oddPartAux f2 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f1 f2 h1 h2
    by_cases hn0 : n = 0
    · subst hn0
      have hzero : ∀ f : ℕ, oddPartAux f 0 = 0 := by
        intro f; induction f with
        | zero => rfl
        | succ f ihf => simp [oddPartAux, ihf]
      rw [hzero, hzero]
    · by_cases hev : n % 2 = 0
      · obtain ⟨f1', rfl⟩ : ∃ f1', f1 = f1' + 1 := ⟨f1 - 1, by omega⟩
        obtain ⟨f2', rfl⟩ : ∃ f2', f2 = f2' + 1 := ⟨f2 - 1, by omega⟩
        simp only [oddPartAux, hev, ↓reduceIte]
        exact ih (n / 2) (by omega) f1' f2' (by omega) (by omega)
      · have hodd : n % 2 = 1 := by omega
        rw [oddPartAux_of_odd hodd, oddPartAux_of_odd hodd]

private theorem oddPart_two_pow_mul {v x : ℕ} (hodd : x % 2 = 1) :
    oddPart (2 ^ v * x) = x := by
  induction v with
  | zero =>
    rw [pow_zero, one_mul]
    exact oddPartAux_of_odd hodd
  | succ v ih =>
    have hx1 : 1 ≤ x := by omega
    have hpos : 1 ≤ 2 ^ v * x := Nat.mul_pos (Nat.two_pow_pos v) hx1
    have hmul : 2 ^ (v + 1) * x = 2 * (2 ^ v * x) := by rw [pow_succ', mul_assoc]
    have hev : (2 ^ (v + 1) * x) % 2 = 0 := by rw [hmul]; omega
    have hdiv : (2 ^ (v + 1) * x) / 2 = 2 ^ v * x := by rw [hmul]; omega
    unfold oddPart
    obtain ⟨f, hf⟩ : ∃ f, 2 ^ (v + 1) * x = f + 1 := ⟨2 ^ (v + 1) * x - 1, by rw [hmul]; omega⟩
    conv_lhs => rw [hf]
    simp only [oddPartAux, ← hf, hev, ↓reduceIte, hdiv]
    have hge : 2 ^ v * x ≤ f := by rw [hmul] at hf; omega
    rw [oddPartAux_eq_of_ge (2 ^ v * x) f (2 ^ v * x) hge le_rfl]
    exact ih

private theorem collatzOddAccel_of_lift {x z v : ℕ} (hodd : x % 2 = 1)
    (heq : 3 * z + 1 = 2 ^ v * x) : collatzOddAccel z = x := by
  unfold collatzOddAccel
  rw [heq]
  exact oddPart_two_pow_mul hodd

private theorem two_rpow_le_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (2 : ℝ) ^ u ≤ 1 + u := by
  have hA_pos : 0 < 1 + u := by linarith
  have hlog2 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 2) hA_pos)
  have hlog1 := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1) hA_pos)
  rw [Real.log_div (by norm_num) hA_pos.ne'] at hlog2
  rw [Real.log_div (by norm_num) hA_pos.ne', Real.log_one, zero_sub] at hlog1
  have hcomb : u * (Real.log 2 - Real.log (1 + u)) + (1 - u) * (-Real.log (1 + u)) ≤
      u * (2 / (1 + u) - 1) + (1 - u) * (1 / (1 + u) - 1) :=
    add_le_add (mul_le_mul_of_nonneg_left hlog2 hu0) (mul_le_mul_of_nonneg_left hlog1 (by linarith))
  have hrhs : u * (2 / (1 + u) - 1) + (1 - u) * (1 / (1 + u) - 1) = 0 := by
    field_simp [hA_pos.ne']; ring
  have hlhs : u * (Real.log 2 - Real.log (1 + u)) + (1 - u) * (-Real.log (1 + u)) =
      u * Real.log 2 - Real.log (1 + u) := by ring
  rw [hlhs, hrhs] at hcomb
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
  exact (Real.exp_le_exp.mpr (by linarith)).trans (Real.exp_log hA_pos).le

private theorem two_rpow_seven_fourths_gt_ten_thirds :
    (10 : ℝ) / 3 < (2 : ℝ) ^ (7 / 4 : ℝ) := by
  have hpow : ((10 : ℝ) / 3) ^ (4 : ℕ) < ((2 : ℝ) ^ (7 / 4 : ℝ)) ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (7 / 4 : ℝ)) 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show (7 / 4 : ℝ) * ((4 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 4 (Real.rpow_pos_of_pos (by norm_num) _).le hpow

private theorem two_rpow_neg_seven_fourths_lt_three_tenths :
    (2 : ℝ) ^ (-(7 / 4 : ℝ)) < 3 / 10 := by
  have h1 := two_rpow_seven_fourths_gt_ten_thirds
  rw [Real.rpow_neg (by norm_num), inv_eq_one_div, div_lt_div_iff₀
    (Real.rpow_pos_of_pos (by norm_num) _) (by norm_num)]
  linarith

private def cap24TreeFinset (V X3 : ℕ) : ℕ → ℕ → Fin 25 → Finset ℕ
  | 0, x, _ => {x}
  | fuel + 1, x, h =>
      insert x (((Finset.Icc (cap24FirstV h) V).filter (fun v =>
          (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 ∧ 2 ^ v * x ≤ X3)).biUnion
        fun v => cap24TreeFinset V X3 fuel ((2 ^ v * x - 1) / 3) (cap24NextH h v))

private theorem cap24_omitted_tail_le {V : ℕ} {x : ℕ} {X S s : ℝ}
    (hs : 0 < s) (hx : x % 3 ≠ 0) (hX : 0 < X) (hS : 0 < S) {h : Fin 25}
    (f : ℕ → ℝ) (hf_le : ∀ v : ℕ, f v ≤ S) :
    ∑ v ∈ (Finset.Icc (cap24FirstV h) V).filter (fun v =>
        (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 ∧ ¬ 2 ^ v * x ≤ ⌊3 * X⌋₊),
      ((2 : ℝ) ^ v / 3) ^ (-s) * f v ≤
      ((1 + (2 : ℝ) ^ (-(2 * s))) / (1 - (2 : ℝ) ^ (-(6 * s)))) * S * ((x : ℝ) / X) ^ s := by
  let t : ℝ := (2 : ℝ) ^ (-(2 * s))
  have ht_pos : 0 < t := Real.rpow_pos_of_pos (by norm_num) _
  have ht_lt1 : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have ht3_eq : t ^ 3 = (2 : ℝ) ^ (-(6 * s)) := by
    dsimp only [t]
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
    congr 1; push_cast; ring
  have ht3_lt1 : t ^ 3 < 1 := by
    rw [ht3_eq]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1mt3_pos : 0 < 1 - (2 : ℝ) ^ (-(6 * s)) := by rw [← ht3_eq]; linarith
  let O := (Finset.Icc (cap24FirstV h) V).filter (fun v =>
    (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 ∧ ¬ 2 ^ v * x ≤ ⌊3 * X⌋₊)
  by_cases hne : O.Nonempty
  · let vstar : ℕ := O.min' hne
    have hvstar_mem : vstar ∈ O := Finset.min'_mem O hne
    have hvstar_spec := (Finset.mem_filter.mp hvstar_mem).2
    have hvstar_gt : 3 * X < ((2 ^ vstar * x : ℕ) : ℝ) := by
      by_contra hle
      push Not at hle
      exact hvstar_spec.2.2 (Nat.le_floor hle)
    have hlam_inv : ((2 : ℝ) ^ vstar / 3) ^ (-s) ≤ ((x : ℝ) / X) ^ s := by
      have hx_pos : (0 : ℝ) < (x : ℝ) := by
        have : 0 < x := by omega
        exact_mod_cast this
      have hle : 3 / (2 : ℝ) ^ vstar ≤ (x : ℝ) / X := by
        rw [div_le_div_iff₀ (pow_pos (by norm_num) vstar) hX]
        have hcast : ((2 ^ vstar * x : ℕ) : ℝ) = (2 : ℝ) ^ vstar * (x : ℝ) := by push_cast; ring
        linarith
      rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
      exact Real.rpow_le_rpow (by positivity) hle hs.le
    -- Every `v ∈ O` has `v ≥ vstar`, `2 ∣ (v - vstar)`, and `(2^v * x) % 9 ≠ 1`
    have hv_even : ∀ v ∈ O, ∃ r : ℕ, v = vstar + 2 * r ∧ r < 3 * (V + 1) := by
      intro v hv
      have hge : vstar ≤ v := Finset.min'_le O v hv
      have hv_spec := (Finset.mem_filter.mp hv).2
      have hv_le : v ≤ V := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).2
      have hpar : (v - vstar) % 2 = 0 := by
        have h2pow : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
          intro n; induction n with
          | zero => rfl
          | succ n ihn => rw [pow_succ]; split_ifs at ihn ⊢ <;> omega
        have h1 := hvstar_spec.1
        have h2 := hv_spec.1
        have heq : 2 ^ v * x = 2 ^ (v - vstar) * (2 ^ vstar * x) := by
          rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hge]
        rw [heq, Nat.mul_mod, h1, h2pow] at h2
        split_ifs at h2 with hp
        · exact hp
        · omega
      exact ⟨(v - vstar) / 2, by omega, by omega⟩
    -- Group `O` into blocks of 3 even-spaced valuations `vstar + 6m + {0, 2, 4}`
    have hO_sub : O ⊆ (Finset.range (V + 1)).biUnion fun m =>
        (({vstar + 6 * m, vstar + 6 * m + 2, vstar + 6 * m + 4} : Finset ℕ).filter (· ∈ O)) := by
      intro v hv
      obtain ⟨r, rfl, hr⟩ := hv_even v hv
      refine Finset.mem_biUnion.mpr ⟨r / 3, Finset.mem_range.mpr (by omega),
        Finset.mem_filter.mpr ⟨?_, hv⟩⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      have : r % 3 = 0 ∨ r % 3 = 1 ∨ r % 3 = 2 := by omega
      rcases this with h0 | h1 | h2 <;> [left; (right; left); (right; right)] <;> omega
    -- In each triple `{v0, v0 + 2, v0 + 4}`, at least one has `(2^v * x) % 9 = 1` (hence not in `O`)
    have htriple : ∀ m : ℕ,
        ∑ v ∈ (({vstar + 6 * m, vstar + 6 * m + 2, vstar + 6 * m + 4} : Finset ℕ).filter (· ∈ O)),
          ((2 : ℝ) ^ v / 3) ^ (-s) ≤
        ((2 : ℝ) ^ vstar / 3) ^ (-s) * (1 + t) * (t ^ 3) ^ m := by
      intro m
      set a := vstar + 6 * m
      have hterm_eq : ∀ d : ℕ, ((2 : ℝ) ^ (a + d) / 3) ^ (-s) =
          ((2 : ℝ) ^ vstar / 3) ^ (-s) * (t ^ 3) ^ m * (2 : ℝ) ^ (-s * (d : ℝ)) := by
        intro d
        have hbase : (2 : ℝ) ^ (a + d) / 3 = ((2 : ℝ) ^ vstar / 3) * (2 : ℝ) ^ (6 * m + d) := by
          rw [show a + d = vstar + (6 * m + d) by omega, pow_add]; ring
        rw [hbase, Real.mul_rpow (by positivity) (by positivity)]
        have h2pow : ((2 : ℝ) ^ (6 * m + d)) ^ (-s) =
            (t ^ 3) ^ m * (2 : ℝ) ^ (-s * (d : ℝ)) := by
          dsimp only [t]
          rw [← Real.rpow_natCast (2 : ℝ) (6 * m + d), ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (-(2 * s))) 3, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast _ m, ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
          congr 1; push_cast; ring
        rw [h2pow]; ring
      have hnot_all : ¬ (a ∈ O ∧ a + 2 ∈ O ∧ a + 4 ∈ O) := by
        rintro ⟨ha0, ha2, ha4⟩
        have hnot1 : ∀ v ∈ O, (2 ^ v * x) % 9 ≠ 1 := by
          intro v hv h9
          have hspec := (Finset.mem_filter.mp hv).2
          exact hspec.2.1 (by omega)
        have hmod3 : (2 ^ a * x) % 3 = 1 := (Finset.mem_filter.mp ha0).2.1
        have h0 := hnot1 a ha0
        have h2 := hnot1 (a + 2) ha2
        have h4 := hnot1 (a + 4) ha4
        have hr2 : 2 ^ (a + 2) * x = 4 * (2 ^ a * x) := by rw [pow_add]; ring
        have hr4 : 2 ^ (a + 4) * x = 16 * (2 ^ a * x) := by rw [pow_add]; ring
        rw [hr2] at h2; rw [hr4] at h4
        have h9 : (2 ^ a * x) % 9 = 1 ∨ (2 ^ a * x) % 9 = 4 ∨ (2 ^ a * x) % 9 = 7 := by omega
        rcases h9 with h9 | h9 | h9
        · exact h0 h9
        · exact h4 (by omega)
        · exact h2 (by omega)
      have hv0_ge : ((2 : ℝ) ^ (a + 4) / 3) ^ (-s) ≤ ((2 : ℝ) ^ (a + 2) / 3) ^ (-s) ∧
          ((2 : ℝ) ^ (a + 2) / 3) ^ (-s) ≤ ((2 : ℝ) ^ a / 3) ^ (-s) := by
        constructor
        · apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
          exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
        · apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
          exact div_le_div_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
      have hsum_le : ∑ v ∈ (({a, a + 2, a + 4} : Finset ℕ).filter (· ∈ O)),
            ((2 : ℝ) ^ v / 3) ^ (-s) ≤
          ((2 : ℝ) ^ a / 3) ^ (-s) + ((2 : ℝ) ^ (a + 2) / 3) ^ (-s) := by
        let f0 : ℕ → ℝ := fun v => ((2 : ℝ) ^ v / 3) ^ (-s)
        have hf0_nn : ∀ v, 0 ≤ f0 v := fun _ => (Real.rpow_pos_of_pos (by positivity) _).le
        have hsplit : ∑ v ∈ (({a, a + 2, a + 4} : Finset ℕ).filter (· ∈ O)), f0 v =
            (if a ∈ O then f0 a else 0) + (if a + 2 ∈ O then f0 (a + 2) else 0) +
              (if a + 4 ∈ O then f0 (a + 4) else 0) := by
          rw [Finset.sum_filter,
            Finset.sum_insert (by simp),
            Finset.sum_insert (by simp),
            Finset.sum_singleton]
          ring
        rw [hsplit]
        by_cases h0 : a ∈ O <;> by_cases h2 : a + 2 ∈ O <;> by_cases h4 : a + 4 ∈ O
        · exact absurd ⟨h0, h2, h4⟩ hnot_all
        · simp only [h0, h2, h4, ↓reduceIte, add_zero]; exact le_rfl
        · simp only [h0, h2, h4, ↓reduceIte, add_zero]
          linarith [hv0_ge.1]
        · simp only [h0, h2, h4, ↓reduceIte, add_zero]
          linarith [hf0_nn (a + 2)]
        · simp only [h0, h2, h4, ↓reduceIte, zero_add]
          linarith [hv0_ge.1, hv0_ge.2]
        · simp only [h0, h2, h4, ↓reduceIte, zero_add, add_zero]
          linarith [hf0_nn a]
        · simp only [h0, h2, h4, ↓reduceIte, zero_add]
          linarith [hv0_ge.1, hv0_ge.2, hf0_nn a]
        · simp only [h0, h2, h4, ↓reduceIte, add_zero]
          linarith [hf0_nn a, hf0_nn (a + 2)]
      have h0eq : ((2 : ℝ) ^ a / 3) ^ (-s) =
          ((2 : ℝ) ^ vstar / 3) ^ (-s) * (t ^ 3) ^ m := by
        simpa using hterm_eq 0
      have h2eq : ((2 : ℝ) ^ (a + 2) / 3) ^ (-s) =
          ((2 : ℝ) ^ vstar / 3) ^ (-s) * (t ^ 3) ^ m * t := by
        have h := hterm_eq 2
        rw [show (-s) * ((2 : ℕ) : ℝ) = -(2 * s) by push_cast; ring] at h
        exact h
      linarith
    have hsum_O : ∑ v ∈ O, ((2 : ℝ) ^ v / 3) ^ (-s) ≤
        ((1 + t) / (1 - t ^ 3)) * ((x : ℝ) / X) ^ s := by
      have h1 : ∑ v ∈ O, ((2 : ℝ) ^ v / 3) ^ (-s) ≤
          ∑ m ∈ Finset.range (V + 1),
            ∑ v ∈ (({vstar + 6 * m, vstar + 6 * m + 2, vstar + 6 * m + 4} : Finset ℕ).filter (· ∈ O)),
              ((2 : ℝ) ^ v / 3) ^ (-s) := by
        calc ∑ v ∈ O, ((2 : ℝ) ^ v / 3) ^ (-s)
            ≤ ∑ v ∈ (Finset.range (V + 1)).biUnion (fun m =>
                (({vstar + 6 * m, vstar + 6 * m + 2, vstar + 6 * m + 4} : Finset ℕ).filter (· ∈ O))),
                ((2 : ℝ) ^ v / 3) ^ (-s) :=
              Finset.sum_le_sum_of_subset_of_nonneg hO_sub
                (fun _ _ _ => (Real.rpow_pos_of_pos (by positivity) _).le)
          _ ≤ ∑ m ∈ Finset.range (V + 1),
                ∑ v ∈ (({vstar + 6 * m, vstar + 6 * m + 2, vstar + 6 * m + 4} : Finset ℕ).filter (· ∈ O)),
                  ((2 : ℝ) ^ v / 3) ^ (-s) :=
              sum_biUnion_le_t11 (fun _ => (Real.rpow_pos_of_pos (by positivity) _).le)
      have h2 : ∑ m ∈ Finset.range (V + 1),
            ((2 : ℝ) ^ vstar / 3) ^ (-s) * (1 + t) * (t ^ 3) ^ m ≤
          ((2 : ℝ) ^ vstar / 3) ^ (-s) * ((1 + t) / (1 - t ^ 3)) := by
        rw [← Finset.mul_sum, Finset.range_eq_Ico]
        have hgeom : ∑ m ∈ Finset.Ico 0 (V + 1), (t ^ 3) ^ m ≤ (t ^ 3) ^ 0 / (1 - t ^ 3) :=
          geom_sum_Ico_le_of_lt_one (pow_nonneg ht_pos.le 3) ht3_lt1
        rw [pow_zero] at hgeom
        have hfac_nn : 0 ≤ ((2 : ℝ) ^ vstar / 3) ^ (-s) * (1 + t) :=
          mul_nonneg (Real.rpow_pos_of_pos (by positivity) _).le (by linarith : 0 ≤ 1 + t)
        have := mul_le_mul_of_nonneg_left hgeom hfac_nn
        linarith [show ((2 : ℝ) ^ vstar / 3) ^ (-s) * (1 + t) * (1 / (1 - t ^ 3)) =
            ((2 : ℝ) ^ vstar / 3) ^ (-s) * ((1 + t) / (1 - t ^ 3)) by ring]
      calc ∑ v ∈ O, ((2 : ℝ) ^ v / 3) ^ (-s)
          ≤ ∑ m ∈ Finset.range (V + 1),
              ((2 : ℝ) ^ vstar / 3) ^ (-s) * (1 + t) * (t ^ 3) ^ m :=
            h1.trans (Finset.sum_le_sum fun m _ => htriple m)
        _ ≤ ((2 : ℝ) ^ vstar / 3) ^ (-s) * ((1 + t) / (1 - t ^ 3)) := h2
        _ ≤ ((x : ℝ) / X) ^ s * ((1 + t) / (1 - t ^ 3)) :=
            mul_le_mul_of_nonneg_right hlam_inv (div_nonneg (by linarith) (by linarith))
        _ = ((1 + t) / (1 - t ^ 3)) * ((x : ℝ) / X) ^ s := by ring
    rw [← ht3_eq]
    calc ∑ v ∈ O, ((2 : ℝ) ^ v / 3) ^ (-s) * f v
        ≤ ∑ v ∈ O, ((2 : ℝ) ^ v / 3) ^ (-s) * S :=
          Finset.sum_le_sum fun v _ =>
            mul_le_mul_of_nonneg_left (hf_le v) (Real.rpow_pos_of_pos (by positivity) _).le
      _ = S * ∑ v ∈ O, ((2 : ℝ) ^ v / 3) ^ (-s) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by ring
      _ ≤ S * (((1 + t) / (1 - t ^ 3)) * ((x : ℝ) / X) ^ s) :=
          mul_le_mul_of_nonneg_left hsum_O hS.le
      _ = ((1 + t) / (1 - t ^ 3)) * S * ((x : ℝ) / X) ^ s := by ring
  · change ∑ v ∈ O, ((2 : ℝ) ^ v / 3) ^ (-s) * f v ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
    exact mul_nonneg (mul_nonneg (div_nonneg (by linarith) h1mt3_pos.le) hS.le)
      (Real.rpow_nonneg (by positivity) _)

private def cap24Inv (b Xn : ℕ) (d x : ℕ) (h : Fin 25) : Prop :=
  x % 2 = 1 ∧ x % 3 ≠ 0 ∧ b ≤ x ∧
  (2 : ℝ) ^ ((h.val : ℝ) / 4) * ((b : ℝ) - 1) ≤ (x : ℝ) - 1 ∧
  collatzOddAccel^[d] x = b ∧
  (∀ i < d, b < collatzOddAccel^[i] x) ∧
  (∀ i ≤ d, collatzOddAccel^[i] x ≤ Xn)

private theorem cap24_inv_d_lt {b Xn d x : ℕ} {h : Fin 25} (hb11 : 11 ≤ b)
    (hInv : cap24Inv b Xn d x h) : d < Xn := by
  obtain ⟨_, _, _, _, hhit, hgt, hle⟩ := hInv
  have hinj : Set.InjOn (fun i => collatzOddAccel^[i] x) (Finset.range (d + 1) : Set ℕ) := by
    intro i hi j hj heq
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    dsimp only at heq
    have hlt_absurd : ∀ i1 i2 : ℕ, i1 < i2 → i2 < d + 1 →
        collatzOddAccel^[i1] x = collatzOddAccel^[i2] x → False := by
      intro i1 i2 hlt hi2 heq12
      have hhit2 : collatzOddAccel^[d - (i2 - i1)] x = b := by
        have : d - (i2 - i1) = (d - i2) + i1 := by omega
        rw [this, Function.iterate_add_apply, heq12, ← Function.iterate_add_apply,
          show (d - i2) + i2 = d by omega, hhit]
      have := hgt (d - (i2 - i1)) (by omega)
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact hlt_absurd i j hlt hj heq
    · exact hlt_absurd j i hlt hi heq.symm
  have hsub : (Finset.range (d + 1)).image (fun i => collatzOddAccel^[i] x) ⊆ Finset.Icc 1 Xn := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    have hi_le : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    refine Finset.mem_Icc.mpr ⟨?_, hle i hi_le⟩
    by_cases hid : i = d
    · rw [hid, hhit]; omega
    · have := hgt i (by omega); omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Finset.card_range, Nat.card_Icc] at hcard
  omega

private theorem cap24_child_inv {b : ℕ} {X : ℝ} (hb11 : 11 ≤ b) (hX_pos : 0 < X)
    {d x : ℕ} {h : Fin 25} {v : ℕ} (hInv : cap24Inv b ⌊X⌋₊ d x h)
    (hv_ge : cap24FirstV h ≤ v) (hmod1 : (2 ^ v * x) % 3 = 1)
    (hmod3 : ((2 ^ v * x - 1) / 3) % 3 ≠ 0) (hkept : 2 ^ v * x ≤ ⌊3 * X⌋₊) :
    cap24Inv b ⌊X⌋₊ (d + 1) ((2 ^ v * x - 1) / 3) (cap24NextH h v) := by
  obtain ⟨hx2, hx3, hbx, hht, hhit, hgt, hle⟩ := hInv
  set z := (2 ^ v * x - 1) / 3
  set h' := cap24NextH h v
  have hv1 : 1 ≤ v := le_trans (le_max_left _ _) hv_ge
  have h3z1 : 3 * z + 1 = 2 ^ v * x := by omega
  have hz2 : z % 2 = 1 := by
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    rw [pow_succ', mul_assoc] at h3z1; omega
  have hUz : collatzOddAccel z = x := collatzOddAccel_of_lift hx2 h3z1
  have hz_le_Xn : z ≤ ⌊X⌋₊ := by
    have h1 : ((3 * z + 1 : ℕ) : ℝ) ≤ 3 * X := by
      have : 3 * z + 1 ≤ ⌊3 * X⌋₊ := h3z1.symm ▸ hkept
      exact (by exact_mod_cast this : ((3 * z + 1 : ℕ) : ℝ) ≤ (⌊3 * X⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have h2 : (z : ℝ) ≤ X := by push_cast at h1; linarith
    exact Nat.le_floor h2
  have hstep_id : 3 * ((z : ℝ) - 1) =
      (2 : ℝ) ^ v * ((x : ℝ) - 1) + ((2 : ℝ) ^ v - 4) := by
    have hr : (3 : ℝ) * (z : ℝ) + 1 = (2 : ℝ) ^ v * (x : ℝ) := by exact_mod_cast h3z1
    linarith
  have hb1_ge10 : (10 : ℝ) ≤ (b : ℝ) - 1 := by
    have : (11 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb11
    linarith
  have hht_z_and_gt : (2 : ℝ) ^ ((h'.val : ℝ) / 4) * ((b : ℝ) - 1) ≤ (z : ℝ) - 1 ∧ b < z := by
    have h2_74_gt3 : (3 : ℝ) < (2 : ℝ) ^ (7 / 4 : ℝ) :=
      lt_trans (by norm_num) two_rpow_seven_fourths_gt_ten_thirds
    by_cases hv2 : 2 ≤ v
    · have h2v_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ v := by
        have : 4 ≤ 2 ^ v := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hv2)
        exact_mod_cast this
      have h3z_ge : (2 : ℝ) ^ v * ((2 : ℝ) ^ ((h.val : ℝ) / 4) * ((b : ℝ) - 1)) ≤ 3 * ((z : ℝ) - 1) := by
        have := mul_le_mul_of_nonneg_left hht (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) v)
        linarith
      have hpow_eq : (2 : ℝ) ^ v * (2 : ℝ) ^ ((h.val : ℝ) / 4) =
          (2 : ℝ) ^ (7 / 4 : ℝ) * (2 : ℝ) ^ (((h.val : ℝ) + 4 * (v : ℝ) - 7) / 4) := by
        rw [← Real.rpow_natCast (2 : ℝ) v, ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have hh'_le_real : (h'.val : ℝ) ≤ (h.val : ℝ) + 4 * (v : ℝ) - 7 := by
        have h1 : h'.val ≤ h.val + 4 * v - 7 := Nat.min_le_right 24 _
        have h2 : h'.val + 7 ≤ h.val + 4 * v := by omega
        have h3 : (h'.val : ℝ) + 7 ≤ (h.val : ℝ) + 4 * (v : ℝ) := by exact_mod_cast h2
        linarith
      have hpow_ge_h' : (2 : ℝ) ^ ((h'.val : ℝ) / 4) ≤
          (2 : ℝ) ^ (((h.val : ℝ) + 4 * (v : ℝ) - 7) / 4) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((h'.val : ℝ) / 4) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have hgt_real : 3 * ((2 : ℝ) ^ ((h'.val : ℝ) / 4) * ((b : ℝ) - 1)) <
          3 * ((z : ℝ) - 1) := by
        have hstep1 : 3 * ((2 : ℝ) ^ ((h'.val : ℝ) / 4) * ((b : ℝ) - 1)) <
            (2 : ℝ) ^ (7 / 4 : ℝ) * ((2 : ℝ) ^ ((h'.val : ℝ) / 4) * ((b : ℝ) - 1)) :=
          mul_lt_mul_of_pos_right h2_74_gt3 (by positivity)
        have hstep2 : (2 : ℝ) ^ (7 / 4 : ℝ) * ((2 : ℝ) ^ ((h'.val : ℝ) / 4) * ((b : ℝ) - 1)) ≤
            (2 : ℝ) ^ (7 / 4 : ℝ) * ((2 : ℝ) ^ (((h.val : ℝ) + 4 * (v : ℝ) - 7) / 4) * ((b : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpow_ge_h' (by linarith))
            (Real.rpow_pos_of_pos (by norm_num) _).le
        have hrew : (2 : ℝ) ^ v * ((2 : ℝ) ^ ((h.val : ℝ) / 4) * ((b : ℝ) - 1)) =
            (2 : ℝ) ^ (7 / 4 : ℝ) * ((2 : ℝ) ^ (((h.val : ℝ) + 4 * (v : ℝ) - 7) / 4) * ((b : ℝ) - 1)) := by
          rw [← mul_assoc, hpow_eq, mul_assoc]
        linarith
      have hbz_r : (b : ℝ) < (z : ℝ) := by
        have : 3 * ((b : ℝ) - 1) ≤ 3 * ((2 : ℝ) ^ ((h'.val : ℝ) / 4) * ((b : ℝ) - 1)) := by
          nlinarith
        linarith
      exact ⟨by linarith, by exact_mod_cast hbz_r⟩
    · have hv_eq1 : v = 1 := by omega
      subst hv_eq1
      have hh3 : 3 ≤ h.val := by
        unfold cap24FirstV at hv_ge; omega
      have hh'_eq : h'.val = h.val - 3 := by
        dsimp only [h', cap24NextH]; have := h.isLt; omega
      have h3z_ge : 2 * ((2 : ℝ) ^ ((h.val : ℝ) / 4) * ((b : ℝ) - 1)) - 2 ≤ 3 * ((z : ℝ) - 1) := by
        rw [pow_one] at hstep_id; linarith
      have hpow_eq : (2 : ℝ) * (2 : ℝ) ^ ((h.val : ℝ) / 4) =
          (2 : ℝ) ^ (7 / 4 : ℝ) * (2 : ℝ) ^ ((h'.val : ℝ) / 4) := by
        have hh_cast : (h.val : ℝ) = (h'.val : ℝ) + 3 := by
          have : h.val = h'.val + 3 := by omega
          exact_mod_cast this
        calc (2 : ℝ) * (2 : ℝ) ^ ((h.val : ℝ) / 4)
            = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (((h'.val : ℝ) + 3) / 4) := by
                rw [Real.rpow_one, hh_cast]
          _ = (2 : ℝ) ^ (1 + ((h'.val : ℝ) + 3) / 4) := (Real.rpow_add (by norm_num) _ _).symm
          _ = (2 : ℝ) ^ (7 / 4 + (h'.val : ℝ) / 4) := by congr 1; ring
          _ = (2 : ℝ) ^ (7 / 4 : ℝ) * (2 : ℝ) ^ ((h'.val : ℝ) / 4) :=
                Real.rpow_add (by norm_num) _ _
      have hpow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((h'.val : ℝ) / 4) :=
        Real.one_le_rpow (by norm_num) (by positivity)
      have h103 := two_rpow_seven_fourths_gt_ten_thirds
      have hgt_real : 3 * ((2 : ℝ) ^ ((h'.val : ℝ) / 4) * ((b : ℝ) - 1)) < 3 * ((z : ℝ) - 1) := by
        have hprod_ge10 : (10 : ℝ) ≤ (2 : ℝ) ^ ((h'.val : ℝ) / 4) * ((b : ℝ) - 1) := by nlinarith
        have hmul := mul_lt_mul_of_pos_right h103 (by linarith : (0 : ℝ) < (2 : ℝ) ^ ((h'.val : ℝ) / 4) * ((b : ℝ) - 1))
        have hrew : 2 * ((2 : ℝ) ^ ((h.val : ℝ) / 4) * ((b : ℝ) - 1)) =
            (2 : ℝ) ^ (7 / 4 : ℝ) * ((2 : ℝ) ^ ((h'.val : ℝ) / 4) * ((b : ℝ) - 1)) := by
          rw [← mul_assoc, hpow_eq, mul_assoc]
        linarith
      have hbz_r : (b : ℝ) < (z : ℝ) := by
        have : 3 * ((b : ℝ) - 1) ≤ 3 * ((2 : ℝ) ^ ((h'.val : ℝ) / 4) * ((b : ℝ) - 1)) := by nlinarith
        linarith
      exact ⟨by linarith, by exact_mod_cast hbz_r⟩
  refine ⟨hz2, hmod3, hht_z_and_gt.2.le, hht_z_and_gt.1, ?_, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, hUz]; exact hhit
  · intro i hi
    cases i with
    | zero => simpa using hht_z_and_gt.2
    | succ i => rw [Function.iterate_succ_apply, hUz]; exact hgt i (by omega)
  · intro i hi
    cases i with
    | zero => simpa using hz_le_Xn
    | succ i => rw [Function.iterate_succ_apply, hUz]; exact hle i (by omega)

private theorem cap24_tree_fuel_ind {k V : ℕ} {s : ℝ} (hs : 0 < s)
    (W : Fin 25 → Fin (3 ^ k) → ℝ) {S m_star : ℝ}
    (hS : 0 < S) (hm_nn : 0 ≤ m_star)
    (hW_bounds : ∀ (h : Fin 25) (r : Fin (3 ^ k)), 0 ≤ W h r ∧ W h r ≤ S)
    (hW_row : ∀ (h : Fin 25) (x : ℕ), x % 2 = 1 → x % 3 ≠ 0 →
      W h ⟨x % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ + m_star ≤
        ∑ v ∈ Finset.Icc (cap24FirstV h) V,
          if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then
            ((2 : ℝ) ^ v / 3) ^ (-s) *
              W (cap24NextH h v)
                ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩
          else 0)
    {b : ℕ} {X : ℝ} (hb11 : 11 ≤ b) (hX_pos : 0 < X) :
    ∀ fuel : ℕ, ∀ d x h, cap24Inv b ⌊X⌋₊ d x h → d + fuel = ⌊X⌋₊ →
      (∀ n ∈ cap24TreeFinset V ⌊3 * X⌋₊ fuel x h,
        1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧
        ∃ r : ℕ, collatzOddAccel^[r] n = x ∧
          collatzOddAccel^[r + d] n = b ∧ ∀ i < r + d, b < collatzOddAccel^[i] n) ∧
      (X / (x : ℝ)) ^ s *
          W h ⟨x % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ ≤
        (((1 + (2 : ℝ) ^ (-(2 * s))) / (1 - (2 : ℝ) ^ (-(6 * s)))) * S) *
          ((cap24TreeFinset V ⌊3 * X⌋₊ fuel x h).card : ℝ) := by
  have hQ_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  let Cs : ℝ := ((1 + (2 : ℝ) ^ (-(2 * s))) / (1 - (2 : ℝ) ^ (-(6 * s)))) * S
  intro fuel
  induction fuel with
  | zero =>
    intro d x h hInv hsum
    exact absurd (cap24_inv_d_lt hb11 hInv) (by omega)
  | succ fuel ih =>
    intro d x h hInv hsum
    have ⟨hx2, hx3, hbx, _, hhit, hgt, hle⟩ := hInv
    let X3 : ℕ := ⌊3 * X⌋₊
    let K := (Finset.Icc (cap24FirstV h) V).filter (fun v =>
      (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 ∧ 2 ^ v * x ≤ X3)
    let chSet : ℕ → Finset ℕ := fun v =>
      cap24TreeFinset V X3 fuel ((2 ^ v * x - 1) / 3) (cap24NextH h v)
    have hch_ih : ∀ v ∈ K,
        (∀ n ∈ chSet v,
          1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧
          ∃ r : ℕ, collatzOddAccel^[r] n = (2 ^ v * x - 1) / 3 ∧
            collatzOddAccel^[r + (d + 1)] n = b ∧ ∀ i < r + (d + 1), b < collatzOddAccel^[i] n) ∧
        (X / (((2 ^ v * x - 1) / 3 : ℕ) : ℝ)) ^ s *
            W (cap24NextH h v)
              ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ ≤
          Cs * ((chSet v).card : ℝ) := by
      intro v hv
      have hv1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1
      have hv2 := (Finset.mem_filter.mp hv).2
      exact ih (d + 1) ((2 ^ v * x - 1) / 3) (cap24NextH h v)
        (cap24_child_inv hb11 hX_pos hInv hv1.1 hv2.1 hv2.2.1 hv2.2.2) (by omega)
    have hmem_all : ∀ n ∈ cap24TreeFinset V X3 (fuel + 1) x h,
        1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧
        ∃ r : ℕ, collatzOddAccel^[r] n = x ∧
          collatzOddAccel^[r + d] n = b ∧ ∀ i < r + d, b < collatzOddAccel^[i] n := by
      intro n hn
      simp only [cap24TreeFinset, Finset.mem_insert, Finset.mem_biUnion] at hn
      rcases hn with hnx | ⟨v, hvK, hnch⟩
      · rw [hnx]
        have hx_le_X : (x : ℝ) ≤ X :=
          le_trans (by exact_mod_cast hle 0 (Nat.zero_le d)) (Nat.floor_le hX_pos.le)
        exact ⟨by omega, hx_le_X, hx2, hx3, 0, rfl, by simpa using hhit, by simpa using hgt⟩
      · obtain ⟨hn1, hnX, hn2, hn3, r, hr_z, hr_b, hr_gt⟩ := (hch_ih v hvK).1 n hnch
        have hv2 := (Finset.mem_filter.mp hvK).2
        have h3z1 : 3 * ((2 ^ v * x - 1) / 3) + 1 = 2 ^ v * x := by omega
        have hUz : collatzOddAccel ((2 ^ v * x - 1) / 3) = x := collatzOddAccel_of_lift hx2 h3z1
        refine ⟨hn1, hnX, hn2, hn3, r + 1, ?_, by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hr_b,
          by simpa [Nat.add_assoc, Nat.add_comm 1 d] using hr_gt⟩
        rw [Function.iterate_succ_apply', hr_z, hUz]
    have hx_not_mem : x ∉ K.biUnion chSet := by
      intro hxmem
      obtain ⟨v, hvK, hxv⟩ := Finset.mem_biUnion.mp hxmem
      obtain ⟨_, _, _, _, r, _, _, hr_gt⟩ := (hch_ih v hvK).1 x hxv
      have := hr_gt d (by omega)
      rw [hhit] at this; omega
    have hdisj : Set.PairwiseDisjoint (K : Set ℕ) chSet := by
      intro v1 hv1 v2 hv2 hne
      change Disjoint (chSet v1) (chSet v2)
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      obtain ⟨_, _, _, _, r1, hr1_z, hr1_b, hr1_gt⟩ := (hch_ih v1 hv1).1 n hn1
      obtain ⟨_, _, _, _, r2, hr2_z, hr2_b, hr2_gt⟩ := (hch_ih v2 hv2).1 n hn2
      have hr_eq : r1 = r2 := by
        by_contra hne_r
        rcases lt_or_gt_of_ne hne_r with hlt | hlt
        · have := hr2_gt (r1 + (d + 1)) (by omega)
          rw [hr1_b] at this; omega
        · have := hr1_gt (r2 + (d + 1)) (by omega)
          rw [hr2_b] at this; omega
      subst hr_eq
      have hz_eq : (2 ^ v1 * x - 1) / 3 = (2 ^ v2 * x - 1) / 3 := hr1_z.symm.trans hr2_z
      have h1mod := (Finset.mem_filter.mp hv1).2.1
      have h2mod := (Finset.mem_filter.mp hv2).2.1
      have hpow_eq : 2 ^ v1 * x = 2 ^ v2 * x := by omega
      have hx_pos_nat : 0 < x := by omega
      have h2eq : 2 ^ v1 = 2 ^ v2 := Nat.eq_of_mul_eq_mul_right hx_pos_nat hpow_eq
      exact hne (Nat.pow_right_injective (by decide : 1 < 2) h2eq)
    have hcard_eq : (cap24TreeFinset V X3 (fuel + 1) x h).card =
        1 + ∑ v ∈ K, (chSet v).card := by
      show (insert x (K.biUnion chSet)).card = 1 + ∑ v ∈ K, (chSet v).card
      rw [Finset.card_insert_of_notMem hx_not_mem, Finset.card_biUnion hdisj]
      omega
    let O := (Finset.Icc (cap24FirstV h) V).filter (fun v =>
      (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 ∧ ¬ 2 ^ v * x ≤ X3)
    let term : ℕ → ℝ := fun v =>
      ((2 : ℝ) ^ v / 3) ^ (-s) *
        W (cap24NextH h v) ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
    have hrow_split : W h ⟨x % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ ≤
        (∑ v ∈ K, term v) + ∑ v ∈ O, term v := by
      have hraw : W h ⟨x % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ + m_star ≤
          ∑ v ∈ Finset.Icc (cap24FirstV h) V,
            if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then term v else 0 :=
        hW_row h x hx2 hx3
      have h1 : ∑ v ∈ Finset.Icc (cap24FirstV h) V,
            (if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then term v else 0) =
          ∑ v ∈ (Finset.Icc (cap24FirstV h) V).filter (fun v =>
              (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0), term v := by
        rw [Finset.sum_filter]
      have hpart : (Finset.Icc (cap24FirstV h) V).filter (fun v =>
            (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0) = K ∪ O := by
        ext v
        simp only [K, O, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro ⟨hvI, h1, h3⟩
          by_cases hle3 : 2 ^ v * x ≤ X3
          · exact Or.inl ⟨hvI, h1, h3, hle3⟩
          · exact Or.inr ⟨hvI, h1, h3, hle3⟩
        · rintro (⟨hvI, h1, h3, _⟩ | ⟨hvI, h1, h3, _⟩) <;> exact ⟨hvI, h1, h3⟩
      have hKO_disj : Disjoint K O := by
        rw [Finset.disjoint_left]
        intro v hv1 hv2
        exact (Finset.mem_filter.mp hv2).2.2.2 (Finset.mem_filter.mp hv1).2.2.2
      rw [h1, hpart, Finset.sum_union hKO_disj] at hraw
      linarith
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hXx_pos : 0 < (X / (x : ℝ)) ^ s := Real.rpow_pos_of_pos (div_pos hX_pos hx_pos) _
    have hkept_bound : (X / (x : ℝ)) ^ s * ∑ v ∈ K, term v ≤
        Cs * ∑ v ∈ K, ((chSet v).card : ℝ) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun v hv => ?_
      have hv2 := (Finset.mem_filter.mp hv).2
      have h3z1 : 3 * ((2 ^ v * x - 1) / 3) + 1 = 2 ^ v * x := by omega
      have hz_lt : (((2 ^ v * x - 1) / 3 : ℕ) : ℝ) < ((2 : ℝ) ^ v / 3) * (x : ℝ) := by
        have hr : (3 : ℝ) * (((2 ^ v * x - 1) / 3 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ v * (x : ℝ) := by
          exact_mod_cast h3z1
        linarith
      have hz_pos : (0 : ℝ) < (((2 ^ v * x - 1) / 3 : ℕ) : ℝ) := by
        have hv1 : 1 ≤ v := le_trans (le_max_left _ _) (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
        have hmul : 2 * 11 ≤ 2 ^ v * x :=
          Nat.mul_le_mul (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv1))
            (le_trans hb11 hbx)
        have : 1 ≤ (2 ^ v * x - 1) / 3 := by omega
        exact_mod_cast this
      have hpow_le : (X / (x : ℝ)) ^ s * ((2 : ℝ) ^ v / 3) ^ (-s) ≤
          (X / (((2 ^ v * x - 1) / 3 : ℕ) : ℝ)) ^ s := by
        have heq : (X / (x : ℝ)) ^ s * ((2 : ℝ) ^ v / 3) ^ (-s) =
            (X / (((2 : ℝ) ^ v / 3) * (x : ℝ))) ^ s := by
          rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity),
            ← Real.mul_rpow (by positivity) (by positivity)]
          congr 1; field_simp
        rw [heq]
        exact Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left hX_pos.le hz_pos hz_lt.le) hs.le
      calc (X / (x : ℝ)) ^ s * term v
          = ((X / (x : ℝ)) ^ s * ((2 : ℝ) ^ v / 3) ^ (-s)) *
              W (cap24NextH h v) ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ := by
            dsimp only [term]; ring
        _ ≤ (X / (((2 ^ v * x - 1) / 3 : ℕ) : ℝ)) ^ s *
              W (cap24NextH h v) ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ :=
            mul_le_mul_of_nonneg_right hpow_le (hW_bounds _ _).1
        _ ≤ Cs * ((chSet v).card : ℝ) := (hch_ih v hv).2
    have homit_bound : (X / (x : ℝ)) ^ s * ∑ v ∈ O, term v ≤ Cs := by
      have ho := cap24_omitted_tail_le (V := V) (h := h) hs hx3 hX_pos hS
        (fun v => W (cap24NextH h v) ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩)
        (fun v => (hW_bounds _ _).2)
      have hinv_cancel : (X / (x : ℝ)) ^ s * ((x : ℝ) / X) ^ s = 1 := by
        rw [← Real.mul_rpow (by positivity) (by positivity),
          show (X / (x : ℝ)) * ((x : ℝ) / X) = 1 by field_simp [hx_pos.ne', hX_pos.ne'],
          Real.one_rpow]
      calc (X / (x : ℝ)) ^ s * ∑ v ∈ O, term v
          ≤ (X / (x : ℝ)) ^ s * (Cs * ((x : ℝ) / X) ^ s) :=
            mul_le_mul_of_nonneg_left ho hXx_pos.le
        _ = Cs * ((X / (x : ℝ)) ^ s * ((x : ℝ) / X) ^ s) := by ring
        _ = Cs := by rw [hinv_cancel, mul_one]
    refine ⟨hmem_all, ?_⟩
    rw [hcard_eq, Nat.cast_add, Nat.cast_one, Nat.cast_sum, mul_add, mul_one]
    have hmul := mul_le_mul_of_nonneg_left hrow_split hXx_pos.le
    rw [mul_add] at hmul
    linarith

private theorem cap24_surplus_bump {k V : ℕ} {s : ℝ}
    (W : Fin 25 → Fin (3 ^ k) → ℝ) {S m_star : ℝ}
    (hS : 0 < S) (hm_nn : 0 ≤ m_star)
    (hW_bounds : ∀ (h : Fin 25) (r : Fin (3 ^ k)), 0 ≤ W h r ∧ W h r ≤ S)
    (hW_row : ∀ (h : Fin 25) (x : ℕ), x % 2 = 1 → x % 3 ≠ 0 →
      W h ⟨x % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ + m_star ≤
        ∑ v ∈ Finset.Icc (cap24FirstV h) V,
          if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then
            ((2 : ℝ) ^ v / 3) ^ (-s) *
              W (cap24NextH h v)
                ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩
          else 0)
    (hV42 : V ≤ 42) (hmS : m_star ≤ S) :
    let eps : ℝ := m_star / (42 * S)
    ∀ (h : Fin 25) (x : ℕ), x % 2 = 1 → x % 3 ≠ 0 →
      W h ⟨x % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ ≤
        ∑ v ∈ Finset.Icc (cap24FirstV h) V,
          if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then
            ((2 : ℝ) ^ v / 3) ^ (-(s + eps)) *
              W (cap24NextH h v)
                ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩
          else 0 := by
  have hQ_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  intro eps h x hx2 hx3
  have heps_nn : 0 ≤ eps := div_nonneg hm_nn (by positivity)
  have h42eps_le1 : 42 * eps ≤ 1 := by
    dsimp only [eps]
    have : 42 * (m_star / (42 * S)) = m_star / S := by field_simp [hS.ne']
    rw [this, div_le_one hS]; exact hmS
  have h2_le : (2 : ℝ) ^ (42 * eps) ≤ 1 + m_star / S := by
    have h1 := two_rpow_le_one_add (by positivity : 0 ≤ 42 * eps) h42eps_le1
    have heq : 42 * eps = m_star / S := by dsimp only [eps]; field_simp [hS.ne']
    rw [← heq]; exact h1
  have hraw := hW_row h x hx2 hx3
  have hW_le_S := (hW_bounds h ⟨x % 3 ^ k, Nat.mod_lt _ hQ_pos⟩).2
  have hscale : W h ⟨x % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ * (2 : ℝ) ^ (42 * eps) ≤
      W h ⟨x % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ + m_star := by
    have h1 := mul_le_mul_of_nonneg_left h2_le (hW_bounds h ⟨x % 3 ^ k, Nat.mod_lt _ hQ_pos⟩).1
    rw [mul_add, mul_one] at h1
    have h2 : W h ⟨x % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ * (m_star / S) ≤ m_star := by
      rw [mul_div_assoc', div_le_iff₀ hS, mul_comm m_star S]
      exact mul_le_mul_of_nonneg_right hW_le_S hm_nn
    linarith
  have hterm_ge : ∀ v ∈ Finset.Icc (cap24FirstV h) V,
      (if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then
        ((2 : ℝ) ^ v / 3) ^ (-s) *
          W (cap24NextH h v) ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
      else 0) ≤
      (2 : ℝ) ^ (42 * eps) *
        (if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then
          ((2 : ℝ) ^ v / 3) ^ (-(s + eps)) *
            W (cap24NextH h v) ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
        else 0) := by
    intro v hv
    split_ifs
    · have hlam_le : ((2 : ℝ) ^ v / 3) ^ eps ≤ (2 : ℝ) ^ (42 * eps) := by
        have h1 : (2 : ℝ) ^ v / 3 ≤ (2 : ℝ) ^ (42 : ℕ) := by
          have : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ (42 : ℕ) :=
            pow_le_pow_right₀ (by norm_num) (le_trans (Finset.mem_Icc.mp hv).2 hV42)
          linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) v]
        calc ((2 : ℝ) ^ v / 3) ^ eps
            ≤ ((2 : ℝ) ^ (42 : ℕ)) ^ eps := Real.rpow_le_rpow (by positivity) h1 heps_nn
          _ = (2 : ℝ) ^ (42 * eps) := by
              rw [← Real.rpow_natCast (2 : ℝ) 42, ← Real.rpow_mul (by norm_num)]; congr 1
      have hsplit : ((2 : ℝ) ^ v / 3) ^ (-s) =
          ((2 : ℝ) ^ v / 3) ^ eps * ((2 : ℝ) ^ v / 3) ^ (-(s + eps)) := by
        rw [← Real.rpow_add (by positivity)]; congr 1; ring
      rw [hsplit, mul_assoc]
      exact mul_le_mul_of_nonneg_right hlam_le
        (mul_nonneg (Real.rpow_pos_of_pos (by positivity) _).le (hW_bounds _ _).1)
    · simp
  have hsum_le := Finset.sum_le_sum hterm_ge
  rw [← Finset.mul_sum] at hsum_le
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (42 * eps) := Real.rpow_pos_of_pos (by norm_num) _
  have hcomb : (2 : ℝ) ^ (42 * eps) * W h ⟨x % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ ≤
      (2 : ℝ) ^ (42 * eps) *
        ∑ v ∈ Finset.Icc (cap24FirstV h) V,
          if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then
            ((2 : ℝ) ^ v / 3) ^ (-(s + eps)) *
              W (cap24NextH h v) ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
          else 0 := by
    rw [mul_comm ((2 : ℝ) ^ (42 * eps))]
    exact (hscale.trans hraw).trans hsum_le
  exact le_of_mul_le_mul_left hcomb h2pos

/-- **Theorem 11 Classical Inverse-Tree Count from Atomic Row Inequalities & Surplus Bump
(Paper 4, Theorem 11 / U4):**
For ANY positive exponent `s > 0`, requires ONLY positivity, uniform upper bound `W h r ≤ S`,
**height-0 lower bound** `w0 ≤ W 0 r` (not all heights), and the shared-lift row inequality
with surplus `m_star ≥ 0` at exponent `s`:
1. *Tree count:* For every odd unit root `b ≥ 11` and every real `X ≥ b`, there exists a finite
   set `T : Finset ℕ` of distinct odd units `n ≤ ⌊X⌋₊` whose odd-accelerated `T_3` orbits enter
   `[1, b]` at `b` (staying strictly `> b` beforehand) with
   `(T.card : ℝ) ≥ ((1 - 2^{-6s}) / (1 + 2^{-2s})) (w0 / S) (X / b)^s`, and whenever `s ≥ 7/8`
   (including the classical certificate `s = 7/8`), `(T.card : ℝ) ≥ (13 w0 / (18 S)) (X / b)^s`.
2. *Surplus exponent bump:* Whenever `V ≤ 42` and `m_star ≤ S`, the same weights certify
   `s' = s + m_star / (42 * S)` with zero surplus (`λ_v^{-s'} W' ≥ W`). -/
theorem cap24_tree_count_from_row_inequalities {k V : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s)
    (W : Fin 25 → Fin (3 ^ k) → ℝ) {w0 S m_star : ℝ}
    (hw0 : 0 < w0) (hS : 0 < S) (hm_nn : 0 ≤ m_star)
    (hW_bounds : ∀ (h : Fin 25) (r : Fin (3 ^ k)), 0 ≤ W h r ∧ W h r ≤ S)
    (hW_h0 : ∀ r : Fin (3 ^ k), r.val % 3 ≠ 0 → w0 ≤ W (0 : Fin 25) r)
    (hW_row : ∀ (h : Fin 25) (x : ℕ), x % 2 = 1 → x % 3 ≠ 0 →
      W h ⟨x % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ + m_star ≤
        ∑ v ∈ Finset.Icc (cap24FirstV h) V,
          if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then
            ((2 : ℝ) ^ v / 3) ^ (-s) *
              W (cap24NextH h v)
                ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩
          else 0) :
    (∀ (b : ℕ) (X : ℝ), 11 ≤ b → b % 2 = 1 → b % 3 ≠ 0 → (b : ℝ) ≤ X →
      ∃ T : Finset ℕ,
        (∀ n ∈ T, 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧
          ∃ d : ℕ, collatzOddAccel^[d] n = b ∧ ∀ i < d, b < collatzOddAccel^[i] n) ∧
        ((1 - (2 : ℝ) ^ (-(6 * s))) / (1 + (2 : ℝ) ^ (-(2 * s)))) * (w0 / S) *
            (X / (b : ℝ)) ^ s ≤ (T.card : ℝ) ∧
        ((7 / 8 : ℝ) ≤ s →
          (13 * w0 / (18 * S)) * (X / (b : ℝ)) ^ s ≤ (T.card : ℝ))) ∧
    (V ≤ 42 → m_star ≤ S →
      let eps : ℝ := m_star / (42 * S)
      ∀ (h : Fin 25) (x : ℕ), x % 2 = 1 → x % 3 ≠ 0 →
        W h ⟨x % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ ≤
          ∑ v ∈ Finset.Icc (cap24FirstV h) V,
            if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then
              ((2 : ℝ) ^ v / 3) ^ (-(s + eps)) *
                W (cap24NextH h v)
                  ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩
            else 0) := by
  have hQ_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  let Cs : ℝ := ((1 + (2 : ℝ) ^ (-(2 * s))) / (1 - (2 : ℝ) ^ (-(6 * s)))) * S
  have h1m26_pos : 0 < 1 - (2 : ℝ) ^ (-(6 * s)) :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have h1p22_pos : 0 < 1 + (2 : ℝ) ^ (-(2 * s)) :=
    add_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)
  have hCs_pos : 0 < Cs := mul_pos (div_pos h1p22_pos h1m26_pos) hS
  constructor
  · intro b X hb11 hb2 hb3 hbX
    have hX_pos : 0 < X := lt_of_lt_of_le (by exact_mod_cast (by omega : 0 < b)) hbX
    let Xn : ℕ := ⌊X⌋₊
    let X3 : ℕ := ⌊3 * X⌋₊
    have hb_le_Xn : b ≤ Xn := Nat.le_floor hbX
    have hInv0 : cap24Inv b Xn 0 b (0 : Fin 25) :=
      ⟨hb2, hb3, le_rfl, by simp, rfl, fun _ hi => by omega, fun i hi => by
        have : i = 0 := by omega
        subst this; exact hb_le_Xn⟩
    obtain ⟨hmem, hcount⟩ :=
      cap24_tree_fuel_ind hs W hS hm_nn hW_bounds hW_row hb11 hX_pos Xn 0 b (0 : Fin 25)
        hInv0 (Nat.zero_add Xn)
    have hmain_lb : ((1 - (2 : ℝ) ^ (-(6 * s))) / (1 + (2 : ℝ) ^ (-(2 * s)))) * (w0 / S) *
          (X / (b : ℝ)) ^ s ≤
        ((cap24TreeFinset V X3 Xn b (0 : Fin 25)).card : ℝ) := by
      have hmod3_Q : (b % 3 ^ k) % 3 = b % 3 := Nat.mod_mod_of_dvd b (dvd_pow_self 3 (by omega))
      have hw0_le : w0 ≤ W (0 : Fin 25) ⟨b % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ :=
        hW_h0 _ (by change (b % 3 ^ k) % 3 ≠ 0; rwa [hmod3_Q])
      have hXb_pos : 0 < (X / (b : ℝ)) ^ s :=
        Real.rpow_pos_of_pos (div_pos hX_pos (by exact_mod_cast (by omega : 0 < b))) _
      have h1 : (X / (b : ℝ)) ^ s * w0 ≤
          Cs * ((cap24TreeFinset V X3 Xn b (0 : Fin 25)).card : ℝ) :=
        (mul_le_mul_of_nonneg_left hw0_le hXb_pos.le).trans hcount
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hCs_pos.le)
      have hl : Cs⁻¹ * ((X / (b : ℝ)) ^ s * w0) =
          ((1 - (2 : ℝ) ^ (-(6 * s))) / (1 + (2 : ℝ) ^ (-(2 * s)))) * (w0 / S) * (X / (b : ℝ)) ^ s := by
        dsimp only [Cs]; field_simp [hS.ne', h1m26_pos.ne', h1p22_pos.ne']
      have hr : Cs⁻¹ * (Cs * ((cap24TreeFinset V X3 Xn b (0 : Fin 25)).card : ℝ)) =
          ((cap24TreeFinset V X3 Xn b (0 : Fin 25)).card : ℝ) := by field_simp [hCs_pos.ne']
      linarith
    refine ⟨cap24TreeFinset V X3 Xn b (0 : Fin 25), fun n hn => ?_, hmain_lb, fun hs78 => ?_⟩
    · obtain ⟨hn1, hnX, hn2, hn3, r, _, hr_b, hr_gt⟩ := hmem n hn
      exact ⟨hn1, hnX, hn2, hn3, r, by simpa using hr_b, by simpa using hr_gt⟩
    · have ht_le : (2 : ℝ) ^ (-(2 * s)) ≤ 3 / 10 := by
        have h1 : (2 : ℝ) ^ (-(2 * s)) ≤ (2 : ℝ) ^ (-(7 / 4 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        exact h1.trans two_rpow_neg_seven_fourths_lt_three_tenths.le
      have ht_pos : 0 < (2 : ℝ) ^ (-(2 * s)) := Real.rpow_pos_of_pos (by norm_num) _
      have h6eq : (2 : ℝ) ^ (-(6 * s)) = ((2 : ℝ) ^ (-(2 * s))) ^ 3 := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(2 * s))) 3, ← Real.rpow_mul (by norm_num)]
        congr 1; push_cast; ring
      have h1318 : (13 / 18 : ℝ) ≤ (1 - (2 : ℝ) ^ (-(6 * s))) / (1 + (2 : ℝ) ^ (-(2 * s))) := by
        rw [div_le_div_iff₀ (by norm_num) h1p22_pos, h6eq]
        have hcub : ((2 : ℝ) ^ (-(2 * s))) ^ 3 ≤ (3 / 10 : ℝ) ^ 3 :=
          pow_le_pow_left₀ ht_pos.le ht_le 3
        linarith
      have hXb_nn : 0 ≤ (X / (b : ℝ)) ^ s := Real.rpow_nonneg (by positivity) _
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1318 (div_nonneg hw0.le hS.le)) hXb_nn
      linarith [show (13 / 18 : ℝ) * (w0 / S) * (X / (b : ℝ)) ^ s =
          (13 * w0 / (18 * S)) * (X / (b : ℝ)) ^ s by ring]
  · intro hV42 hmS
    exact cap24_surplus_bump W hS hm_nn hW_bounds hW_row hV42 hmS

private theorem unrestricted_deriv_term_bound {s : ℝ} (hs_lo : (1 / 2 : ℝ) ≤ s) (hs_hi : s ≤ 1)
    {v : ℕ} (hv : 2 ≤ v) :
    ((3 : ℝ) / (2 : ℝ) ^ v) ^ s - ((3 : ℝ) / (2 : ℝ) ^ v) ^ (1 : ℝ) ≤
      (1 - s) * (2 * (v : ℝ) * ((3 : ℝ) / 4) ^ v) := by
  set a : ℝ := (3 : ℝ) / (2 : ℝ) ^ v
  have ha_pos : 0 < a := by positivity
  have ha_lt1 : a < 1 := by
    dsimp only [a]
    rw [div_lt_one (pow_pos (by norm_num) v)]
    have : 4 ≤ 2 ^ v := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hv)
    have hr : (4 : ℝ) ≤ (2 : ℝ) ^ v := by exact_mod_cast this
    linarith
  have h1msub : 1 - a ^ (1 - s) ≤ (1 - s) * (-Real.log a) := by
    have h1 := Real.add_one_le_exp ((1 - s) * Real.log a)
    have ha_pow : a ^ (1 - s) = Real.exp ((1 - s) * Real.log a) := by
      rw [Real.rpow_def_of_pos ha_pos, mul_comm]
    linarith
  have hfac : a ^ s - a ^ (1 : ℝ) = a ^ s * (1 - a ^ (1 - s)) := by
    rw [mul_sub, mul_one, ← Real.rpow_add ha_pos, add_sub_cancel]
  have has_le_half : a ^ s ≤ a ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge ha_pos ha_lt1.le hs_lo
  have hahalf_le : a ^ (1 / 2 : ℝ) ≤ 2 * ((3 : ℝ) / 4) ^ v := by
    have hsq : (a ^ (1 / 2 : ℝ)) ^ (2 : ℕ) ≤ (2 * ((3 : ℝ) / 4) ^ v) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ha_pos.le,
        show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one, mul_pow]
      dsimp only [a]
      rw [div_eq_mul_inv, show ((2 : ℝ) ^ v)⁻¹ = ((1 / 2 : ℝ) ^ v) by rw [one_div, inv_pow],
        ← pow_mul, show ((3 : ℝ) / 4) ^ (v * 2) = (((3 : ℝ) / 4) ^ 2) ^ v by rw [mul_comm, pow_mul]]
      have hbase : (1 / 2 : ℝ) ^ v ≤ (((3 : ℝ) / 4) ^ 2) ^ v :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) v
      have h34 : (3 : ℝ) ≤ (2 : ℝ) ^ 2 := by norm_num
      exact mul_le_mul h34 hbase (by positivity) (by norm_num)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
  have hlog_le : -Real.log a ≤ (v : ℝ) := by
    have hln2_lt1 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have h := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    dsimp only [a]
    rw [Real.log_div (by norm_num) (pow_pos (by norm_num) v).ne', Real.log_pow]
    have hln3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hv_pos : (0 : ℝ) < (v : ℝ) := by exact_mod_cast (by omega : 0 < v)
    nlinarith
  rw [hfac]
  calc a ^ s * (1 - a ^ (1 - s))
      ≤ a ^ s * ((1 - s) * (-Real.log a)) :=
        mul_le_mul_of_nonneg_left h1msub (Real.rpow_pos_of_pos ha_pos _).le
    _ ≤ (2 * ((3 : ℝ) / 4) ^ v) * ((1 - s) * (v : ℝ)) :=
        mul_le_mul (has_le_half.trans hahalf_le)
          (mul_le_mul_of_nonneg_left hlog_le (by linarith))
          (mul_nonneg (by linarith) (by
            have : Real.log a < 0 := Real.log_neg ha_pos ha_lt1
            linarith))
          (by positivity)
    _ = (1 - s) * (2 * (v : ℝ) * ((3 : ℝ) / 4) ^ v) := by ring

private theorem sum_two_mul_v_three_fourths_le_24 (N : ℕ) :
    ∑ j ∈ Finset.range N, 2 * ((j + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ (j + 1) =
      24 - (6 * (N : ℝ) + 24) * ((3 : ℝ) / 4) ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    push_cast
    ring

private def tree5Level (V : ℕ) : ℕ → Finset ℕ
  | 0 => {5}
  | d + 1 =>
      (tree5Level V d).biUnion fun x =>
        ((Finset.Icc 1 V).filter (fun v =>
            (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0)).image
          fun v => (2 ^ v * x - 1) / 3

private theorem dyadic_rpow_sum_le {s : ℝ} (hs_gt1 : 1 < s) (T : Finset ℕ)
    (hT_pos : ∀ z ∈ T, 1 ≤ z) :
    ∑ z ∈ T, (z : ℝ) ^ (-s) ≤ 1 / (1 - (2 : ℝ) ^ (1 - s)) := by
  have h2_1ms_lt1 : (2 : ℝ) ^ (1 - s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1m2_1ms_pos : 0 < 1 - (2 : ℝ) ^ (1 - s) := sub_pos.mpr h2_1ms_lt1
  by_cases hneT : T.Nonempty
  · let Zmax : ℕ := T.max' hneT
    let K : ℕ := Nat.log 2 Zmax + 1
    have hcov : T ⊆ (Finset.range K).biUnion fun m => Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)) := by
      intro z hz
      have hz1 := hT_pos z hz
      have hzle : z ≤ Zmax := Finset.le_max' T z hz
      let m := Nat.log 2 z
      refine Finset.mem_biUnion.mpr ⟨m, Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Nat.log_mono_right hzle)), Finset.mem_Ico.mpr
        ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) z⟩⟩
    have hblock : ∀ m : ℕ, ∑ z ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (z : ℝ) ^ (-s) ≤
        ((2 : ℝ) ^ (1 - s)) ^ m := by
      intro m
      have hterm : ∀ z ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)),
          (z : ℝ) ^ (-s) ≤ ((2 : ℝ) ^ m) ^ (-s) := by
        intro z hz
        have hge : (2 : ℝ) ^ m ≤ (z : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hz).1
        exact Real.rpow_le_rpow_of_nonpos (pow_pos (by norm_num) m) hge (by linarith)
      calc ∑ z ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (z : ℝ) ^ (-s)
          ≤ ∑ _z ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), ((2 : ℝ) ^ m) ^ (-s) :=
            Finset.sum_le_sum hterm
        _ = ((Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1))).card : ℝ) * ((2 : ℝ) ^ m) ^ (-s) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ = (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ (-s) := by
            rw [Nat.card_Ico, pow_succ', show 2 * 2 ^ m - 2 ^ m = 2 ^ m by omega]; push_cast; rfl
        _ = ((2 : ℝ) ^ (1 - s)) ^ m := by
            rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (1 - s)) m,
              ← Real.rpow_mul (by norm_num)]
            congr 1; ring
    calc ∑ z ∈ T, (z : ℝ) ^ (-s)
        ≤ ∑ z ∈ (Finset.range K).biUnion (fun m => Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1))),
            (z : ℝ) ^ (-s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hcov
            (fun z _ _ => Real.rpow_nonneg (Nat.cast_nonneg z) _)
      _ ≤ ∑ m ∈ Finset.range K, ∑ z ∈ Finset.Ico (2 ^ m : ℕ) (2 ^ (m + 1)), (z : ℝ) ^ (-s) :=
          sum_biUnion_le_t11 (fun z => Real.rpow_nonneg (Nat.cast_nonneg z) _)
      _ ≤ ∑ m ∈ Finset.range K, ((2 : ℝ) ^ (1 - s)) ^ m :=
          Finset.sum_le_sum fun m _ => hblock m
      _ ≤ ((2 : ℝ) ^ (1 - s)) ^ 0 / (1 - (2 : ℝ) ^ (1 - s)) := by
          rw [Finset.range_eq_Ico]
          exact geom_sum_Ico_le_of_lt_one (Real.rpow_pos_of_pos (by norm_num) _).le h2_1ms_lt1
      _ = 1 / (1 - (2 : ℝ) ^ (1 - s)) := by rw [pow_zero]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hneT, Finset.sum_empty]
    exact one_div_nonneg.mpr h1m2_1ms_pos.le

private theorem unrestricted_operator_gt_one_false {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs_gt1 : 1 < s)
    (W : Fin (3 ^ k) → ℝ)
    (hW_pos : ∀ r : Fin (3 ^ k), r.val % 3 ≠ 0 → 0 < W r)
    (hW_zero : ∀ r : Fin (3 ^ k), r.val % 3 = 0 → W r = 0)
    (hW_le : ∀ x : Fin (3 * 3 ^ k), x.val % 3 ≠ 0 →
      W ⟨x.val % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ ≤
        unrestrictedOp k s W x)
    {M w_min : ℝ} (hM_pos : 0 < M) (hwmin_pos : 0 < w_min)
    (hW_le_M : ∀ r : Fin (3 ^ k), W r ≤ M)
    (hW_ge_min : ∀ r : Fin (3 ^ k), r.val % 3 ≠ 0 → w_min ≤ W r) :
    False := by
  have hQ_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  have h3Q_pos : 0 < 3 * 3 ^ k := by omega
  have h3_dvd_Q : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have hmod3_Q : ∀ n : ℕ, (n % 3 ^ k) % 3 = n % 3 := fun n => Nat.mod_mod_of_dvd n h3_dvd_Q
  have hW_nn : ∀ r : Fin (3 ^ k), 0 ≤ W r := fun r => by
    by_cases hr : r.val % 3 = 0
    · rw [hW_zero r hr]
    · exact (hW_pos r hr).le
  have hs_pos : 0 < s := by linarith
  have h2ms_pos : 0 < (2 : ℝ) ^ (-s) := Real.rpow_pos_of_pos (by norm_num) _
  have h2ms_lt1 : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h2_1ms_lt1 : (2 : ℝ) ^ (1 - s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have h1m2_1ms_pos : 0 < 1 - (2 : ℝ) ^ (1 - s) := sub_pos.mpr h2_1ms_lt1
  let r5 : Fin (3 ^ k) := ⟨5 % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
  have hr5_unit : r5.val % 3 ≠ 0 := by
    dsimp only [r5]; rw [hmod3_Q]; decide
  have hW5_pos : 0 < W r5 := hW_pos r5 hr5_unit
  -- Choose `N` exceeding `2 * 5^s * M / (W r5 * (1 - 2^(1 - s)))`
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (2 * (5 : ℝ) ^ s * M / (W r5 * (1 - (2 : ℝ) ^ (1 - s))))
  let δ : ℝ := 1 / (2 * ((N + 1 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := by positivity
  -- Choose uniform valuation cutoff `V` so the omitted tail of `unrestrictedOp` is `≤ δ * w_min`
  have hex_V : ∃ V : ℕ, (3 : ℝ) ^ s * M * ((2 : ℝ) ^ (-s)) ^ (V + 1) / (1 - (2 : ℝ) ^ (-s)) ≤
      δ * w_min := by
    have h2s_gt1 : (1 : ℝ) < (2 : ℝ) ^ s := Real.one_lt_rpow (by norm_num) hs_pos
    obtain ⟨V, hV⟩ := exists_nat_gt
      (((3 : ℝ) ^ s * M / ((1 - (2 : ℝ) ^ (-s)) * (δ * w_min))) / ((2 : ℝ) ^ s - 1))
    refine ⟨V, ?_⟩
    have hbern : 1 + ((V + 1 : ℕ) : ℝ) * ((2 : ℝ) ^ s - 1) ≤ ((2 : ℝ) ^ s) ^ (V + 1) :=
      bernoulli_ge_one_add_t11 h2s_gt1 (V + 1)
    have h2pow_gt : (3 : ℝ) ^ s * M / ((1 - (2 : ℝ) ^ (-s)) * (δ * w_min)) ≤
        ((2 : ℝ) ^ s) ^ (V + 1) := by
      have h1 : (3 : ℝ) ^ s * M / ((1 - (2 : ℝ) ^ (-s)) * (δ * w_min)) <
          (V : ℝ) * ((2 : ℝ) ^ s - 1) :=
        (div_lt_iff₀ (by linarith : 0 < (2 : ℝ) ^ s - 1)).mp hV
      push_cast at hbern; linarith
    have hinv_eq : ((2 : ℝ) ^ (-s)) ^ (V + 1) = (((2 : ℝ) ^ s) ^ (V + 1))⁻¹ := by
      rw [Real.rpow_neg (by norm_num), inv_pow]
    have hden1 : 0 < 1 - (2 : ℝ) ^ (-s) := sub_pos.mpr h2ms_lt1
    have hpos_pow : 0 < ((2 : ℝ) ^ s) ^ (V + 1) := pow_pos (by positivity) _
    have hprod_le : (3 : ℝ) ^ s * M ≤ ((2 : ℝ) ^ s) ^ (V + 1) * ((1 - (2 : ℝ) ^ (-s)) * (δ * w_min)) :=
      (div_le_iff₀ (mul_pos hden1 (mul_pos hδ_pos hwmin_pos))).mp h2pow_gt
    rw [hinv_eq, div_le_iff₀ hden1, ← div_eq_mul_inv, div_le_iff₀ hpos_pow]
    linarith [show ((2 : ℝ) ^ s) ^ (V + 1) * ((1 - (2 : ℝ) ^ (-s)) * (δ * w_min)) =
        δ * w_min * (1 - (2 : ℝ) ^ (-s)) * ((2 : ℝ) ^ s) ^ (V + 1) by ring]
  obtain ⟨V, hV_tail⟩ := hex_V
  -- Truncated one-step inequality `(1 - δ) W(x % Q) ≤ ∑_{v ∈ [1, V]} eligible (3/2^v)^s W(...)`
  have htrunc : ∀ x : ℕ, x % 3 ≠ 0 →
      (1 - δ) * W ⟨x % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ ≤
        ∑ v ∈ (Finset.Icc 1 V).filter (fun v =>
            (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0),
          ((3 : ℝ) / (2 : ℝ) ^ v) ^ s *
            W ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ := by
    intro x hx3
    let xf : Fin (3 * 3 ^ k) := ⟨x % (3 * 3 ^ k), Nat.mod_lt _ h3Q_pos⟩
    have hxf3 : xf.val % 3 ≠ 0 := by
      dsimp only [xf]; rw [Nat.mod_mod_of_dvd x (dvd_mul_right 3 _)]; exact hx3
    have hxfQ : xf.val % 3 ^ k = x % 3 ^ k := Nat.mod_mod_of_dvd x (dvd_mul_left (3 ^ k) 3)
    have hraw := hW_le xf hxf3
    have hfin_eq : (⟨xf.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ : Fin (3 ^ k)) =
        ⟨x % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ := Fin.ext hxfQ
    rw [hfin_eq] at hraw
    let f : ℕ → ℝ := fun j =>
      let v := j + 1
      if (2 ^ v * xf.val) % 3 = 1 then
        ((3 : ℝ) / (2 : ℝ) ^ v) ^ s *
          W ⟨((2 ^ v * xf.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
      else 0
    have hf_nn : ∀ j, 0 ≤ f j := fun j => by
      dsimp only [f]; split_ifs
      · exact mul_nonneg (Real.rpow_pos_of_pos (by positivity) _).le (hW_nn _)
      · exact le_rfl
    have hf_dom : ∀ j, f j ≤ ((3 : ℝ) ^ s * M * (2 : ℝ) ^ (-s)) * ((2 : ℝ) ^ (-s)) ^ j := by
      intro j
      dsimp only [f]; split_ifs
      · have hpow : ((3 : ℝ) / (2 : ℝ) ^ (j + 1)) ^ s =
            (3 : ℝ) ^ s * (2 : ℝ) ^ (-s) * ((2 : ℝ) ^ (-s)) ^ j := by
          rw [Real.div_rpow (by norm_num) (pow_nonneg (by norm_num) _), div_eq_mul_inv,
            ← Real.rpow_neg (pow_nonneg (by norm_num) _), ← Real.rpow_natCast (2 : ℝ) (j + 1),
            ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) j,
            ← Real.rpow_mul (by norm_num), mul_assoc ((3 : ℝ) ^ s),
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 2; push_cast; ring
        rw [hpow]
        exact (mul_le_mul_of_nonneg_left (hW_le_M _) (by positivity :
          0 ≤ (3 : ℝ) ^ s * (2 : ℝ) ^ (-s) * ((2 : ℝ) ^ (-s)) ^ j)).trans_eq (by ring)
      · positivity
    have hf_sum : Summable f :=
      Summable.of_nonneg_of_le hf_nn hf_dom
        ((summable_geometric_of_lt_one h2ms_pos.le h2ms_lt1).mul_left _)
    have hsplit : unrestrictedOp k s W xf = (∑ j ∈ Finset.range V, f j) + ∑' j, f (j + V) :=
      (hf_sum.sum_add_tsum_nat_add V).symm
    have htail_le : ∑' j, f (j + V) ≤ δ * w_min := by
      have hdom_tail : ∀ j, f (j + V) ≤
          ((3 : ℝ) ^ s * M * ((2 : ℝ) ^ (-s)) ^ (V + 1)) * ((2 : ℝ) ^ (-s)) ^ j := by
        intro j
        have h1 := hf_dom (j + V)
        have h2 : ((3 : ℝ) ^ s * M * (2 : ℝ) ^ (-s)) * ((2 : ℝ) ^ (-s)) ^ (j + V) =
            ((3 : ℝ) ^ s * M * ((2 : ℝ) ^ (-s)) ^ (V + 1)) * ((2 : ℝ) ^ (-s)) ^ j := by
          rw [pow_add, pow_succ]; ring
        linarith
      have hsum_t := (summable_geometric_of_lt_one h2ms_pos.le h2ms_lt1).mul_left
        ((3 : ℝ) ^ s * M * ((2 : ℝ) ^ (-s)) ^ (V + 1))
      have hle := (hf_sum.comp_injective (fun a b hab => by dsimp only at hab; omega :
          Function.Injective (fun j : ℕ => j + V))).tsum_le_tsum hdom_tail hsum_t
      rw [tsum_mul_left, tsum_geometric_of_lt_one h2ms_pos.le h2ms_lt1, ← div_eq_mul_inv] at hle
      exact hle.trans hV_tail
    have hhead_eq : ∑ j ∈ Finset.range V, f j =
        ∑ v ∈ (Finset.Icc 1 V).filter (fun v =>
            (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0),
          ((3 : ℝ) / (2 : ℝ) ^ v) ^ s *
            W ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ := by
      have hshift : Finset.Icc 1 V = (Finset.range V).map (addLeftEmbedding 1) := by
        ext v; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨v - 1, by omega, by omega⟩
        · rintro ⟨j, hj, rfl⟩; omega
      rw [Finset.sum_filter, hshift, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [f]
      have h1j : (addLeftEmbedding 1) j = j + 1 := by simp [add_comm]
      simp only [h1j]
      have hmod3_eq : (2 ^ (j + 1) * xf.val) % 3 = (2 ^ (j + 1) * x) % 3 := by
        dsimp only [xf]
        rw [Nat.mul_mod, Nat.mod_mod_of_dvd x (dvd_mul_right 3 _), ← Nat.mul_mod]
      rw [hmod3_eq]
      by_cases h1 : (2 ^ (j + 1) * x) % 3 = 1
      · simp only [h1, ↓reduceIte, true_and]
        have hchild_eq : ((2 ^ (j + 1) * xf.val - 1) / 3) % 3 ^ k =
            ((2 ^ (j + 1) * x - 1) / 3) % 3 ^ k := by
          have hmod3Q : (2 ^ (j + 1) * xf.val) % (3 * 3 ^ k) =
              (2 ^ (j + 1) * x) % (3 * 3 ^ k) := by
            dsimp only [xf]; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          have h1f : (2 ^ (j + 1) * xf.val) % 3 = 1 := hmod3_eq.trans h1
          have hd1 : 2 ^ (j + 1) * xf.val = 3 * ((2 ^ (j + 1) * xf.val - 1) / 3) + 1 := by omega
          have hd2 : 2 ^ (j + 1) * x = 3 * ((2 ^ (j + 1) * x - 1) / 3) + 1 := by omega
          have hquot_mod : ∀ a : ℕ, (3 * a + 1) % (3 * 3 ^ k) = 3 * (a % 3 ^ k) + 1 := by
            intro a
            have hq : a = 3 ^ k * (a / 3 ^ k) + a % 3 ^ k := (Nat.div_add_mod a (3 ^ k)).symm
            have hlt : 3 * (a % 3 ^ k) + 1 < 3 * 3 ^ k := by
              have := Nat.mod_lt a hQ_pos; omega
            conv_lhs => rw [hq]
            rw [show 3 * (3 ^ k * (a / 3 ^ k) + a % 3 ^ k) + 1 =
                (3 * (a % 3 ^ k) + 1) + (3 * 3 ^ k) * (a / 3 ^ k) by ring,
              Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
          rw [hd1, hd2, hquot_mod, hquot_mod] at hmod3Q
          omega
        have hfin_c : (⟨((2 ^ (j + 1) * xf.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ : Fin (3 ^ k)) =
            ⟨((2 ^ (j + 1) * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ := Fin.ext hchild_eq
        rw [hfin_c]
        by_cases h3 : ((2 ^ (j + 1) * x - 1) / 3) % 3 = 0
        · have hz0 : W ⟨((2 ^ (j + 1) * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ = 0 :=
            hW_zero _ (by change (((2 ^ (j + 1) * x - 1) / 3) % 3 ^ k) % 3 = 0; rw [hmod3_Q]; exact h3)
          simp [h3, hz0]
        · simp [h3]
      · simp [h1]
    have hw_ge : w_min ≤ W ⟨x % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ :=
      hW_ge_min _ (by change (x % 3 ^ k) % 3 ≠ 0; rwa [hmod3_Q])
    rw [hsplit, hhead_eq] at hraw
    nlinarith
  -- Properties of `tree5Level V d`: odd units, exact hitting time `d` to `5`, and weighted sum bound
  have hU5 : collatzOddAccel 5 = 1 := by decide
  have hU1 : collatzOddAccel 1 = 1 := by decide
  have hU5_pos_ne5 : ∀ m : ℕ, 1 ≤ m → collatzOddAccel^[m] 5 ≠ 5 := by
    intro m hm
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [Function.iterate_succ_apply, hU5]
    have hfix : ∀ r : ℕ, collatzOddAccel^[r] 1 = 1 := by
      intro r; induction r with
      | zero => rfl
      | succ r ihr => rw [Function.iterate_succ_apply', ihr, hU1]
    rw [hfix]; decide
  have hlevel : ∀ d : ℕ,
      (∀ z ∈ tree5Level V d, 1 ≤ z ∧ z % 2 = 1 ∧ z % 3 ≠ 0 ∧
        collatzOddAccel^[d] z = 5 ∧ ∀ i < d, collatzOddAccel^[i] z ≠ 5) ∧
      (1 - δ) ^ d * W r5 ≤
        ∑ z ∈ tree5Level V d, ((5 : ℝ) / (z : ℝ)) ^ s *
          W ⟨z % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun z hz => ?_, ?_⟩
      · simp only [tree5Level, Finset.mem_singleton] at hz; subst hz
        exact ⟨by decide, rfl, by decide, rfl, fun _ hi => by omega⟩
      · simp [tree5Level, r5]
    | succ d ih =>
      obtain ⟨hprop, hsum_d⟩ := ih
      have hprop_succ : ∀ z ∈ tree5Level V (d + 1), 1 ≤ z ∧ z % 2 = 1 ∧ z % 3 ≠ 0 ∧
          collatzOddAccel^[d + 1] z = 5 ∧ ∀ i < d + 1, collatzOddAccel^[i] z ≠ 5 := by
        intro z hz
        simp only [tree5Level, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
          Finset.mem_Icc] at hz
        obtain ⟨x, hxL, v, ⟨⟨hv1, _⟩, hmod1, hmod3⟩, rfl⟩ := hz
        obtain ⟨hx1, hx2, _, hx_hit, _⟩ := hprop x hxL
        set z' := (2 ^ v * x - 1) / 3
        have h3z1 : 3 * z' + 1 = 2 ^ v * x := by omega
        have hz2 : z' % 2 = 1 := by
          obtain ⟨w, hw⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
          rw [hw, pow_succ', mul_assoc] at h3z1; omega
        have hz1 : 1 ≤ z' := by omega
        have hUz : collatzOddAccel z' = x := collatzOddAccel_of_lift hx2 h3z1
        have hz_hit : collatzOddAccel^[d + 1] z' = 5 := by
          rw [Function.iterate_succ_apply, hUz, hx_hit]
        refine ⟨hz1, hz2, hmod3, hz_hit, fun i hi heq => ?_⟩
        have h5eq : collatzOddAccel^[d + 1 - i] 5 = 5 := by
          conv_lhs => rw [← heq]
          rw [← Function.iterate_add_apply, show d + 1 - i + i = d + 1 by omega, hz_hit]
        exact hU5_pos_ne5 (d + 1 - i) (by omega) h5eq
      -- Disjointness across parents `x ∈ tree5Level V d` and across `v ∈ [1, V]`
      let chImg : ℕ → Finset ℕ := fun x =>
        ((Finset.Icc 1 V).filter (fun v =>
            (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0)).image
          fun v => (2 ^ v * x - 1) / 3
      have hdisj_x : Set.PairwiseDisjoint (tree5Level V d : Set ℕ) chImg := by
        intro x1 hx1 x2 hx2 hne
        change Disjoint (chImg x1) (chImg x2)
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        obtain ⟨v1, hv1, rfl⟩ := Finset.mem_image.mp hz1
        obtain ⟨v2, hv2, heq⟩ := Finset.mem_image.mp hz2
        have h1 := (Finset.mem_filter.mp hv1).2.1
        have h2 := (Finset.mem_filter.mp hv2).2.1
        have h3_1 : 3 * ((2 ^ v1 * x1 - 1) / 3) + 1 = 2 ^ v1 * x1 := by omega
        have h3_2 : 3 * ((2 ^ v2 * x2 - 1) / 3) + 1 = 2 ^ v2 * x2 := by omega
        have hU1' : collatzOddAccel ((2 ^ v1 * x1 - 1) / 3) = x1 :=
          collatzOddAccel_of_lift (hprop x1 hx1).2.1 h3_1
        have hU2' : collatzOddAccel ((2 ^ v2 * x2 - 1) / 3) = x2 :=
          collatzOddAccel_of_lift (hprop x2 hx2).2.1 h3_2
        exact hne (hU1'.symm.trans (by rw [← heq, hU2']))
      refine ⟨hprop_succ, ?_⟩
      have h1mδ_nn : 0 ≤ 1 - δ := by
        dsimp only [δ]
        have : (2 : ℝ) ≤ 2 * ((N + 1 : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
          linarith
        have := one_div_le_one_div_of_le (by norm_num) this
        linarith
      calc (1 - δ) ^ (d + 1) * W r5
          = (1 - δ) * ((1 - δ) ^ d * W r5) := by rw [pow_succ]; ring
        _ ≤ (1 - δ) * ∑ x ∈ tree5Level V d, ((5 : ℝ) / (x : ℝ)) ^ s *
              W ⟨x % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ :=
            mul_le_mul_of_nonneg_left hsum_d h1mδ_nn
        _ = ∑ x ∈ tree5Level V d, ((5 : ℝ) / (x : ℝ)) ^ s *
              ((1 - δ) * W ⟨x % 3 ^ k, Nat.mod_lt _ hQ_pos⟩) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ ≤ ∑ x ∈ tree5Level V d, ((5 : ℝ) / (x : ℝ)) ^ s *
              ∑ v ∈ (Finset.Icc 1 V).filter (fun v =>
                  (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0),
                ((3 : ℝ) / (2 : ℝ) ^ v) ^ s *
                  W ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ := by
            refine Finset.sum_le_sum fun x hx =>
              mul_le_mul_of_nonneg_left (htrunc x (hprop x hx).2.2.1)
                (Real.rpow_nonneg (by positivity) _)
        _ ≤ ∑ x ∈ tree5Level V d,
              ∑ z ∈ chImg x, ((5 : ℝ) / (z : ℝ)) ^ s * W ⟨z % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ := by
            refine Finset.sum_le_sum fun x hx => ?_
            have hx1 := (hprop x hx).1
            have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx1
            have hinj_v : Set.InjOn (fun v => (2 ^ v * x - 1) / 3)
                (((Finset.Icc 1 V).filter (fun v =>
                  (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0)) : Set ℕ) := by
              intro v1 hv1 v2 hv2 heq
              dsimp only at heq
              have h1 := (Finset.mem_filter.mp hv1).2.1
              have h2 := (Finset.mem_filter.mp hv2).2.1
              have hpow : 2 ^ v1 * x = 2 ^ v2 * x := by omega
              exact Nat.pow_right_injective (by decide : 1 < 2)
                (Nat.eq_of_mul_eq_mul_right (by omega) hpow)
            rw [Finset.sum_image hinj_v, Finset.mul_sum]
            refine Finset.sum_le_sum fun v hv => ?_
            have h1 := (Finset.mem_filter.mp hv).2.1
            have h3z1 : 3 * ((2 ^ v * x - 1) / 3) + 1 = 2 ^ v * x := by omega
            have hz_pos_nat : 1 ≤ (2 ^ v * x - 1) / 3 := by
              have hv1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hv).1).1
              have hge2 : 2 * 1 ≤ 2 ^ v * x :=
                Nat.mul_le_mul (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv1)) hx1
              omega
            have hz_pos : (0 : ℝ) < (((2 ^ v * x - 1) / 3 : ℕ) : ℝ) := by exact_mod_cast hz_pos_nat
            have hratio : ((5 : ℝ) / (x : ℝ)) * ((3 : ℝ) / (2 : ℝ) ^ v) ≤
                (5 : ℝ) / (((2 ^ v * x - 1) / 3 : ℕ) : ℝ) := by
              have hr : (3 : ℝ) * (((2 ^ v * x - 1) / 3 : ℕ) : ℝ) + 1 = (2 : ℝ) ^ v * (x : ℝ) := by
                exact_mod_cast h3z1
              rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hx_pos (pow_pos (by norm_num) v)) hz_pos,
                mul_comm (x : ℝ) ((2 : ℝ) ^ v)]
              linarith
            have hpow_le : ((5 : ℝ) / (x : ℝ)) ^ s * ((3 : ℝ) / (2 : ℝ) ^ v) ^ s ≤
                ((5 : ℝ) / (((2 ^ v * x - 1) / 3 : ℕ) : ℝ)) ^ s := by
              rw [← Real.mul_rpow (by positivity) (by positivity)]
              exact Real.rpow_le_rpow (by positivity) hratio hs_pos.le
            calc ((5 : ℝ) / (x : ℝ)) ^ s * (((3 : ℝ) / (2 : ℝ) ^ v) ^ s *
                  W ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩)
                = (((5 : ℝ) / (x : ℝ)) ^ s * ((3 : ℝ) / (2 : ℝ) ^ v) ^ s) *
                  W ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ := by ring
              _ ≤ ((5 : ℝ) / (((2 ^ v * x - 1) / 3 : ℕ) : ℝ)) ^ s *
                  W ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ :=
                  mul_le_mul_of_nonneg_right hpow_le (hW_nn _)
        _ = ∑ z ∈ tree5Level V (d + 1),
              ((5 : ℝ) / (z : ℝ)) ^ s * W ⟨z % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ :=
            (Finset.sum_biUnion hdisj_x).symm
  -- Disjointness across levels `d ∈ Finset.range (N + 1)`
  have hdisj_levels : Set.PairwiseDisjoint (Finset.range (N + 1) : Set ℕ) (tree5Level V) := by
    intro d1 _ d2 _ hne
    change Disjoint (tree5Level V d1) (tree5Level V d2)
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact (hlevel d2).1 z hz2 |>.2.2.2.2 d1 hlt ((hlevel d1).1 z hz1).2.2.2.1
    · exact (hlevel d1).1 z hz1 |>.2.2.2.2 d2 hlt ((hlevel d2).1 z hz2).2.2.2.1
  let T_all : Finset ℕ := (Finset.range (N + 1)).biUnion (tree5Level V)
  have hT_pos : ∀ z ∈ T_all, 1 ≤ z := fun z hz => by
    obtain ⟨d, _, hzd⟩ := Finset.mem_biUnion.mp hz
    exact ((hlevel d).1 z hzd).1
  -- Finite dyadic condensation bound `∑ z ∈ T_all, (z : ℝ)^(-s) ≤ 1 / (1 - 2^(1 - s))`
  have hT_sum : ∑ z ∈ T_all, ((z : ℝ) ^ (-s)) ≤ 1 / (1 - (2 : ℝ) ^ (1 - s)) :=
    dyadic_rpow_sum_le hs_gt1 T_all hT_pos
  -- Bernoulli lower bound `(1 - δ)^d ≥ 1/2` for all `d ≤ N`
  have hbern_neg : ∀ d : ℕ, d ≤ N → (1 / 2 : ℝ) ≤ (1 - δ) ^ d := by
    have hind_b : ∀ d : ℕ, 1 - (d : ℝ) * δ ≤ (1 - δ) ^ d := by
      intro d; induction d with
      | zero => simp
      | succ d ihd =>
        have h1m : 0 ≤ 1 - δ := by
          dsimp only [δ]
          have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
          have hle : 1 / (2 * ((N + 1 : ℕ) : ℝ)) ≤ 1 / 2 :=
            one_div_le_one_div_of_le (by norm_num) (by linarith)
          linarith
        rw [pow_succ]; push_cast
        have h1 := mul_le_mul_of_nonneg_right ihd h1m
        have hrem : 0 ≤ (d : ℝ) * (δ * δ) :=
          mul_nonneg (Nat.cast_nonneg d) (mul_nonneg hδ_pos.le hδ_pos.le)
        have heq : (1 - (d : ℝ) * δ) * (1 - δ) =
            1 - ((d : ℝ) + 1) * δ + (d : ℝ) * (δ * δ) := by ring
        linarith
    intro d hd
    have h1 := hind_b d
    have h2 : (d : ℝ) * δ ≤ 1 / 2 := by
      dsimp only [δ]
      have hd_le : (d : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : d ≤ N + 1)
      have hden_pos : (0 : ℝ) < 2 * ((N + 1 : ℕ) : ℝ) := by positivity
      rw [mul_one_div, div_le_div_iff₀ hden_pos (by norm_num)]
      linarith
    linarith
  have hsum_all : (((N + 1 : ℕ) : ℝ) / 2) * W r5 ≤ 5 ^ s * M / (1 - (2 : ℝ) ^ (1 - s)) := by
    have h1 : (((N + 1 : ℕ) : ℝ) / 2) * W r5 ≤
        ∑ d ∈ Finset.range (N + 1), (1 - δ) ^ d * W r5 := by
      calc (((N + 1 : ℕ) : ℝ) / 2) * W r5
          = ∑ _d ∈ Finset.range (N + 1), (1 / 2 : ℝ) * W r5 := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ ∑ d ∈ Finset.range (N + 1), (1 - δ) ^ d * W r5 :=
            Finset.sum_le_sum fun d hd =>
              mul_le_mul_of_nonneg_right (hbern_neg d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))) hW5_pos.le
    have h2 : ∑ d ∈ Finset.range (N + 1),
          ∑ z ∈ tree5Level V d, ((5 : ℝ) / (z : ℝ)) ^ s * W ⟨z % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ ≤
        5 ^ s * M * ∑ z ∈ T_all, (z : ℝ) ^ (-s) := by
      rw [← Finset.sum_biUnion hdisj_levels, Finset.mul_sum]
      refine Finset.sum_le_sum fun z hz => ?_
      have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hT_pos z hz
      have heq : ((5 : ℝ) / (z : ℝ)) ^ s = 5 ^ s * (z : ℝ) ^ (-s) := by
        rw [Real.div_rpow (by norm_num) hz_pos.le, div_eq_mul_inv, Real.rpow_neg hz_pos.le]
      rw [heq]
      calc 5 ^ s * (z : ℝ) ^ (-s) * W ⟨z % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
          ≤ 5 ^ s * (z : ℝ) ^ (-s) * M :=
            mul_le_mul_of_nonneg_left (hW_le_M _) (by positivity)
        _ = 5 ^ s * M * (z : ℝ) ^ (-s) := by ring
    have h3 := mul_le_mul_of_nonneg_left hT_sum (by positivity : 0 ≤ (5 : ℝ) ^ s * M)
    rw [mul_one_div] at h3
    exact h1.trans ((Finset.sum_le_sum fun d _ => (hlevel d).2).trans (h2.trans h3))
  have hcontra : (N : ℝ) * (W r5 * (1 - (2 : ℝ) ^ (1 - s))) <
      (((N + 1 : ℕ) : ℝ)) * (W r5 * (1 - (2 : ℝ) ^ (1 - s))) := by
    push_cast; rw [add_mul, one_mul]; linarith [mul_pos hW5_pos h1m2_1ms_pos]
  have hN_mul : 2 * (5 : ℝ) ^ s * M < (N : ℝ) * (W r5 * (1 - (2 : ℝ) ^ (1 - s))) :=
    (div_lt_iff₀ (mul_pos hW5_pos h1m2_1ms_pos)).mp hN_gt
  have hsum_mul : (((N + 1 : ℕ) : ℝ)) * (W r5 * (1 - (2 : ℝ) ^ (1 - s))) ≤ 2 * (5 : ℝ) ^ s * M := by
    have hmul := mul_le_mul_of_nonneg_right hsum_all h1m2_1ms_pos.le
    rw [div_mul_cancel₀ _ h1m2_1ms_pos.ne'] at hmul
    linarith [show (((N + 1 : ℕ) : ℝ) / 2) * W r5 * (1 - (2 : ℝ) ^ (1 - s)) =
        (1 / 2 : ℝ) * (((N + 1 : ℕ) : ℝ) * (W r5 * (1 - (2 : ℝ) ^ (1 - s)))) by ring]
  linarith

/-- **Reserve-Free Transfer-Operator Ceiling on Feasible Exponents `s ≤ 1 - 1 / (48 k 3^k)`
(Paper 4, Theorem 11 / U4):**
Directly from the concrete reserve-free operator `unrestrictedOp k s W` on `Fin (3 * 3^k)`
(without taking defect vector `R` or oscillation profile `ω` as inputs!), proves for every
`k ≥ 1` and every feasible exponent `s > 0` (the positive convergent domain of the transfer
series; `s ≤ 0` satisfies the scalar inequality `s ≤ 1 - 1 / (48 k 3^k)` directly without
evaluating the series) that admits an admissible weight table `W : Fin (3^k) → ℝ` — strictly
positive on unit residues (`r % 3 ≠ 0`), vanishing on multiples of `3`, and obeying
`W (x mod 3^k) ≤ unrestrictedOp k s W x` on all `2 * 3^k` unit lifts — that
`s ≤ 1 - 1 / (48 * k * 3^k)` (covering `0 < s < 1/2`, `1/2 ≤ s ≤ 1` via exact zero-sum defect
identity and derivative bound, and `s > 1` via the disjoint inverse tree rooted at `5`). -/
theorem unrestricted_operator_ceiling {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s)
    (W : Fin (3 ^ k) → ℝ)
    (hW_pos : ∀ r : Fin (3 ^ k), r.val % 3 ≠ 0 → 0 < W r)
    (hW_zero : ∀ r : Fin (3 ^ k), r.val % 3 = 0 → W r = 0)
    (hW_le : ∀ x : Fin (3 * 3 ^ k), x.val % 3 ≠ 0 →
      W ⟨x.val % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ ≤
        unrestrictedOp k s W x) :
    s ≤ 1 - 1 / (48 * (k : ℝ) * (3 : ℝ) ^ k) := by
  have _ := hs
  have hQ_pos : 0 < 3 ^ k := Nat.pow_pos (by decide)
  have h3Q_pos : 0 < 3 * 3 ^ k := by omega
  have h3_dvd_Q : 3 ∣ 3 ^ k := dvd_pow_self 3 (by omega)
  have hmod3_Q : ∀ n : ℕ, (n % 3 ^ k) % 3 = n % 3 := fun n => Nat.mod_mod_of_dvd n h3_dvd_Q
  have hW_nn : ∀ r : Fin (3 ^ k), 0 ≤ W r := fun r => by
    by_cases hr : r.val % 3 = 0
    · rw [hW_zero r hr]
    · exact (hW_pos r hr).le
  have h3k_ge3 : 3 ≤ 3 ^ k := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) hk)
  have h1_lt_Q : 1 < 3 ^ k := by omega
  -- Case 1: `s < 1 / 2`
  by_cases hs_lt_half : s < 1 / 2
  · have hden : (2 : ℝ) ≤ 48 * (k : ℝ) * (3 : ℝ) ^ k := by
      have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h3_r : (3 : ℝ) ≤ (3 : ℝ) ^ k := by exact_mod_cast h3k_ge3
      nlinarith
    have hinv : 1 / (48 * (k : ℝ) * (3 : ℝ) ^ k) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) hden
    linarith
  push Not at hs_lt_half
  -- Positive upper bound `M` and unit minimum `w_min`
  let Uset : Finset (Fin (3 ^ k)) := Finset.univ.filter (fun r => r.val % 3 ≠ 0)
  have hU_ne : Uset.Nonempty :=
    ⟨⟨1, h1_lt_Q⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show 1 % 3 ≠ 0; decide⟩⟩
  obtain ⟨r_max, hr_max_mem, hr_max_ge⟩ := Finset.exists_max_image Uset W hU_ne
  obtain ⟨r_min, hr_min_mem, hr_min_le⟩ := Finset.exists_min_image Uset W hU_ne
  let M : ℝ := W r_max
  let w_min : ℝ := W r_min
  have hM_pos : 0 < M := hW_pos r_max (Finset.mem_filter.mp hr_max_mem).2
  have hwmin_pos : 0 < w_min := hW_pos r_min (Finset.mem_filter.mp hr_min_mem).2
  have hW_le_M : ∀ r : Fin (3 ^ k), W r ≤ M := by
    intro r
    by_cases hr : r.val % 3 = 0
    · rw [hW_zero r hr]; exact hM_pos.le
    · exact hr_max_ge r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
  have hW_ge_min : ∀ r : Fin (3 ^ k), r.val % 3 ≠ 0 → w_min ≤ W r :=
    fun r hr => hr_min_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
  -- Case 2: `1 < s` (contradiction via disjoint inverse tree rooted at 5)
  by_cases hs_gt1 : 1 < s
  · exact False.elim (unrestricted_operator_gt_one_false hk hs_gt1 W hW_pos hW_zero hW_le
      hM_pos hwmin_pos hW_le_M hW_ge_min)
  -- Case 3: `1 / 2 ≤ s ≤ 1` (derive zero-sum defect, derivative lower bound, exact defect identity, apply Lemma 21)
  push Not at hs_gt1
  let W1 : Fin (3 ^ k) → ℝ := fun r => W r / M
  have hW1_nn : ∀ r, 0 ≤ W1 r := fun r => div_nonneg (hW_nn r) hM_pos.le
  have hW1_le1 : ∀ r, W1 r ≤ 1 := fun r => (div_le_one hM_pos).mpr (hW_le_M r)
  have hW1_max : W1 r_max = 1 := div_self hM_pos.ne'
  have hW1_zero : ∀ r : Fin (3 ^ k), r.val % 3 = 0 → W1 r = 0 := fun r hr => by
    dsimp only [W1]; rw [hW_zero r hr, zero_div]
  have hW1_le : ∀ x : Fin (3 * 3 ^ k), x.val % 3 ≠ 0 →
      W1 ⟨x.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ ≤ unrestrictedOp k s W1 x := by
    intro x hx3
    dsimp only [W1, unrestrictedOp]
    have h1 := div_le_div_of_nonneg_right (hW_le x hx3) hM_pos.le
    dsimp only [unrestrictedOp] at h1
    refine h1.trans_eq ?_
    rw [div_eq_mul_inv, mul_comm, ← tsum_mul_left]
    refine tsum_congr fun j => ?_
    split_ifs
    · rw [div_eq_mul_inv]; ring
    · ring
  let Rall : Fin (3 * 3 ^ k) → ℝ := fun x =>
    unrestrictedOp k 1 W1 x - W1 ⟨x.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
  -- Bijection between `Fin (2 * 3^k)` and unit lifts `{x : Fin (3 * 3^k) // x.val % 3 ≠ 0}`
  let liftOf : Fin (2 * 3 ^ k) → Fin (3 * 3 ^ k) := fun i =>
    ⟨3 * (i.val / 2) + i.val % 2 + 1, by have := i.isLt; omega⟩
  have hlift_unit : ∀ i : Fin (2 * 3 ^ k), (liftOf i).val % 3 ≠ 0 := by
    intro i; dsimp only [liftOf]; omega
  have hlift_inj : Function.Injective liftOf := by
    intro i1 i2 h
    have hv := congrArg Fin.val h
    dsimp only [liftOf] at hv
    exact Fin.ext (by omega)
  have hlift_surj : ∀ x : Fin (3 * 3 ^ k), x.val % 3 ≠ 0 → ∃ i : Fin (2 * 3 ^ k), liftOf i = x := by
    intro x hx3
    refine ⟨⟨2 * (x.val / 3) + (x.val % 3 - 1), by have := x.isLt; omega⟩, ?_⟩
    apply Fin.ext; dsimp only [liftOf]; omega
  let R : Fin (2 * 3 ^ k) → ℝ := fun i => Rall (liftOf i)
  -- Fixed-`v` bijection on `Fin (3 * 3^k)` for `unrestrictedOp`
  have hsum_v : ∀ v : ℕ,
      ∑ x : Fin (3 * 3 ^ k),
        (if (2 ^ v * x.val) % 3 = 1 then
          W1 ⟨((2 ^ v * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
        else 0) =
      ∑ z : Fin (3 ^ k), W1 z := by
    intro v
    have hcop : Nat.Coprime (2 ^ v) (3 * 3 ^ k) :=
      Nat.Coprime.pow_left v
        ((by decide : Nat.Coprime 2 3).mul_right ((by decide : Nat.Coprime 2 3).pow_right k))
    have hmul_inj : Function.Injective (fun x : Fin (3 * 3 ^ k) =>
        (⟨(2 ^ v * x.val) % (3 * 3 ^ k), Nat.mod_lt _ h3Q_pos⟩ : Fin (3 * 3 ^ k))) := by
      intro x1 x2 heq
      have hmod : 2 ^ v * x1.val ≡ 2 ^ v * x2.val [MOD 3 * 3 ^ k] := congrArg Fin.val heq
      have hxmod : x1.val ≡ x2.val [MOD 3 * 3 ^ k] := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
      exact Fin.ext (by
        change x1.val % (3 * 3 ^ k) = x2.val % (3 * 3 ^ k) at hxmod
        rwa [Nat.mod_eq_of_lt x1.isLt, Nat.mod_eq_of_lt x2.isLt] at hxmod)
    have hmul_surj : Function.Surjective (fun x : Fin (3 * 3 ^ k) =>
        (⟨(2 ^ v * x.val) % (3 * 3 ^ k), Nat.mod_lt _ h3Q_pos⟩ : Fin (3 * 3 ^ k))) :=
      Finite.injective_iff_surjective.mp hmul_inj
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun x _ => ⟨((2 ^ v * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
    · intro x1 hx1 x2 hx2 hchild
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      have hqeq : ((2 ^ v * x1.val - 1) / 3) % 3 ^ k = ((2 ^ v * x2.val - 1) / 3) % 3 ^ k :=
        congrArg Fin.val hchild
      have hmod_fn : ∀ a : ℕ, (2 ^ v * a) % 3 = 1 →
          (2 ^ v * a) % (3 * 3 ^ k) = 3 * (((2 ^ v * a - 1) / 3) % 3 ^ k) + 1 := by
        intro a ha
        set q := (2 ^ v * a - 1) / 3
        have hd : 2 ^ v * a = 3 * q + 1 := by omega
        have hq : q = 3 ^ k * (q / 3 ^ k) + q % 3 ^ k := (Nat.div_add_mod q (3 ^ k)).symm
        have hlt : 3 * (q % 3 ^ k) + 1 < 3 * 3 ^ k := by have := Nat.mod_lt q hQ_pos; omega
        conv_lhs => rw [hd, hq]
        rw [show 3 * (3 ^ k * (q / 3 ^ k) + q % 3 ^ k) + 1 =
            (3 * (q % 3 ^ k) + 1) + (3 * 3 ^ k) * (q / 3 ^ k) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
      exact hmul_inj (Fin.ext (by dsimp only; rw [hmod_fn x1.val h1, hmod_fn x2.val h2, hqeq]))
    · intro z _
      obtain ⟨x, hx⟩ := hmul_surj ⟨3 * z.val + 1, by have := z.isLt; omega⟩
      have hxval : (2 ^ v * x.val) % (3 * 3 ^ k) = 3 * z.val + 1 := congrArg Fin.val hx
      have hxdiv : 2 ^ v * x.val = 3 * (3 ^ k * (2 ^ v * x.val / (3 * 3 ^ k)) + z.val) + 1 := by
        have := (Nat.div_add_mod (2 ^ v * x.val) (3 * 3 ^ k)).symm
        rw [hxval] at this; linarith
      have hmod1 : (2 ^ v * x.val) % 3 = 1 := by omega
      have hqmod : ((2 ^ v * x.val - 1) / 3) % 3 ^ k = z.val := by
        have hq : (2 ^ v * x.val - 1) / 3 = 3 ^ k * (2 ^ v * x.val / (3 * 3 ^ k)) + z.val := by omega
        rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt z.isLt]
      exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmod1⟩, Fin.ext hqmod⟩
  -- 1. Zero sum: `∑ i : Fin (2 * 3^k), R i = 0`
  have hR_sum : ∑ i : Fin (2 * 3 ^ k), R i = 0 := by
    have hsum_R_eq : ∑ i : Fin (2 * 3 ^ k), R i = ∑ x : Fin (3 * 3 ^ k), Rall x := by
      have hzero_mult3 : ∀ x : Fin (3 * 3 ^ k), x.val % 3 = 0 → Rall x = 0 := by
        intro x hx0
        dsimp only [Rall, unrestrictedOp]
        have hW0 : W1 ⟨x.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ = 0 :=
          hW1_zero _ (by change (x.val % 3 ^ k) % 3 = 0; rw [hmod3_Q]; exact hx0)
        have hP0 : (∑' j : ℕ, if (2 ^ (j + 1) * x.val) % 3 = 1 then
            ((3 : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (1 : ℝ) *
              W1 ⟨((2 ^ (j + 1) * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ else 0) = 0 := by
          have hzero_j : ∀ j : ℕ, (if (2 ^ (j + 1) * x.val) % 3 = 1 then
              ((3 : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (1 : ℝ) *
                W1 ⟨((2 ^ (j + 1) * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ else 0) = 0 := by
            intro j
            have h0 : (2 ^ (j + 1) * x.val) % 3 = 0 := by rw [Nat.mul_mod, hx0]; simp
            rw [if_neg (by omega)]
          simp_rw [hzero_j]
          exact tsum_zero
        rw [hP0, hW0, sub_zero]
      have hfilt : ∑ x : Fin (3 * 3 ^ k), Rall x =
          ∑ x ∈ Finset.univ.filter (fun x : Fin (3 * 3 ^ k) => x.val % 3 ≠ 0), Rall x := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx0 : x.val % 3 = 0
        · simp [hx0, hzero_mult3 x hx0]
        · simp [hx0]
      rw [hfilt]
      refine Finset.sum_bij (fun i _ => liftOf i)
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlift_unit i⟩)
        (fun _ _ _ _ h => hlift_inj h)
        (fun x hx => by
          obtain ⟨i, hi⟩ := hlift_surj x (Finset.mem_filter.mp hx).2
          exact ⟨i, Finset.mem_univ _, hi⟩)
        (fun _ _ => rfl)
    rw [hsum_R_eq]
    dsimp only [Rall]
    rw [Finset.sum_sub_distrib]
    have hsum_W : ∑ x : Fin (3 * 3 ^ k), W1 ⟨x.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ =
        3 * ∑ z : Fin (3 ^ k), W1 z := by
      let e3 : (Fin 3 × Fin (3 ^ k)) ≃ Fin (3 * 3 ^ k) :=
        { toFun := fun p => ⟨p.1.val * 3 ^ k + p.2.val, by have := p.1.isLt; have := p.2.isLt; nlinarith⟩
          invFun := fun x => (⟨x.val / 3 ^ k, Nat.div_lt_of_lt_mul (by have := x.isLt; linarith)⟩,
            ⟨x.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩)
          left_inv := fun ⟨t, r⟩ => by
            ext
            · dsimp only; rw [mul_comm t.val _, Nat.mul_add_div hQ_pos, Nat.div_eq_of_lt r.isLt, Nat.add_zero]
            · dsimp only; rw [mul_comm t.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
          right_inv := fun x => by ext; dsimp only; rw [mul_comm, Nat.div_add_mod] }
      rw [← Equiv.sum_comp e3, Fintype.sum_prod_type]
      have hrow : ∀ t : Fin 3,
          ∑ r : Fin (3 ^ k), W1 ⟨(e3 (t, r)).val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ = ∑ r : Fin (3 ^ k), W1 r := by
        intro t; refine Finset.sum_congr rfl fun r _ => ?_
        congr 1; apply Fin.ext; simp only [e3, Equiv.coe_fn_mk]
        rw [mul_comm t.val _, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
      simp_rw [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
    have hsum_P1 : ∑ x : Fin (3 * 3 ^ k), unrestrictedOp k 1 W1 x = 3 * ∑ z : Fin (3 ^ k), W1 z := by
      have hterm_sum : ∀ x : Fin (3 * 3 ^ k), Summable (fun j : ℕ =>
          if (2 ^ (j + 1) * x.val) % 3 = 1 then
            ((3 : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (1 : ℝ) *
              W1 ⟨((2 ^ (j + 1) * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
          else 0) := by
        intro x
        refine Summable.of_nonneg_of_le (fun j => by
            split_ifs
            · exact mul_nonneg (Real.rpow_pos_of_pos (by positivity) _).le (hW1_nn _)
            · exact le_rfl)
          (fun j => by
            split_ifs
            · rw [Real.rpow_one, pow_succ]
              have h1 := hW1_le1 ⟨((2 ^ (j + 1) * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
              have h2 : (3 : ℝ) / ((2 : ℝ) ^ j * 2) = (3 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j) := by
                rw [one_div, inv_pow]; ring
              rw [h2]; linarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ j)]
            · positivity)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (3 / 2 : ℝ))
      dsimp only [unrestrictedOp]
      rw [← Summable.tsum_finsetSum (fun x _ => hterm_sum x)]
      have hinner : ∀ j : ℕ,
          ∑ x : Fin (3 * 3 ^ k),
            (if (2 ^ (j + 1) * x.val) % 3 = 1 then
              ((3 : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (1 : ℝ) *
                W1 ⟨((2 ^ (j + 1) * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
            else 0) =
          ((3 / 2 : ℝ) * ∑ z : Fin (3 ^ k), W1 z) * ((1 / 2 : ℝ) ^ j) := by
        intro j
        have hfac : ∑ x : Fin (3 * 3 ^ k),
              (if (2 ^ (j + 1) * x.val) % 3 = 1 then
                ((3 : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (1 : ℝ) *
                  W1 ⟨((2 ^ (j + 1) * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
              else 0) =
            ((3 : ℝ) / (2 : ℝ) ^ (j + 1)) * ∑ x : Fin (3 * 3 ^ k),
              (if (2 ^ (j + 1) * x.val) % 3 = 1 then
                W1 ⟨((2 ^ (j + 1) * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
              else 0) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs
          · rw [Real.rpow_one]
          · simp
        rw [hfac, hsum_v (j + 1), pow_succ, one_div, inv_pow]; ring
      simp_rw [hinner]
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)]
      ring
    rw [hsum_P1, hsum_W, sub_self]
  -- 2. Derivative lower bound: `-(24 * (1 - s)) ≤ R i`
  have hR_low : ∀ i : Fin (2 * 3 ^ k), -(24 * (1 - s)) ≤ R i := by
    intro i
    let x := liftOf i
    have hx3 := hlift_unit i
    have hWle := hW1_le x hx3
    dsimp only [R, Rall]
    -- Show `unrestrictedOp k s W1 x - unrestrictedOp k 1 W1 x ≤ 24 * (1 - s)`
    let fs : ℕ → ℝ := fun j =>
      if (2 ^ (j + 1) * x.val) % 3 = 1 then
        ((3 : ℝ) / (2 : ℝ) ^ (j + 1)) ^ s *
          W1 ⟨((2 ^ (j + 1) * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
      else 0
    let f1 : ℕ → ℝ := fun j =>
      if (2 ^ (j + 1) * x.val) % 3 = 1 then
        ((3 : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (1 : ℝ) *
          W1 ⟨((2 ^ (j + 1) * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
      else 0
    have h2ms_lt : (2 : ℝ) ^ (-s) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hfs_sum : Summable fs := by
      refine Summable.of_nonneg_of_le (fun j => by
          dsimp only [fs]; split_ifs
          · exact mul_nonneg (Real.rpow_pos_of_pos (by positivity) _).le (hW1_nn _)
          · exact le_rfl)
        (fun j => by
          dsimp only [fs]; split_ifs
          · have hpow : ((3 : ℝ) / (2 : ℝ) ^ (j + 1)) ^ s =
                (3 : ℝ) ^ s * (2 : ℝ) ^ (-s) * ((2 : ℝ) ^ (-s)) ^ j := by
              rw [Real.div_rpow (by norm_num) (pow_nonneg (by norm_num) _), div_eq_mul_inv,
                ← Real.rpow_neg (pow_nonneg (by norm_num) _), ← Real.rpow_natCast (2 : ℝ) (j + 1),
                ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-s)) j,
                ← Real.rpow_mul (by norm_num), mul_assoc ((3 : ℝ) ^ s),
                ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
              congr 2; push_cast; ring
            rw [hpow]
            exact (mul_le_mul_of_nonneg_left (hW1_le1 _) (by positivity)).trans_eq (mul_one _)
          · positivity)
        ((summable_geometric_of_lt_one (Real.rpow_pos_of_pos (by norm_num) _).le h2ms_lt).mul_left _)
    have hf1_sum : Summable f1 := by
      refine Summable.of_nonneg_of_le (fun j => by
          dsimp only [f1]; split_ifs
          · exact mul_nonneg (Real.rpow_pos_of_pos (by positivity) _).le (hW1_nn _)
          · exact le_rfl)
        (fun j => by
          dsimp only [f1]; split_ifs
          · rw [Real.rpow_one, pow_succ]
            have h2 : (3 : ℝ) / ((2 : ℝ) ^ j * 2) = (3 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j) := by
              rw [one_div, inv_pow]; ring
            rw [h2]
            exact (mul_le_mul_of_nonneg_left (hW1_le1 _) (by positivity)).trans_eq (mul_one _)
          · positivity)
        ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (3 / 2 : ℝ))
    have hdiff_le : unrestrictedOp k s W1 x - unrestrictedOp k 1 W1 x ≤ 24 * (1 - s) := by
      change (∑' j, fs j) - (∑' j, f1 j) ≤ 24 * (1 - s)
      rw [← hfs_sum.tsum_sub hf1_sum]
      let g : ℕ → ℝ := fun j => (1 - s) * (2 * ((j + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ (j + 1))
      have hterm : ∀ j : ℕ, fs j - f1 j ≤ g j := by
        intro j
        dsimp only [fs, f1, g]
        split_ifs
        · cases j with
          | zero =>
            let w0 := W1 ⟨((2 ^ (0 + 1) * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
            have hw0_nn : 0 ≤ w0 := hW1_nn _
            have hpow : ((3 : ℝ) / (2 : ℝ) ^ 1) ^ s ≤ ((3 : ℝ) / (2 : ℝ) ^ 1) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hs_gt1
            have hdiff_le0 : ((3 : ℝ) / (2 : ℝ) ^ 1) ^ s * w0 - ((3 : ℝ) / (2 : ℝ) ^ 1) ^ (1 : ℝ) * w0 ≤ 0 := by
              rw [← sub_mul]
              exact mul_nonpos_of_nonpos_of_nonneg (by linarith) hw0_nn
            have hg_nn : 0 ≤ (1 - s) * (2 * ((0 + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ 1) := by
              have : 0 ≤ 1 - s := by linarith
              positivity
            change ((3 : ℝ) / (2 : ℝ) ^ 1) ^ s * w0 - ((3 : ℝ) / (2 : ℝ) ^ 1) ^ (1 : ℝ) * w0 ≤
              (1 - s) * (2 * ((0 + 1 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ 1)
            linarith
          | succ j' =>
            let r : Fin (3 ^ k) := ⟨((2 ^ (j' + 1 + 1) * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
            have hd := unrestricted_deriv_term_bound hs_lt_half hs_gt1 (v := j' + 2) (by omega)
            rw [← sub_mul]
            have h1 := mul_le_mul_of_nonneg_right hd (hW1_nn r)
            have h2 : (1 - s) * (2 * ((j' + 2 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ (j' + 2)) * W1 r ≤
                (1 - s) * (2 * ((j' + 2 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ (j' + 2)) := by
              have h1ms : 0 ≤ 1 - s := by linarith
              have hfac : 0 ≤ (1 - s) * (2 * ((j' + 2 : ℕ) : ℝ) * ((3 : ℝ) / 4) ^ (j' + 2)) := by
                positivity
              simpa only [mul_one] using mul_le_mul_of_nonneg_left (hW1_le1 r) hfac
            exact h1.trans h2
        · rw [sub_self]
          have : 0 ≤ 1 - s := by linarith
          positivity
      have hg_partial : ∀ N : ℕ, ∑ j ∈ Finset.range N, g j ≤ 24 * (1 - s) := by
        intro N
        dsimp only [g]
        rw [← Finset.mul_sum, sum_two_mul_v_three_fourths_le_24 N, mul_sub]
        have h1 : 0 ≤ (6 * (N : ℝ) + 24) * ((3 : ℝ) / 4) ^ N := by positivity
        have h2 : 0 ≤ 1 - s := by linarith
        nlinarith
      exact le_of_tendsto ((hfs_sum.sub hf1_sum).hasSum.tendsto_sum_nat)
        (Filter.Eventually.of_forall fun N => (Finset.sum_le_sum fun j _ => hterm j).trans (hg_partial N))
    linarith
  -- 3. Exact defect identity: for every `z : Fin (3^k)`, find `y` with `2 y ≡ 3 z + 1 (mod 3 * 3^k)`
  have hcop2 : Nat.Coprime 2 (3 * 3 ^ k) :=
    (by decide : Nat.Coprime 2 3).mul_right ((by decide : Nat.Coprime 2 3).pow_right k)
  have hmul2_inj : Function.Injective (fun y : Fin (3 * 3 ^ k) =>
      (⟨(2 * y.val) % (3 * 3 ^ k), Nat.mod_lt _ h3Q_pos⟩ : Fin (3 * 3 ^ k))) := by
    intro y1 y2 heq
    have hmod : 2 * y1.val ≡ 2 * y2.val [MOD 3 * 3 ^ k] := congrArg Fin.val heq
    have hymod : y1.val ≡ y2.val [MOD 3 * 3 ^ k] := Nat.ModEq.cancel_left_of_coprime hcop2.symm hmod
    exact Fin.ext (by
      change y1.val % (3 * 3 ^ k) = y2.val % (3 * 3 ^ k) at hymod
      rwa [Nat.mod_eq_of_lt y1.isLt, Nat.mod_eq_of_lt y2.isLt] at hymod)
  have hmul2_surj : Function.Surjective (fun y : Fin (3 * 3 ^ k) =>
      (⟨(2 * y.val) % (3 * 3 ^ k), Nat.mod_lt _ h3Q_pos⟩ : Fin (3 * 3 ^ k))) :=
    Finite.injective_iff_surjective.mp hmul2_inj
  have hdefect_id : ∀ z : Fin (3 ^ k), ∃ (y y2 : Fin (3 * 3 ^ k)),
      y.val % 3 ≠ 0 ∧ y2.val % 3 ≠ 0 ∧
      (2 * y.val) % (3 * 3 ^ k) = 3 * z.val + 1 ∧
      y2.val = (2 * y.val) % (3 * 3 ^ k) ∧
      3 * W1 z = 2 * W1 ⟨y.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ -
        W1 ⟨y2.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ + 2 * Rall y - Rall y2 := by
    intro z
    obtain ⟨y, hy⟩ := hmul2_surj ⟨3 * z.val + 1, by have := z.isLt; omega⟩
    have hy_mod : (2 * y.val) % (3 * 3 ^ k) = 3 * z.val + 1 := congrArg Fin.val hy
    let y2 : Fin (3 * 3 ^ k) := ⟨(2 * y.val) % (3 * 3 ^ k), Nat.mod_lt _ h3Q_pos⟩
    have hy2_eq : y2.val = 3 * z.val + 1 := hy_mod
    have h2y_mod3 : (2 * y.val) % 3 = 1 := by
      rw [← Nat.mod_mod_of_dvd (2 * y.val) (dvd_mul_right 3 (3 ^ k)), hy_mod]; omega
    have hy_unit : y.val % 3 ≠ 0 := by omega
    have hy2_unit : y2.val % 3 ≠ 0 := by rw [hy2_eq]; omega
    have hP1_split : unrestrictedOp k 1 W1 y = (3 / 2 : ℝ) * W1 z + (1 / 2 : ℝ) * unrestrictedOp k 1 W1 y2 := by
      let f : ℕ → ℝ := fun j =>
        if (2 ^ (j + 1) * y.val) % 3 = 1 then
          ((3 : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (1 : ℝ) *
            W1 ⟨((2 ^ (j + 1) * y.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
        else 0
      have hf_sum : Summable f :=
        Summable.of_nonneg_of_le (fun j => by
            dsimp only [f]; split_ifs
            · exact mul_nonneg (Real.rpow_pos_of_pos (by positivity) _).le (hW1_nn _)
            · exact le_rfl)
          (fun j => by
            dsimp only [f]; split_ifs
            · rw [Real.rpow_one, pow_succ]
              have h2 : (3 : ℝ) / ((2 : ℝ) ^ j * 2) = (3 / 2 : ℝ) * ((1 / 2 : ℝ) ^ j) := by
                rw [one_div, inv_pow]; ring
              rw [h2]; exact (mul_le_mul_of_nonneg_left (hW1_le1 _) (by positivity)).trans_eq (mul_one _)
            · positivity)
          ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (3 / 2 : ℝ))
      have h0 : f 0 = (3 / 2 : ℝ) * W1 z := by
        dsimp only [f]
        simp only [Nat.zero_add, pow_one]
        rw [if_pos h2y_mod3, Real.rpow_one]
        congr 1; congr 1; apply Fin.ext
        have hdiv : 2 * y.val = 3 * (3 ^ k * (2 * y.val / (3 * 3 ^ k)) + z.val) + 1 := by
          have := (Nat.div_add_mod (2 * y.val) (3 * 3 ^ k)).symm
          rw [hy_mod] at this; linarith
        have hq : (2 * y.val - 1) / 3 = 3 ^ k * (2 * y.val / (3 * 3 ^ k)) + z.val := by omega
        change ((2 * y.val - 1) / 3) % 3 ^ k = z.val
        rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt z.isLt]
      have htail : ∀ j : ℕ, f (j + 1) = (1 / 2 : ℝ) *
          (if (2 ^ (j + 1) * y2.val) % 3 = 1 then
            ((3 : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (1 : ℝ) *
              W1 ⟨((2 ^ (j + 1) * y2.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩
          else 0) := by
        intro j
        dsimp only [f]
        have hprod_mod : (2 ^ (j + 1 + 1) * y.val) % (3 * 3 ^ k) =
            (2 ^ (j + 1) * y2.val) % (3 * 3 ^ k) := by
          dsimp only [y2]
          rw [pow_succ, mul_assoc, Nat.mul_mod (2 ^ (j + 1)) (2 * y.val),
            Nat.mul_mod (2 ^ (j + 1)) ((2 * y.val) % (3 * 3 ^ k)), Nat.mod_mod]
        have hmod3_eq : (2 ^ (j + 1 + 1) * y.val) % 3 = (2 ^ (j + 1) * y2.val) % 3 := by
          rw [← Nat.mod_mod_of_dvd _ (dvd_mul_right 3 (3 ^ k)),
            ← Nat.mod_mod_of_dvd (2 ^ (j + 1) * y2.val) (dvd_mul_right 3 (3 ^ k)), hprod_mod]
        rw [hmod3_eq]
        split_ifs with h1
        · rw [Real.rpow_one, Real.rpow_one, pow_succ]
          have hchild_eq : ((2 ^ (j + 1 + 1) * y.val - 1) / 3) % 3 ^ k =
              ((2 ^ (j + 1) * y2.val - 1) / 3) % 3 ^ k := by
            have h1' : (2 ^ (j + 1 + 1) * y.val) % 3 = 1 := hmod3_eq.trans h1
            have hd1 : 2 ^ (j + 1 + 1) * y.val = 3 * ((2 ^ (j + 1 + 1) * y.val - 1) / 3) + 1 := by omega
            have hd2 : 2 ^ (j + 1) * y2.val = 3 * ((2 ^ (j + 1) * y2.val - 1) / 3) + 1 := by omega
            have hqmod : ∀ a : ℕ, (3 * a + 1) % (3 * 3 ^ k) = 3 * (a % 3 ^ k) + 1 := by
              intro a
              have hq := (Nat.div_add_mod a (3 ^ k)).symm
              have hlt : 3 * (a % 3 ^ k) + 1 < 3 * 3 ^ k := by have := Nat.mod_lt a hQ_pos; omega
              conv_lhs => rw [hq]
              rw [show 3 * (3 ^ k * (a / 3 ^ k) + a % 3 ^ k) + 1 =
                  (3 * (a % 3 ^ k) + 1) + (3 * 3 ^ k) * (a / 3 ^ k) by ring,
                Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]
            rw [hd1, hd2, hqmod, hqmod] at hprod_mod; omega
          have hfin_c : (⟨((2 ^ (j + 1 + 1) * y.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ : Fin (3 ^ k)) =
              ⟨((2 ^ (j + 1) * y2.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ := Fin.ext hchild_eq
          rw [hfin_c, div_mul_eq_div_div]; ring
        · simp
      change ∑' j, f j = _
      rw [← hf_sum.sum_add_tsum_nat_add 1, Finset.sum_range_one, h0]
      congr 1
      simp_rw [htail, tsum_mul_left]
      rfl
    refine ⟨y, y2, hy_unit, hy2_unit, hy_mod, rfl, ?_⟩
    dsimp only [Rall]
    linarith
  -- 4. Oscillation profile `ω j` on residues mod `3^j` and invoke `unrestricted_oscillation_gap`
  classical
  let pairs : ℕ → Finset (Fin (3 ^ k) × Fin (3 ^ k)) := fun j =>
    Finset.univ.filter (fun p => p.1.val % 3 ^ j = p.2.val % 3 ^ j)
  have hpairs_ne : ∀ j : ℕ, (pairs j).Nonempty := fun j =>
    ⟨(⟨0, hQ_pos⟩, ⟨0, hQ_pos⟩), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  let ω : ℕ → ℝ := fun j =>
    let pstar := Classical.choose (Finset.exists_max_image (pairs j) (fun p => |W1 p.1 - W1 p.2|) (hpairs_ne j))
    |W1 pstar.1 - W1 pstar.2|
  have hω_mem : ∀ j : ℕ, ∃ p ∈ pairs j, ω j = |W1 p.1 - W1 p.2| ∧
      ∀ q ∈ pairs j, |W1 q.1 - W1 q.2| ≤ ω j := fun j =>
    let hspec := Classical.choose_spec (Finset.exists_max_image (pairs j) (fun p => |W1 p.1 - W1 p.2|) (hpairs_ne j))
    ⟨Classical.choose _, hspec.1, rfl, hspec.2⟩
  have hω0 : ω 0 = 1 := by
    obtain ⟨p, _, hp_eq, hp_ge⟩ := hω_mem 0
    apply le_antisymm
    · rw [hp_eq]
      have h1 := hW1_nn p.1; have h2 := hW1_le1 p.1; have h3 := hW1_nn p.2; have h4 := hW1_le1 p.2
      rw [abs_le]; constructor <;> linarith
    · have hpair : (r_max, ⟨0, hQ_pos⟩) ∈ pairs 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [Nat.mod_one]⟩
      have hle := hp_ge _ hpair
      have h0 : W1 ⟨0, hQ_pos⟩ = 0 := hW1_zero _ rfl
      rw [hW1_max, h0, sub_zero, abs_one] at hle
      exact hle
  have hωk : ω k = 0 := by
    obtain ⟨p, hp_mem, hp_eq, _⟩ := hω_mem k
    have hmod := (Finset.mem_filter.mp hp_mem).2
    rw [Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt p.2.isLt] at hmod
    have heq : p.1 = p.2 := Fin.ext hmod
    rw [hp_eq, heq, sub_self, abs_zero]
  have hR_ne : (Finset.univ : Finset (Fin (2 * 3 ^ k))).Nonempty :=
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ R hR_ne
  obtain ⟨i_min, _, hi_min⟩ := Finset.exists_min_image Finset.univ R hR_ne
  have hR_osc : ∀ x y : Fin (3 * 3 ^ k), x.val % 3 ≠ 0 → y.val % 3 ≠ 0 →
      |Rall x - Rall y| ≤ R i_max - R i_min := by
    intro x y hx hy
    obtain ⟨ix, rfl⟩ := hlift_surj x hx
    obtain ⟨iy, rfl⟩ := hlift_surj y hy
    have h1 := hi_max ix (Finset.mem_univ _); have h2 := hi_min ix (Finset.mem_univ _)
    have h3 := hi_max iy (Finset.mem_univ _); have h4 := hi_min iy (Finset.mem_univ _)
    rw [abs_le]; constructor <;> dsimp only [R] at h1 h2 h3 h4 <;> linarith
  have hstep : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∃ x y : Fin (2 * 3 ^ k), ω (j - 1) ≤ ω j + (R x - R y) := by
    intro j hj1 hjk
    refine ⟨i_max, i_min, ?_⟩
    obtain ⟨p, hp_mem, hp_eq, _⟩ := hω_mem (j - 1)
    obtain ⟨_, _, _, hj_ge⟩ := hω_mem j
    have hmod_jm1 : p.1.val % 3 ^ (j - 1) = p.2.val % 3 ^ (j - 1) := (Finset.mem_filter.mp hp_mem).2
    obtain ⟨y1, y12, hy1u, hy12u, hy1_mod, hy12_eq, hid1⟩ := hdefect_id p.1
    obtain ⟨y2, y22, hy2u, hy22u, hy2_mod, hy22_eq, hid2⟩ := hdefect_id p.2
    have h3j_dvd_3Q : 3 ^ j ∣ 3 * 3 ^ k :=
      dvd_trans (Nat.pow_dvd_pow 3 hjk) (dvd_mul_left (3 ^ k) 3)
    have h3j_dvd_Q : 3 ^ j ∣ 3 ^ k := Nat.pow_dvd_pow 3 hjk
    have hy_mod_3j : y1.val % 3 ^ j = y2.val % 3 ^ j := by
      have h2y_eq : (2 * y1.val) % 3 ^ j = (2 * y2.val) % 3 ^ j := by
        rw [← Nat.mod_mod_of_dvd (2 * y1.val) h3j_dvd_3Q,
          ← Nat.mod_mod_of_dvd (2 * y2.val) h3j_dvd_3Q, hy1_mod, hy2_mod]
        have hj_pow : 3 ^ j = 3 * 3 ^ (j - 1) := by
          obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
          simp [pow_succ']
        rw [hj_pow]
        have h1 : (3 * p.1.val) % (3 * 3 ^ (j - 1)) = (3 * p.2.val) % (3 * 3 ^ (j - 1)) := by
          rw [Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hmod_jm1]
        rw [Nat.add_mod, h1, ← Nat.add_mod]
      have hcop_j : Nat.Coprime 2 (3 ^ j) := (by decide : Nat.Coprime 2 3).pow_right j
      exact Nat.ModEq.cancel_left_of_coprime hcop_j.symm h2y_eq
    have hy2_mod_3j : y12.val % 3 ^ j = y22.val % 3 ^ j := by
      rw [hy12_eq, hy22_eq, Nat.mod_mod_of_dvd (2 * y1.val) h3j_dvd_3Q,
        Nat.mod_mod_of_dvd (2 * y2.val) h3j_dvd_3Q, Nat.mul_mod 2 y1.val, Nat.mul_mod 2 y2.val, hy_mod_3j]
    have hWy : |W1 ⟨y1.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ -
        W1 ⟨y2.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩| ≤ ω j :=
      hj_ge (⟨y1.val % 3 ^ k, _⟩, ⟨y2.val % 3 ^ k, _⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        show (y1.val % 3 ^ k) % 3 ^ j = (y2.val % 3 ^ k) % 3 ^ j
        rw [Nat.mod_mod_of_dvd _ h3j_dvd_Q, Nat.mod_mod_of_dvd _ h3j_dvd_Q, hy_mod_3j]⟩)
    have hW2y : |W1 ⟨y12.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ -
        W1 ⟨y22.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩| ≤ ω j :=
      hj_ge (⟨y12.val % 3 ^ k, _⟩, ⟨y22.val % 3 ^ k, _⟩) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        show (y12.val % 3 ^ k) % 3 ^ j = (y22.val % 3 ^ k) % 3 ^ j
        rw [Nat.mod_mod_of_dvd _ h3j_dvd_Q, Nat.mod_mod_of_dvd _ h3j_dvd_Q, hy2_mod_3j]⟩)
    have hRy := hR_osc y1 y2 hy1u hy2u
    have hR2y := hR_osc y12 y22 hy12u hy22u
    have hdir1 := oscillation_step_from_defect_identity hid1 hid2 hWy hW2y hRy hR2y
    have hWy' : |W1 ⟨y2.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ -
        W1 ⟨y1.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩| ≤ ω j := by rwa [abs_sub_comm]
    have hW2y' : |W1 ⟨y22.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩ -
        W1 ⟨y12.val % 3 ^ k, Nat.mod_lt _ hQ_pos⟩| ≤ ω j := by rwa [abs_sub_comm]
    have hRy' : |Rall y2 - Rall y1| ≤ R i_max - R i_min := by rwa [abs_sub_comm]
    have hR2y' : |Rall y22 - Rall y12| ≤ R i_max - R i_min := by rwa [abs_sub_comm]
    have hdir2 := oscillation_step_from_defect_identity hid2 hid1 hWy' hW2y' hRy' hR2y'
    rw [hp_eq, abs_le]; constructor <;> linarith
  have hgap := unrestricted_oscillation_gap ω R hR_sum hR_low hω0 hωk hstep
  have hden_pos : (0 : ℝ) < 48 * (k : ℝ) * (3 : ℝ) ^ k := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    positivity
  have h1 : 1 / (48 * (k : ℝ) * (3 : ℝ) ^ k) ≤ 1 - s :=
    (div_le_iff₀ hden_pos).mpr (by
      linarith [show (1 - s) * (48 * (k : ℝ) * (3 : ℝ) ^ k) = 48 * (k : ℝ) * 3 ^ k * (1 - s) by ring])
  linarith

private theorem T10_of_even {n : ℕ} (h : n % 2 = 0) : T10 n = n / 2 := by
  unfold T10; rw [if_pos h]

private theorem T10_of_odd {n : ℕ} (h : n % 2 = 1) : T10 n = ((n % 10) * n + 1) / 2 := by
  unfold T10; rw [if_neg (by omega)]

private theorem T10_iter_two_pow_mul (u m : ℕ) :
    T10^[u] (2 ^ u * m) = m ∧ ∀ i < u, m ≤ T10^[i] (2 ^ u * m) := by
  have hstep : ∀ i ≤ u, T10^[i] (2 ^ u * m) = 2 ^ (u - i) * m := by
    intro i; induction i with
    | zero => intro _; simp
    | succ i ihi =>
      intro hiu
      rw [Function.iterate_succ_apply', ihi (by omega)]
      obtain ⟨w, hw⟩ : ∃ w, u - i = w + 1 := ⟨u - i - 1, by omega⟩
      rw [hw, pow_succ', mul_assoc, T10_of_even (by omega)]
      rw [show u - (i + 1) = w by omega]; omega
  exact ⟨by simpa using hstep u le_rfl, fun i hi => by
    rw [hstep i hi.le]; exact Nat.le_mul_of_pos_left m (Nat.two_pow_pos _)⟩

private theorem T10_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ T10 n := by
  unfold T10
  split_ifs with hev
  · omega
  · have : 1 ≤ n % 10 := by omega
    have : 1 * 1 ≤ (n % 10) * n := Nat.mul_le_mul this hn
    omega

private theorem T10_iter_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 ≤ T10^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact T10_pos ih

private theorem orbitMin_le (T : ℕ → ℕ) (n k : ℕ) : orbitMin T n ≤ T^[k] n :=
  @Nat.find_min' (fun m => ∃ j, T^[j] n = m) (Classical.decPred _) ⟨n, 0, rfl⟩ (T^[k] n) ⟨k, rfl⟩

private theorem orbitMin_mem (T : ℕ → ℕ) (n : ℕ) : ∃ k : ℕ, T^[k] n = orbitMin T n :=
  @Nat.find_spec (fun m => ∃ j, T^[j] n = m) (Classical.decPred _) ⟨n, 0, rfl⟩

private theorem orbitMin_of_reaches {T : ℕ → ℕ} {m r k : ℕ}
    (hreach : T^[k] m = r) (hr : orbitMin T r = r) (hpre : ∀ i < k, r ≤ T^[i] m) :
    orbitMin T m = r := by
  apply le_antisymm
  · rw [← hreach]; exact orbitMin_le T m k
  · obtain ⟨j, hj⟩ := orbitMin_mem T m
    rw [← hj]
    by_cases hjk : j < k
    · exact hpre j hjk
    · have hsub : j = (j - k) + k := by omega
      rw [hsub, Function.iterate_add_apply, hreach]
      conv_lhs => rw [← hr]
      exact orbitMin_le T r (j - k)

private theorem orbitMin_two_pow_mul_T10 {r a e : ℕ} (hr : orbitMin T10 r = r)
    (ha : orbitMin T10 a = r) (ha_ge : r ≤ a) :
    orbitMin T10 (2 ^ e * a) = r := by
  have hpow : ∀ m ≤ e, T10^[m] (2 ^ e * a) = 2 ^ (e - m) * a := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ihm =>
      intro hme
      rw [Function.iterate_succ_apply', ihm (by omega)]
      have hge1 : 1 ≤ e - m := by omega
      obtain ⟨u, hu⟩ : ∃ u, e - m = u + 1 := ⟨e - m - 1, by omega⟩
      rw [hu, pow_succ', mul_assoc, T10_of_even (by omega)]
      have : e - (m + 1) = u := by omega
      rw [this]; omega
  obtain ⟨ka, hka⟩ := orbitMin_mem T10 a
  rw [ha] at hka
  refine orbitMin_of_reaches (k := ka + e) ?_ hr ?_
  · rw [Function.iterate_add_apply, hpow e le_rfl, Nat.sub_self, pow_zero, one_mul, hka]
  · intro i hi
    by_cases hie : i ≤ e
    · rw [hpow i hie]
      have : 1 ≤ 2 ^ (e - i) := Nat.one_le_pow _ _ (by decide)
      exact le_trans ha_ge (Nat.le_mul_of_pos_left a this)
    · have hsub : i = (i - e) + e := by omega
      rw [hsub, Function.iterate_add_apply, hpow e le_rfl, Nat.sub_self, pow_zero, one_mul, ← ha]
      exact orbitMin_le T10 a (i - e)

private theorem T10_digit1_pred {p : ℕ} (hp1 : p % 10 = 1) (hp_gt : 1 < p) :
    (2 * p - 1) % 10 = 1 ∧ p < 2 * p - 1 ∧ T10 (2 * p - 1) = p := by
  have hodd : (2 * p - 1) % 2 = 1 := by omega
  have h10 : (2 * p - 1) % 10 = 1 := by omega
  refine ⟨h10, by omega, ?_⟩
  rw [T10_of_odd hodd, h10]; omega

private theorem T10_non5_digit1_pred {r : ℕ} (hr1 : 1 < r) (hr5 : r % 5 ≠ 0) :
    ∃ (v p : ℕ), 1 ≤ v ∧ v ≤ 4 ∧ p % 10 = 1 ∧ r < p ∧ p < 16 * r ∧
      T10^[v] p = r ∧ ∀ i < v, r ≤ T10^[i] p := by
  have hmk : ∀ v : ℕ, 1 ≤ v → v ≤ 4 → (2 ^ v * r) % 10 = 2 →
      ∃ p : ℕ, p % 10 = 1 ∧ r < p ∧ p < 16 * r ∧
        T10^[v] p = r ∧ ∀ i < v, r ≤ T10^[i] p := by
    intro v hv1 hv4 hmod
    have hmul_lo : 2 * r ≤ 2 ^ v * r :=
      Nat.mul_le_mul_right r (le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv1))
    have hmul_hi : 2 ^ v * r ≤ 16 * r :=
      Nat.mul_le_mul_right r (le_trans (Nat.pow_le_pow_right (by decide) hv4) (by decide : 2 ^ 4 ≤ 16))
    refine ⟨2 ^ v * r - 1, by omega, by omega, by omega, ?_, ?_⟩
    · obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
      rw [Function.iterate_succ_apply]
      have h1 : T10 (2 ^ (w + 1) * r - 1) = 2 ^ w * r := by
        rw [T10_of_odd (by omega), show (2 ^ (w + 1) * r - 1) % 10 = 1 by omega, pow_succ', mul_assoc]
        have hpos : 1 ≤ 2 ^ w * r := Nat.mul_pos (Nat.two_pow_pos w) (by omega)
        omega
      rw [h1]; exact (T10_iter_two_pow_mul w r).1
    · intro i hi
      cases i with
      | zero => simp; omega
      | succ i =>
        obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
        rw [Function.iterate_succ_apply]
        have h1 : T10 (2 ^ (w + 1) * r - 1) = 2 ^ w * r := by
          rw [T10_of_odd (by omega), show (2 ^ (w + 1) * r - 1) % 10 = 1 by omega, pow_succ', mul_assoc]
          have hpos : 1 ≤ 2 ^ w * r := Nat.mul_pos (Nat.two_pow_pos w) (by omega)
          omega
        rw [h1]; exact (T10_iter_two_pow_mul w r).2 i (by omega)
  have hr_cases : r % 5 = 1 ∨ r % 5 = 2 ∨ r % 5 = 3 ∨ r % 5 = 4 := by omega
  rcases hr_cases with h1 | h2 | h3 | h4
  · obtain ⟨p, hp⟩ := hmk 1 (by decide) (by decide) (by norm_num; omega); exact ⟨1, p, by decide, by decide, hp⟩
  · obtain ⟨p, hp⟩ := hmk 4 (by decide) (by decide) (by norm_num; omega); exact ⟨4, p, by decide, by decide, hp⟩
  · obtain ⟨p, hp⟩ := hmk 2 (by decide) (by decide) (by norm_num; omega); exact ⟨2, p, by decide, by decide, hp⟩
  · obtain ⟨p, hp⟩ := hmk 3 (by decide) (by decide) (by norm_num; omega); exact ⟨3, p, by decide, by decide, hp⟩

private theorem decimal_escape_suffix_min_and_ancestors {n0 : ℕ} (hn0 : 1 ≤ n0)
    (hesc : ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M < T10^[k] n0) :
    ∃ (r : ℕ → ℕ) (ancOf : ℕ → ℕ → ℕ),
      (∀ j : ℕ, 1 ≤ r j) ∧
      (∀ j : ℕ, orbitMin T10 (r j) = r j) ∧
      StrictMono r ∧
      (∀ j : ℕ, 2 * r (j + 1) ≤ 7 * r j + 1) ∧
      (∀ j : ℕ, 1 ≤ j →
        ancOf j 0 = r j ∧
        (∀ i : ℕ, ancOf j i % 2 = 1 ∧ orbitMin T10 (ancOf j i) = r j ∧ r j ≤ ancOf j i) ∧
        StrictMono (ancOf j) ∧
        ancOf j 1 < 16 * r j ∧
        (∀ i : ℕ, 7 * ancOf j (i + 2) < 512 * 2 ^ i * r j)) := by
  classical
  -- Step 1: Build the strictly increasing odd suffix minima `r j = T10^[idx j] n0`
  have htail_ex : ∀ t : ℕ, ∃ m : ℕ, ∃ k ≥ t, T10^[k] n0 = m := fun t => ⟨T10^[t] n0, t, le_rfl, rfl⟩
  let tailMin : ℕ → ℕ := fun t => Nat.find (htail_ex t)
  have htailMin_le : ∀ t k : ℕ, t ≤ k → tailMin t ≤ T10^[k] n0 := fun t k htk =>
    Nat.find_min' (htail_ex t) ⟨k, htk, rfl⟩
  have hlast_idx : ∀ t : ℕ, ∃ k : ℕ, t ≤ k ∧ T10^[k] n0 = tailMin t ∧
      ∀ k' : ℕ, k < k' → tailMin t < T10^[k'] n0 := by
    intro t
    obtain ⟨k0, hk0_ge, hk0_eq⟩ := Nat.find_spec (htail_ex t)
    obtain ⟨K, hK⟩ := hesc (tailMin t)
    let S := (Finset.Icc t (max k0 K)).filter (fun k => T10^[k] n0 = tailMin t)
    have hk0_mem : k0 ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk0_ge, le_max_left _ _⟩, hk0_eq⟩
    let kmax := S.max' ⟨k0, hk0_mem⟩
    have hkm := Finset.mem_filter.mp (Finset.max'_mem S ⟨k0, hk0_mem⟩)
    have ht_le_kmax : t ≤ kmax := (Finset.mem_Icc.mp hkm.1).1
    refine ⟨kmax, ht_le_kmax, hkm.2, fun k' hk' => ?_⟩
    have hge := htailMin_le t k' (by omega)
    by_contra hle
    have heq : T10^[k'] n0 = tailMin t := by omega
    have hk'_ltK : k' < K := by
      by_contra hgeK
      have := hK k' (by omega); omega
    have hk'_mem : k' ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_trans hk'_ltK.le (le_max_right _ _)⟩, heq⟩
    have := Finset.le_max' S k' hk'_mem
    omega
  let nextIdx : ℕ → ℕ := fun t => Classical.choose (hlast_idx t)
  have hnextIdx : ∀ t : ℕ, t ≤ nextIdx t ∧ T10^[nextIdx t] n0 = tailMin t ∧
      ∀ k' : ℕ, nextIdx t < k' → tailMin t < T10^[k'] n0 := fun t => Classical.choose_spec (hlast_idx t)
  let stepIdx : ℕ → ℕ := fun t =>
    let r := T10^[t] n0
    if 2 * T10^[1] r ≤ 7 * r + 1 then nextIdx (t + 1) else nextIdx (t + 2)
  let idx : ℕ → ℕ := fun j => Nat.rec (nextIdx 0) (fun _ prev => stepIdx prev) j
  have hidx0 : idx 0 = nextIdx 0 := rfl
  have hidxS : ∀ j, idx (j + 1) = stepIdx (idx j) := fun _ => rfl
  let r : ℕ → ℕ := fun j => T10^[idx j] n0
  have hidx_last : ∀ j : ℕ, ∀ k' : ℕ, idx j < k' → r j < T10^[k'] n0 := by
    intro j
    cases j with
    | zero =>
      intro k' hk'
      have h0 := hnextIdx 0
      rw [hidx0] at hk'
      dsimp only [r]; rw [hidx0, h0.2.1]; exact h0.2.2 k' hk'
    | succ j =>
      intro k' hk'
      dsimp only [r]
      rw [hidxS] at hk' ⊢
      dsimp only [stepIdx] at hk' ⊢
      split_ifs at hk' ⊢
      · have h := hnextIdx (idx j + 1); rw [h.2.1]; exact h.2.2 k' hk'
      · have h := hnextIdx (idx j + 2); rw [h.2.1]; exact h.2.2 k' hk'
  have hr_pos : ∀ j : ℕ, 1 ≤ r j := fun j => T10_iter_pos hn0 (idx j)
  have hr_odd : ∀ j : ℕ, r j % 2 = 1 := by
    intro j
    by_contra h
    have hev : r j % 2 = 0 := by omega
    have hgt := hidx_last j (idx j + 1) (Nat.lt_succ_self _)
    have hstep : T10^[idx j + 1] n0 = r j / 2 := by
      rw [Function.iterate_succ_apply']
      exact T10_of_even hev
    have h1 := hr_pos j
    omega
  have hr_min : ∀ j : ℕ, orbitMin T10 (r j) = r j := by
    intro j
    apply le_antisymm
    · exact orbitMin_le T10 (r j) 0
    · obtain ⟨k, hk⟩ := orbitMin_mem T10 (r j)
      rw [← hk]
      cases k with
      | zero => exact le_rfl
      | succ k =>
        have hgt := hidx_last j (k + 1 + idx j) (by omega)
        rw [Function.iterate_add_apply] at hgt
        exact hgt.le
  have hr_strict : StrictMono r :=
    strictMono_nat_of_lt_succ fun j => by
      apply hidx_last j (idx (j + 1))
      rw [hidxS]; dsimp only [stepIdx]
      split_ifs
      · have := (hnextIdx (idx j + 1)).1; omega
      · have := (hnextIdx (idx j + 2)).1; omega
  have hr_growth : ∀ j : ℕ, 2 * r (j + 1) ≤ 7 * r j + 1 := by
    intro j
    obtain ⟨i, hi_mem, hi_le⟩ := decimal_odd_successor_le_seven_halves (hr_odd j)
    dsimp only [r] at hi_le ⊢
    rw [hidxS]; dsimp only [stepIdx]
    split_ifs with h1
    · have hle : tailMin (idx j + 1) ≤ T10^[idx j + 1] n0 := htailMin_le _ _ le_rfl
      rw [(hnextIdx (idx j + 1)).2.1]
      have heq : T10^[idx j + 1] n0 = T10^[1] (T10^[idx j] n0) := by
        rw [Nat.add_comm, Function.iterate_add_apply]
      omega
    · have hi2 : i = 2 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem
        rcases hi_mem with rfl | rfl
        · exact absurd hi_le h1
        · rfl
      subst hi2
      have hle : tailMin (idx j + 2) ≤ T10^[idx j + 2] n0 := htailMin_le _ _ le_rfl
      rw [(hnextIdx (idx j + 2)).2.1]
      have heq : T10^[idx j + 2] n0 = T10^[2] (T10^[idx j] n0) := by
        rw [Nat.add_comm, Function.iterate_add_apply]
      omega
  have hr_gt1 : ∀ j : ℕ, 1 ≤ j → 1 < r j := fun j hj => by
    have h0 := hr_pos 0; have hlt := hr_strict (by omega : 0 < j); omega
  -- Step 2: For every `j ≥ 1`, construct the strictly increasing odd ancestor chain `anc j i`
  have hanc_ex : ∀ j : ℕ, 1 ≤ j →
      ∃ anc : ℕ → ℕ,
        anc 0 = r j ∧
        (∀ i : ℕ, anc i % 2 = 1 ∧ orbitMin T10 (anc i) = r j ∧ r j ≤ anc i) ∧
        StrictMono anc ∧
        anc 1 < 16 * r j ∧
        (∀ i : ℕ, 7 * anc (i + 2) < 512 * 2 ^ i * r j) := by
    intro j hj
    have hr1 := hr_gt1 j hj
    have hrj_odd := hr_odd j
    have hrj_min := hr_min j
    have hp12 : ∃ p1 p2 : ℕ,
        p1 % 2 = 1 ∧ orbitMin T10 p1 = r j ∧ r j < p1 ∧ p1 < 16 * r j ∧
        p2 % 10 = 1 ∧ orbitMin T10 p2 = r j ∧ p1 < p2 ∧ 7 * p2 < 512 * r j := by
      by_cases h5 : r j % 5 ≠ 0
      · obtain ⟨v, p1, hv1, _, hp1_10, hr_p1, hp1_lt, hp1_reach, hp1_pre⟩ := T10_non5_digit1_pred hr1 h5
        have hp1_min : orbitMin T10 p1 = r j := orbitMin_of_reaches hp1_reach hrj_min hp1_pre
        obtain ⟨hp2_10, hp1_p2, hp2_step⟩ := T10_digit1_pred hp1_10 (by omega)
        have hp2_min : orbitMin T10 (2 * p1 - 1) = r j := by
          obtain ⟨k1, hk1⟩ := orbitMin_mem T10 p1
          rw [hp1_min] at hk1
          refine orbitMin_of_reaches (k := k1 + 1) ?_ hrj_min ?_
          · rw [Function.iterate_succ_apply, hp2_step, hk1]
          · intro i hi
            cases i with
            | zero => simp; omega
            | succ i => rw [Function.iterate_succ_apply, hp2_step, ← hp1_min]; exact orbitMin_le T10 p1 i
        refine ⟨p1, 2 * p1 - 1, by omega, hp1_min, hr_p1, hp1_lt, hp2_10, hp2_min, hp1_p2, by omega⟩
      · push Not at h5
        have hidx_lt : idx 0 < idx j := by
          have hstrict_idx : StrictMono idx := strictMono_nat_of_lt_succ fun m => by
            rw [hidxS]; dsimp only [stepIdx]
            split_ifs
            · have := (hnextIdx (idx m + 1)).1; omega
            · have := (hnextIdx (idx m + 2)).1; omega
          exact hstrict_idx (by omega : 0 < j)
        have hex_odd : ∃ t : ℕ, idx 0 ≤ t ∧ t < idx j ∧ T10^[t] n0 % 2 = 1 :=
          ⟨idx 0, le_rfl, hidx_lt, hr_odd 0⟩
        let oddSet := (Finset.Ico (idx 0) (idx j)).filter (fun t => T10^[t] n0 % 2 = 1)
        have hodd_ne : oddSet.Nonempty := by
          obtain ⟨t, ht1, ht2, ht3⟩ := hex_odd
          exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨ht1, ht2⟩, ht3⟩⟩
        let t_last := oddSet.max' hodd_ne
        have ht_mem := Finset.mem_filter.mp (Finset.max'_mem oddSet hodd_ne)
        have ht_lt : t_last < idx j := (Finset.mem_Ico.mp ht_mem.1).2
        have ht_odd : T10^[t_last] n0 % 2 = 1 := ht_mem.2
        have h_all_even_after : ∀ s : ℕ, t_last < s → s < idx j → T10^[s] n0 % 2 = 0 := by
          intro s hs1 hs2
          by_contra h
          have hs_mem : s ∈ oddSet := Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr ⟨by have := (Finset.mem_Ico.mp ht_mem.1).1; omega, hs2⟩, by omega⟩
          have := Finset.le_max' oddSet s hs_mem; omega
        let u := T10^[t_last] n0
        let v0 := idx j - t_last
        have hv0_ge1 : 1 ≤ v0 := by omega
        have h2v0_eq : 2 ^ v0 * r j = (u % 10) * u + 1 := by
          have hhalf_chain : ∀ m : ℕ, m ≤ v0 - 1 →
              2 ^ m * T10^[t_last + 1 + m] n0 = T10^[t_last + 1] n0 := by
            intro m; induction m with
            | zero => intro _; simp
            | succ m ihm =>
              intro hm
              have hev := h_all_even_after (t_last + 1 + m) (by omega) (by omega)
              have hstep : T10^[t_last + 1 + (m + 1)] n0 = T10^[t_last + 1 + m] n0 / 2 := by
                rw [show t_last + 1 + (m + 1) = (t_last + 1 + m) + 1 by omega, Function.iterate_succ_apply']
                exact T10_of_even hev
              have h2mul : 2 * T10^[t_last + 1 + (m + 1)] n0 = T10^[t_last + 1 + m] n0 := by omega
              rw [pow_succ, mul_assoc, h2mul, ihm (by omega)]
          have h1 := hhalf_chain (v0 - 1) le_rfl
          rw [show t_last + 1 + (v0 - 1) = idx j by omega] at h1
          have hT1 : T10^[t_last + 1] n0 = ((u % 10) * u + 1) / 2 := by
            rw [Function.iterate_succ_apply']
            exact T10_of_odd ht_odd
          have hu_odd_prod : ((u % 10) * u + 1) % 2 = 0 := by
            have h2u : u % 2 = 1 := ht_odd
            have h2d : (u % 10) % 2 = 1 := by omega
            rw [Nat.add_mod, Nat.mul_mod, h2d, h2u]
          rw [show v0 = (v0 - 1) + 1 by omega, pow_succ', mul_assoc, h1, hT1]
          omega
        have hu_digit : u % 10 = 3 ∨ u % 10 = 7 := by
          have h5dvd : ((u % 10) * u + 1) % 5 = 0 := by
            rw [← h2v0_eq, Nat.mul_mod, h5]; simp
          have : u % 2 = 1 := ht_odd
          have : u % 10 = 1 ∨ u % 10 = 3 ∨ u % 10 = 5 ∨ u % 10 = 7 ∨ u % 10 = 9 := by omega
          rcases this with h | h | h | h | h <;> simp [h] at h5dvd <;> omega
        have hp1_ex : ∃ p1 : ℕ, p1 % 2 = 1 ∧ p1 % 5 ≠ 0 ∧ orbitMin T10 p1 = r j ∧
            r j < p1 ∧ 7 * p1 < 32 * r j := by
          rcases hu_digit with hd3 | hd7
          · -- `d = 3`: `(2^v0 * r j) % 3 = 1`
            have hmod3 : (2 ^ v0 * r j) % 3 = 1 := by rw [h2v0_eq, hd3]; omega
            have h2mod3 : ∀ n : ℕ, 2 ^ n % 3 = if n % 2 = 0 then 1 else 2 := by
              intro n; induction n with
              | zero => rfl
              | succ n ihn => rw [pow_succ]; split_ifs at ihn ⊢ <;> omega
            let v := if v0 % 2 = 0 then 2 else 3
            have hv_mod : (2 ^ v * r j) % 3 = 1 := by
              rw [Nat.mul_mod, h2mod3] at hmod3 ⊢
              by_cases hv0 : v0 % 2 = 0 <;> simp [v, hv0] at hmod3 ⊢ <;> omega
            let p1 := (2 ^ v * r j - 1) / 3
            have h3p1 : 3 * p1 + 1 = 2 ^ v * r j := by omega
            have h2v : 2 ^ v = 4 ∨ 2 ^ v = 8 := by dsimp only [v]; split_ifs <;> decide
            have hp1_10 : p1 % 10 = 3 := by
              rcases h2v with h | h <;> rw [h] at h3p1 <;> omega
            have hp1_gt : r j < p1 := by rcases h2v with h | h <;> rw [h] at h3p1 <;> omega
            have hp1_ub : 7 * p1 < 32 * r j := by rcases h2v with h | h <;> rw [h] at h3p1 <;> omega
            have hp1_reach : T10^[v] p1 = r j ∧ ∀ i < v, r j ≤ T10^[i] p1 := by
              obtain ⟨w, hw⟩ : ∃ w, v = w + 1 := ⟨v - 1, by dsimp only [v]; split_ifs <;> omega⟩
              have hT1 : T10 p1 = 2 ^ w * r j := by
                rw [T10_of_odd (by omega), hp1_10]
                rw [hw, pow_succ', mul_assoc] at h3p1; omega
              constructor
              · rw [hw, Function.iterate_succ_apply, hT1]; exact (T10_iter_two_pow_mul w (r j)).1
              · intro i hi
                cases i with
                | zero => simp; omega
                | succ i =>
                  rw [Function.iterate_succ_apply, hT1]
                  exact (T10_iter_two_pow_mul w (r j)).2 i (by omega)
            refine ⟨p1, by omega, by omega, orbitMin_of_reaches hp1_reach.1 hrj_min hp1_reach.2,
              hp1_gt, hp1_ub⟩
          · -- `d = 7`: `(2^v0 * r j) % 7 = 1`
            have hmod7 : (2 ^ v0 * r j) % 7 = 1 := by rw [h2v0_eq, hd7]; omega
            have h2mod7 : ∀ n : ℕ, 2 ^ n % 7 = if n % 3 = 0 then 1 else if n % 3 = 1 then 2 else 4 := by
              intro n; induction n with
              | zero => rfl
              | succ n ihn => rw [pow_succ]; split_ifs at ihn ⊢ <;> omega
            let v := if v0 % 3 = 0 then 3 else if v0 % 3 = 1 then 4 else 5
            have hv_mod : (2 ^ v * r j) % 7 = 1 := by
              rw [Nat.mul_mod, h2mod7] at hmod7 ⊢
              rcases (show v0 % 3 = 0 ∨ v0 % 3 = 1 ∨ v0 % 3 = 2 by omega) with h | h | h <;>
                simp [v, h] at hmod7 ⊢ <;> omega
            let p1 := (2 ^ v * r j - 1) / 7
            have h7p1 : 7 * p1 + 1 = 2 ^ v * r j := by omega
            have h2v : 2 ^ v = 8 ∨ 2 ^ v = 16 ∨ 2 ^ v = 32 := by dsimp only [v]; split_ifs <;> decide
            have hp1_10 : p1 % 10 = 7 := by
              rcases h2v with h | h | h <;> rw [h] at h7p1 <;> omega
            have hp1_gt : r j < p1 := by rcases h2v with h | h | h <;> rw [h] at h7p1 <;> omega
            have hp1_ub : 7 * p1 < 32 * r j := by rcases h2v with h | h | h <;> rw [h] at h7p1 <;> omega
            have hp1_reach : T10^[v] p1 = r j ∧ ∀ i < v, r j ≤ T10^[i] p1 := by
              obtain ⟨w, hw⟩ : ∃ w, v = w + 1 := ⟨v - 1, by dsimp only [v]; split_ifs <;> omega⟩
              have hT1 : T10 p1 = 2 ^ w * r j := by
                rw [T10_of_odd (by omega), hp1_10]
                rw [hw, pow_succ', mul_assoc] at h7p1; omega
              constructor
              · rw [hw, Function.iterate_succ_apply, hT1]; exact (T10_iter_two_pow_mul w (r j)).1
              · intro i hi
                cases i with
                | zero => simp; omega
                | succ i =>
                  rw [Function.iterate_succ_apply, hT1]
                  exact (T10_iter_two_pow_mul w (r j)).2 i (by omega)
            refine ⟨p1, by omega, by omega, orbitMin_of_reaches hp1_reach.1 hrj_min hp1_reach.2,
              hp1_gt, hp1_ub⟩
        obtain ⟨p1, hp1_odd, hp1_5, hp1_min, hr_p1, hp1_lt⟩ := hp1_ex
        obtain ⟨w, p2, _, _, hp2_10, hp1_p2, hp2_lt, hp2_reach, hp2_pre⟩ :=
          T10_non5_digit1_pred (by omega : 1 < p1) hp1_5
        have hp2_min : orbitMin T10 p2 = r j := by
          obtain ⟨k1, hk1⟩ := orbitMin_mem T10 p1
          rw [hp1_min] at hk1
          refine orbitMin_of_reaches (k := k1 + w) ?_ hrj_min ?_
          · rw [Function.iterate_add_apply, hp2_reach, hk1]
          · intro i hi
            by_cases hiw : i < w
            · exact le_trans hr_p1.le (hp2_pre i hiw)
            · have hsub : i = (i - w) + w := by omega
              rw [hsub, Function.iterate_add_apply, hp2_reach, ← hp1_min]
              exact orbitMin_le T10 p1 (i - w)
        refine ⟨p1, p2, hp1_odd, hp1_min, hr_p1, by omega, hp2_10, hp2_min, hp1_p2, by omega⟩
    obtain ⟨p1, p2, hp1_odd, hp1_min, hr_p1, hp1_lt, hp2_10, hp2_min, hp1_p2, hp2_lt⟩ := hp12
    let tailAnc : ℕ → ℕ := fun i => Nat.rec p2 (fun _ prev => 2 * prev - 1) i
    have htail0 : tailAnc 0 = p2 := rfl
    have htailS : ∀ i, tailAnc (i + 1) = 2 * tailAnc i - 1 := fun _ => rfl
    have htail_prop : ∀ i : ℕ, tailAnc i % 10 = 1 ∧ orbitMin T10 (tailAnc i) = r j ∧
        r j < tailAnc i ∧ tailAnc i < tailAnc (i + 1) ∧ 7 * tailAnc i < 512 * 2 ^ i * r j := by
      intro i
      induction i with
      | zero =>
        obtain ⟨_, hlt, _⟩ := T10_digit1_pred hp2_10 (by omega)
        rw [htailS 0, htail0]
        exact ⟨hp2_10, hp2_min, by omega, hlt, by simpa using hp2_lt⟩
      | succ i ihi =>
        obtain ⟨h10, hmin, hgt, _, hbound⟩ := ihi
        obtain ⟨h10', hlt', hstep'⟩ := T10_digit1_pred h10 (by omega)
        have hmin' : orbitMin T10 (2 * tailAnc i - 1) = r j := by
          obtain ⟨k1, hk1⟩ := orbitMin_mem T10 (tailAnc i)
          rw [hmin] at hk1
          refine orbitMin_of_reaches (k := k1 + 1) ?_ hrj_min ?_
          · rw [Function.iterate_succ_apply, hstep', hk1]
          · intro m hm
            cases m with
            | zero => simp; omega
            | succ m => rw [Function.iterate_succ_apply, hstep', ← hmin]; exact orbitMin_le T10 _ m
        obtain ⟨_, hlt'', _⟩ := T10_digit1_pred h10' (by omega)
        rw [htailS (i + 1), htailS i]
        refine ⟨h10', hmin', by omega, hlt'', ?_⟩
        have hle2 : 7 * (2 * tailAnc i - 1) ≤ 2 * (7 * tailAnc i) := by omega
        have hmul2 : 512 * 2 ^ (i + 1) * r j = 2 * (512 * 2 ^ i * r j) := by rw [pow_succ]; ring
        omega
    let anc : ℕ → ℕ := fun i => match i with
      | 0 => r j
      | 1 => p1
      | i + 2 => tailAnc i
    refine ⟨anc, rfl, ?_, ?_, hp1_lt, fun i => (htail_prop i).2.2.2.2⟩
    · intro i
      match i with
      | 0 => exact ⟨hrj_odd, hrj_min, le_rfl⟩
      | 1 => exact ⟨hp1_odd, hp1_min, hr_p1.le⟩
      | i + 2 =>
        have h := htail_prop i
        change tailAnc i % 2 = 1 ∧ orbitMin T10 (tailAnc i) = r j ∧ r j ≤ tailAnc i
        exact ⟨by omega, h.2.1, h.2.2.1.le⟩
    · refine strictMono_nat_of_lt_succ fun i => ?_
      match i with
      | 0 => exact hr_p1
      | 1 => exact hp1_p2
      | i + 2 => exact (htail_prop i).2.2.2.1
  let ancOf : ℕ → ℕ → ℕ := fun j i =>
    if h : 1 ≤ j then Classical.choose (hanc_ex j h) i else 0
  refine ⟨r, ancOf, hr_pos, hr_min, hr_strict, hr_growth, fun j hj => ?_⟩
  have hs := Classical.choose_spec (hanc_ex j hj)
  have heq : ancOf j = Classical.choose (hanc_ex j hj) := by ext i; simp [ancOf, hj]
  rwa [heq]

private theorem decimal_escape_trunc_params {ε : ℝ} (hε : 0 < ε) :
    ∃ (η : ℝ) (E I : ℕ), 0 < η ∧ 1 ≤ E ∧ 2 ≤ I ∧
      93 / 80 - ε / 2 ≤
        (16 / (15 * (1 + η))) * (1 - (1 / 4 : ℝ) ^ E) *
          (1 + 1 / 16 + (7 / 512) * (2 - (1 / 2 : ℝ) ^ (I - 1))) := by
  let δ0 : ℝ := min (1 / 10) (ε / 12)
  have hδ0_pos : 0 < δ0 := lt_min (by norm_num) (by linarith)
  have hδ0_le1 : δ0 ≤ 1 / 10 := min_le_left _ _
  have hδ0_le2 : δ0 ≤ ε / 12 := min_le_right _ _
  obtain ⟨E, hE⟩ := exists_nat_gt (1 / δ0)
  obtain ⟨I0, hI0⟩ := exists_nat_gt (1 / δ0)
  let E1 := max 1 E
  let I1 := max 2 (I0 + 1)
  have h4E : (1 / 4 : ℝ) ^ E1 ≤ δ0 := by
    have h1 : 1 + (E1 : ℝ) * 3 ≤ (4 : ℝ) ^ E1 := by
      simpa [show (4 : ℝ) - 1 = 3 by norm_num] using bernoulli_ge_one_add_t11 (by norm_num : (1 : ℝ) < 4) E1
    have h2 : 1 / δ0 < (4 : ℝ) ^ E1 := by
      have : (E : ℝ) ≤ (E1 : ℝ) := by exact_mod_cast le_max_right 1 E
      linarith
    rw [one_div_pow, div_le_iff₀ (pow_pos (by norm_num) E1)]
    have hmul := (div_lt_iff₀ hδ0_pos).mp h2
    linarith [show δ0 * (4 : ℝ) ^ E1 = (4 : ℝ) ^ E1 * δ0 by ring]
  have h2I : (1 / 2 : ℝ) ^ (I1 - 1) ≤ δ0 := by
    have h1 : 1 + ((I1 - 1 : ℕ) : ℝ) * 1 ≤ (2 : ℝ) ^ (I1 - 1) := by
      simpa [show (2 : ℝ) - 1 = 1 by norm_num] using bernoulli_ge_one_add_t11 (by norm_num : (1 : ℝ) < 2) (I1 - 1)
    have h2 : 1 / δ0 < (2 : ℝ) ^ (I1 - 1) := by
      have : (I0 : ℝ) ≤ ((I1 - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : I0 ≤ I1 - 1)
      linarith
    rw [one_div_pow, div_le_iff₀ (pow_pos (by norm_num) (I1 - 1))]
    have hmul := (div_lt_iff₀ hδ0_pos).mp h2
    linarith [show δ0 * (2 : ℝ) ^ (I1 - 1) = (2 : ℝ) ^ (I1 - 1) * δ0 by ring]
  refine ⟨δ0, E1, I1, hδ0_pos, le_max_left _ _, le_max_left _ _, ?_⟩
  have h1_div : 1 - δ0 ≤ 1 / (1 + δ0) := by
    rw [le_div_iff₀ (by linarith : 0 < 1 + δ0)]; nlinarith
  have h1 : (16 / 15 : ℝ) * (1 - δ0) ≤ 16 / (15 * (1 + δ0)) := by
    have : 16 / (15 * (1 + δ0)) = (16 / 15 : ℝ) * (1 / (1 + δ0)) := by
      rw [mul_one_div, div_div]
    rw [this]; exact mul_le_mul_of_nonneg_left h1_div (by norm_num)
  have h2 : 1 - δ0 ≤ 1 - (1 / 4 : ℝ) ^ E1 := by linarith
  have h3 : (279 / 256 : ℝ) - (7 / 512 : ℝ) * δ0 ≤
      1 + 1 / 16 + (7 / 512 : ℝ) * (2 - (1 / 2 : ℝ) ^ (I1 - 1)) := by linarith
  have hprod1 : (16 / 15 : ℝ) * (1 - δ0) * (1 - δ0) ≤
      (16 / (15 * (1 + δ0))) * (1 - (1 / 4 : ℝ) ^ E1) :=
    mul_le_mul h1 h2 (by linarith) (by positivity)
  have hprod2 : (16 / 15 : ℝ) * (1 - δ0) * (1 - δ0) * ((279 / 256 : ℝ) - (7 / 512 : ℝ) * δ0) ≤
      (16 / (15 * (1 + δ0))) * (1 - (1 / 4 : ℝ) ^ E1) *
        (1 + 1 / 16 + (7 / 512 : ℝ) * (2 - (1 / 2 : ℝ) ^ (I1 - 1))) :=
    mul_le_mul hprod1 h3 (by linarith)
      (mul_nonneg (by positivity) (by linarith : (0 : ℝ) ≤ 1 - (1 / 4 : ℝ) ^ E1))
  have hexpand : 93 / 80 - ε / 2 ≤
      (16 / 15 : ℝ) * (1 - δ0) * (1 - δ0) * ((279 / 256 : ℝ) - (7 / 512 : ℝ) * δ0) := by
    have hsq : 1 - 2 * δ0 ≤ (1 - δ0) * (1 - δ0) := by nlinarith
    have hmid : (16 / 15 : ℝ) * (1 - 2 * δ0) * ((279 / 256 : ℝ) - (7 / 512 : ℝ) * δ0) ≤
        (16 / 15 : ℝ) * (1 - δ0) * (1 - δ0) * ((279 / 256 : ℝ) - (7 / 512 : ℝ) * δ0) := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 16 / 15))
        (by linarith : (0 : ℝ) ≤ (279 / 256 : ℝ) - (7 / 512 : ℝ) * δ0)
      linarith [show (16 / 15 : ℝ) * ((1 - δ0) * (1 - δ0)) * ((279 / 256 : ℝ) - (7 / 512 : ℝ) * δ0) =
          (16 / 15 : ℝ) * (1 - δ0) * (1 - δ0) * ((279 / 256 : ℝ) - (7 / 512 : ℝ) * δ0) by ring]
    have hquad : 93 / 80 - ε / 2 ≤
        (16 / 15 : ℝ) * (1 - 2 * δ0) * ((279 / 256 : ℝ) - (7 / 512 : ℝ) * δ0) := by
      have hexp : (16 / 15 : ℝ) * (1 - 2 * δ0) * ((279 / 256 : ℝ) - (7 / 512 : ℝ) * δ0) =
          93 / 80 - (1123 / 480 : ℝ) * δ0 + (7 / 240 : ℝ) * (δ0 * δ0) := by ring
      have hsq0 : 0 ≤ δ0 * δ0 := mul_nonneg hδ0_pos.le hδ0_pos.le
      linarith
    exact hquad.trans hmid
  exact hexpand.trans hprod2

private noncomputable def decimalCutFinset (r : ℕ → ℕ) (t : ℝ) : Finset ℕ :=
  @Finset.filter ℕ (fun j => (r j : ℝ) ≤ t) (Classical.decPred _) (Finset.Icc 1 (⌊t⌋₊ + 1))

private noncomputable def decimalCutSum (r : ℕ → ℕ) (B : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ decimalCutFinset r t, ((r j - B : ℕ) : ℝ)

private theorem decimal_escape_dyadic_A_lb {r : ℕ → ℕ} {B m E : ℕ} {η : ℝ}
    (hη_pos : 0 < η) (hr_strict : StrictMono r)
    (hr_growth : ∀ j : ℕ, 2 * r (j + 1) ≤ 7 * r j + 1)
    (hm1 : 1 ≤ m) (hrm_ge : ((B : ℝ) + 1 / 5) / η + (B : ℝ) ≤ (r m : ℝ))
    (Y : ℝ) (hY : (2 : ℝ) ^ (2 * E) * (r m : ℝ) ≤ Y) :
    (16 / (15 * (1 + η))) * (1 - (1 / 4 : ℝ) ^ E) * Y -
      (E : ℝ) * ((4 / (5 * (1 + η))) * (r m : ℝ) + (B : ℝ)) ≤
      ∑ e ∈ Finset.range (2 * E), decimalCutSum r B (Y / (2 : ℝ) ^ e) := by
  classical
  let A : ℝ → ℝ := decimalCutSum r B
  have hA_lb : ∀ t : ℝ, (r m : ℝ) ≤ t → (2 / (5 * (1 + η))) * (t - (r m : ℝ)) ≤ A t := by
    intro t ht
    let S := (Finset.Icc m (⌊t⌋₊ + 1)).filter (fun j => (r j : ℝ) ≤ t)
    have hm_le_t : m ≤ ⌊t⌋₊ := by
      have : (m : ℝ) ≤ t := le_trans (by exact_mod_cast hr_strict.id_le m) ht
      exact Nat.le_floor this
    have hm_mem : m ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩, ht⟩
    let kmax : ℕ := S.max' ⟨m, hm_mem⟩
    have hkm_mem := Finset.mem_filter.mp (Finset.max'_mem S ⟨m, hm_mem⟩)
    have hm_le_k : m ≤ kmax := (Finset.mem_Icc.mp hkm_mem.1).1
    have hrk_gt : t < (r (kmax + 1) : ℝ) := by
      by_contra hle; push Not at hle
      have hk1_le : kmax + 1 ≤ ⌊t⌋₊ := Nat.le_floor (le_trans (by exact_mod_cast hr_strict.id_le (kmax + 1)) hle)
      have hk1_mem : kmax + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hle⟩
      have := Finset.le_max' S (kmax + 1) hk1_mem; omega
    have hIcc_sub : Finset.Icc m kmax ⊆ decimalCutFinset r t := by
      intro j hj
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
      have hrj_le : (r j : ℝ) ≤ t :=
        (by exact_mod_cast hr_strict.monotone h2 : (r j : ℝ) ≤ (r kmax : ℝ)).trans hkm_mem.2
      have hj_le : j ≤ ⌊t⌋₊ := Nat.le_floor (le_trans (by exact_mod_cast hr_strict.id_le j) hrj_le)
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hrj_le⟩
    have hterm_ge : ∀ j ∈ Finset.Icc m kmax,
        (r (j + 1) : ℝ) - (r j : ℝ) ≤ (5 / 2 : ℝ) * (1 + η) * ((r j - B : ℕ) : ℝ) := by
      intro j hj
      have hmj := (Finset.mem_Icc.mp hj).1
      have hrm_le_rj : (r m : ℝ) ≤ (r j : ℝ) := by exact_mod_cast hr_strict.monotone hmj
      have hB_le : (B : ℝ) ≤ (r j : ℝ) := by linarith [div_nonneg (by positivity : (0 : ℝ) ≤ (B : ℝ) + 1 / 5) hη_pos.le]
      have hB_le_nat : B ≤ r j := by exact_mod_cast hB_le
      have hcast_sub : ((r j - B : ℕ) : ℝ) = (r j : ℝ) - (B : ℝ) := Nat.cast_sub hB_le_nat
      have hη_bound : (B : ℝ) + 1 / 5 ≤ η * ((r j : ℝ) - (B : ℝ)) := by
        have h1 : ((B : ℝ) + 1 / 5) / η ≤ (r j : ℝ) - (B : ℝ) := by linarith
        have h2 := (div_le_iff₀ hη_pos).mp h1
        linarith [show ((r j : ℝ) - (B : ℝ)) * η = η * ((r j : ℝ) - (B : ℝ)) by ring]
      have hgr : 2 * (r (j + 1) : ℝ) ≤ 7 * (r j : ℝ) + 1 := by exact_mod_cast hr_growth j
      rw [hcast_sub]
      have hexp : (5 / 2 : ℝ) * (1 + η) * ((r j : ℝ) - (B : ℝ)) =
          (5 / 2 : ℝ) * ((r j : ℝ) - (B : ℝ)) + (5 / 2 : ℝ) * (η * ((r j : ℝ) - (B : ℝ))) := by ring
      linarith
    have htelesc : (r (kmax + 1) : ℝ) - (r m : ℝ) =
        ∑ j ∈ Finset.Icc m kmax, ((r (j + 1) : ℝ) - (r j : ℝ)) := by
      have hshift : Finset.Icc m kmax = (Finset.range (kmax + 1 - m)).map (addLeftEmbedding m) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨j - m, by omega, by omega⟩
        · rintro ⟨d, hd, rfl⟩; omega
      rw [hshift, Finset.sum_map]
      have hsum_r := Finset.sum_range_sub (fun d => (r (m + d) : ℝ)) (kmax + 1 - m)
      have heq_f : ∀ d : ℕ, (r (m + (d + 1)) : ℝ) - (r (m + d) : ℝ) =
          (r ((addLeftEmbedding m d) + 1) : ℝ) - (r (addLeftEmbedding m d) : ℝ) := fun d => by
        simp [addLeftEmbedding_apply, Nat.add_assoc]
      simp_rw [← heq_f]
      rw [hsum_r, show m + (kmax + 1 - m) = kmax + 1 by omega]
      simp
    have hsum_le : (r (kmax + 1) : ℝ) - (r m : ℝ) ≤ (5 / 2 : ℝ) * (1 + η) * A t := by
      calc (r (kmax + 1) : ℝ) - (r m : ℝ)
          = ∑ j ∈ Finset.Icc m kmax, ((r (j + 1) : ℝ) - (r j : ℝ)) := htelesc
        _ ≤ ∑ j ∈ Finset.Icc m kmax, (5 / 2 : ℝ) * (1 + η) * ((r j - B : ℕ) : ℝ) :=
            Finset.sum_le_sum hterm_ge
        _ = (5 / 2 : ℝ) * (1 + η) * ∑ j ∈ Finset.Icc m kmax, ((r j - B : ℕ) : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (5 / 2 : ℝ) * (1 + η) * A t :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum_of_subset_of_nonneg hIcc_sub (fun _ _ _ => Nat.cast_nonneg _))
              (by positivity)
    have hden_pos : 0 < 5 * (1 + η) := by positivity
    have h1 : t - (r m : ℝ) ≤ (5 / 2 : ℝ) * (1 + η) * A t := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hden_pos.le)
    have hrhs_eq : (2 / (5 * (1 + η))) * ((5 / 2 : ℝ) * (1 + η) * A t) = A t := by
      field_simp [show (1 + η) ≠ 0 by linarith]
    linarith
  let C_pair : ℝ := (4 / (5 * (1 + η))) * (r m : ℝ) + (B : ℝ)
  have hpair : ∀ t : ℝ, 2 * (r m : ℝ) ≤ t →
      (4 / (5 * (1 + η))) * t - C_pair ≤ A t + A (t / 2) := by
    intro t ht
    have hrm_le_half : (r m : ℝ) ≤ t / 2 := by linarith
    have hrm_le_t : (r m : ℝ) ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) (r m)]
    by_cases hex : ∃ j : ℕ, 1 ≤ j ∧ t / 2 < (r j : ℝ) ∧ (r j : ℝ) ≤ t
    · obtain ⟨j0, hj01, hj0_gt, hj0_le⟩ := hex
      have hA_jump : A (t / 2) + ((r j0 - B : ℕ) : ℝ) ≤ A t := by
        have hnot : j0 ∉ decimalCutFinset r (t / 2) := by
          intro hmem; linarith [(Finset.mem_filter.mp hmem).2]
        have hj0_in : j0 ∈ decimalCutFinset r t := by
          have hj_le : j0 ≤ ⌊t⌋₊ := Nat.le_floor (le_trans (by exact_mod_cast hr_strict.id_le j0) hj0_le)
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj01, by omega⟩, hj0_le⟩
        have hsub : insert j0 (decimalCutFinset r (t / 2)) ⊆ decimalCutFinset r t := by
          intro j hj
          rcases Finset.mem_insert.mp hj with rfl | hj1
          · exact hj0_in
          · simp only [decimalCutFinset, Finset.mem_filter, Finset.mem_Icc] at hj1 ⊢
            have hfl := Nat.floor_mono (by linarith : t / 2 ≤ t)
            exact ⟨⟨hj1.1.1, by omega⟩, by linarith⟩
        have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun j _ _ => Nat.cast_nonneg (α := ℝ) (r j - B))
        rw [Finset.sum_insert hnot] at hsum
        change ((r j0 - B : ℕ) : ℝ) + A (t / 2) ≤ A t at hsum
        linarith
      have hj0_sub : t / 2 - (B : ℝ) ≤ ((r j0 - B : ℕ) : ℝ) := by
        by_cases hB : B ≤ r j0
        · rw [Nat.cast_sub hB]; linarith
        · have : (r j0 : ℝ) < (B : ℝ) := by exact_mod_cast (by omega : r j0 < B)
          linarith [Nat.cast_nonneg (α := ℝ) (r j0 - B)]
      have hhalf := hA_lb (t / 2) hrm_le_half
      rw [mul_sub] at hhalf
      have hη_ge : 4 / (5 * (1 + η)) ≤ 2 / (5 * (1 + η)) + 1 / 2 := by
        have hden : (0 : ℝ) < 5 * (1 + η) := by positivity
        have : 2 / (5 * (1 + η)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hden (by norm_num)]; linarith
        linarith [show 4 / (5 * (1 + η)) = 2 * (2 / (5 * (1 + η))) by ring]
      have ht_nn : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) (r m)]
      have h45 := mul_le_mul_of_nonneg_right hη_ge ht_nn
      rw [add_mul] at h45
      dsimp only [C_pair]
      linarith [show (2 / (5 * (1 + η))) * (t / 2) = (1 / 2 : ℝ) * ((2 / (5 * (1 + η))) * t) by ring,
        show (4 / (5 * (1 + η))) * (r m : ℝ) = 2 * ((2 / (5 * (1 + η))) * (r m : ℝ)) by ring]
    · push Not at hex
      have hA_eq : A t ≤ A (t / 2) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => Nat.cast_nonneg _)
        intro j hj
        simp only [decimalCutFinset, Finset.mem_filter, Finset.mem_Icc] at hj ⊢
        have hle_half : (r j : ℝ) ≤ t / 2 := by
          by_contra hgt; push Not at hgt
          exact absurd hj.2 (not_le.mpr (hex j hj.1.1 hgt))
        have hj_fl : j ≤ ⌊t / 2⌋₊ :=
          Nat.le_floor (le_trans (by exact_mod_cast hr_strict.id_le j) hle_half)
        exact ⟨⟨hj.1.1, by omega⟩, hle_half⟩
      have ht_lb := hA_lb t hrm_le_t
      rw [mul_sub] at ht_lb
      dsimp only [C_pair]
      linarith [Nat.cast_nonneg (α := ℝ) B,
        show (4 / (5 * (1 + η))) * t = 2 * ((2 / (5 * (1 + η))) * t) by ring,
        show (4 / (5 * (1 + η))) * (r m : ℝ) = 2 * ((2 / (5 * (1 + η))) * (r m : ℝ)) by ring]
  have hsplit_2E : ∀ n : ℕ, ∑ e ∈ Finset.range (2 * n), A (Y / (2 : ℝ) ^ e) =
      ∑ k ∈ Finset.range n, (A (Y / (4 : ℝ) ^ k) + A ((Y / (4 : ℝ) ^ k) / 2)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ihn]
      have h4 : (2 : ℝ) ^ (2 * n) = (4 : ℝ) ^ n := by rw [pow_mul]; norm_num
      have h4_2 : (2 : ℝ) ^ (2 * n + 1) = (4 : ℝ) ^ n * 2 := by rw [pow_succ, h4]
      rw [h4, h4_2, div_div]; ring
  change (16 / (15 * (1 + η))) * (1 - (1 / 4 : ℝ) ^ E) * Y - (E : ℝ) * C_pair ≤
    ∑ e ∈ Finset.range (2 * E), A (Y / (2 : ℝ) ^ e)
  rw [hsplit_2E E]
  have hterm_k : ∀ k ∈ Finset.range E,
      (4 / (5 * (1 + η))) * (Y / (4 : ℝ) ^ k) - C_pair ≤
        A (Y / (4 : ℝ) ^ k) + A ((Y / (4 : ℝ) ^ k) / 2) := by
    intro k hk
    apply hpair (Y / (4 : ℝ) ^ k)
    rw [le_div_iff₀ (pow_pos (by norm_num) k)]
    have hk_lt : k < E := Finset.mem_range.mp hk
    have hpow_le : 2 * (4 : ℝ) ^ k ≤ (2 : ℝ) ^ (2 * E) := by
      have : 2 * (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k + 1) := by
        rw [pow_succ, pow_mul]; norm_num; ring
      rw [this]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hmul := mul_le_mul_of_nonneg_right hpow_le (Nat.cast_nonneg (α := ℝ) (r m))
    linarith [show 2 * (r m : ℝ) * (4 : ℝ) ^ k = 2 * (4 : ℝ) ^ k * (r m : ℝ) by ring]
  have hgeom4 : ∑ k ∈ Finset.range E, ((1 / 4 : ℝ) ^ k) = (4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ E) := by
    rw [geom_sum_eq (by norm_num : (1 / 4 : ℝ) ≠ 1),
      show (1 / 4 : ℝ) - 1 = -(3 / 4 : ℝ) by norm_num]; ring
  calc (16 / (15 * (1 + η))) * (1 - (1 / 4 : ℝ) ^ E) * Y - (E : ℝ) * C_pair
      = (4 / (5 * (1 + η))) * Y * ((4 / 3 : ℝ) * (1 - (1 / 4 : ℝ) ^ E)) - (E : ℝ) * C_pair := by
          field_simp [show (1 + η) ≠ 0 by linarith]; ring
    _ = (4 / (5 * (1 + η))) * Y * (∑ k ∈ Finset.range E, (1 / 4 : ℝ) ^ k) - (E : ℝ) * C_pair := by
        rw [hgeom4]
    _ = ∑ k ∈ Finset.range E, ((4 / (5 * (1 + η))) * (Y / (4 : ℝ) ^ k) - C_pair) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        rw [one_div_pow, div_eq_mul_inv]; ring
    _ ≤ ∑ k ∈ Finset.range E, (A (Y / (4 : ℝ) ^ k) + A ((Y / (4 : ℝ) ^ k) / 2)) :=
        Finset.sum_le_sum hterm_k

/-- **Theorem 11 Decimal Escaping-Orbit First Moment `≥ 93 / 80` (Paper 4, Theorem 11 / U4):**
Stated with satisfiable hypothesis `n0 ≥ 1` (mirroring `least_T3_exception_shape`): for every
positive integer `n0 ≥ 1`, EITHER its `T_10`-orbit has a bounded subsequence
(`∃ M, ∀ K, ∃ k ≥ K, T10^[k] n0 ≤ M`), OR it escapes to infinity and the truncated natural-excess
first moment satisfies
`∀ B : ℕ, ∀ ε > 0, ∃ X0 : ℕ, ∀ X ≥ X0, (93 / 80 - ε) * X ≤ ∑_{1 ≤ n ≤ X} (orbitMin T10 n - B)_+`,
where `(orbitMin T10 n - B)_+ := ((orbitMin T10 n - B : ℕ) : ℝ) = max(orbitMin T10 n - B, 0)`
is natural subtraction (positive part) cast to `ℝ`. -/
theorem decimal_escape_first_moment_ge_93_80 {n0 : ℕ} (hn0 : 1 ≤ n0) :
    (∃ M : ℕ, ∀ K : ℕ, ∃ k ≥ K, T10^[k] n0 ≤ M) ∨
    (∀ (B : ℕ) (ε : ℝ), 0 < ε →
      ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
        (93 / 80 - ε) * (X : ℝ) ≤
          ∑ n ∈ Finset.Icc 1 X, ((orbitMin T10 n - B : ℕ) : ℝ)) := by
  by_cases hesc : ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M < T10^[k] n0
  · right
    classical
    obtain ⟨r, ancOf, hr_pos, hr_min, hr_strict, hr_growth, hanc_spec⟩ :=
      decimal_escape_suffix_min_and_ancestors hn0 hesc
    intro B ε hε
    obtain ⟨η, E, I, hη_pos, hE1, hI2, hfactor_ge⟩ := decimal_escape_trunc_params hε
    -- Pick starting index `m ≥ 1` with `r m ≥ (B + 1/5) / η + B`
    let m : ℕ := max 1 (⌈((B : ℝ) + 1 / 5) / η + (B : ℝ)⌉₊)
    have hm1 : 1 ≤ m := le_max_left _ _
    have hrm_ge : ((B : ℝ) + 1 / 5) / η + (B : ℝ) ≤ (r m : ℝ) := by
      have h1 : m ≤ r m := hr_strict.id_le m
      have h2 : ((⌈((B : ℝ) + 1 / 5) / η + (B : ℝ)⌉₊ : ℕ) : ℝ) ≤ (m : ℝ) := by
        exact_mod_cast le_max_right 1 _
      have h3 : (m : ℝ) ≤ (r m : ℝ) := by exact_mod_cast h1
      exact (Nat.le_ceil _).trans (h2.trans h3)
    -- Define cutoff sum `A t = ∑_{1 ≤ j, r j ≤ t} (r j - B)_+`
    let A : ℝ → ℝ := decimalCutSum r B
    let C_pair : ℝ := (4 / (5 * (1 + η))) * (r m : ℝ) + (B : ℝ)
    have hdyadic_sum : ∀ Y : ℝ, (2 : ℝ) ^ (2 * E) * (r m : ℝ) ≤ Y →
        (16 / (15 * (1 + η))) * (1 - (1 / 4 : ℝ) ^ E) * Y - (E : ℝ) * C_pair ≤
          ∑ e ∈ Finset.range (2 * E), A (Y / (2 : ℝ) ^ e) :=
      fun Y hY => decimal_escape_dyadic_A_lb hη_pos hr_strict hr_growth hm1 hrm_ge Y hY
    -- Step 4: Ancestor scale factors `cScale i` and disjoint injection into `Finset.Icc 1 X`
    let cScale : ℕ → ℝ := fun i => match i with
      | 0 => 1
      | 1 => 16
      | i + 2 => (512 / 7 : ℝ) * (2 : ℝ) ^ i
    have hcScale_pos : ∀ i : ℕ, 0 < cScale i := fun i => by
      cases i with
      | zero => norm_num [cScale]
      | succ i => cases i with
        | zero => norm_num [cScale]
        | succ i => dsimp only [cScale]; positivity
    have hanc_le_scale : ∀ (j i : ℕ), 1 ≤ j → (ancOf j i : ℝ) ≤ cScale i * (r j : ℝ) := by
      intro j i hj
      have hs := hanc_spec j hj
      cases i with
      | zero => rw [hs.1]; simp [cScale]
      | succ i => cases i with
        | zero =>
          have h1 : (ancOf j 1 : ℝ) < 16 * (r j : ℝ) := by exact_mod_cast hs.2.2.2.1
          dsimp only [cScale]; linarith
        | succ i =>
          have h1 : 7 * (ancOf j (i + 2) : ℝ) < 512 * (2 : ℝ) ^ i * (r j : ℝ) := by
            exact_mod_cast hs.2.2.2.2 i
          dsimp only [cScale]; linarith
    have hsum_inv_cScale : ∑ i ∈ Finset.range (I + 2), (1 / cScale i) =
        1 + 1 / 16 + (7 / 512 : ℝ) * (2 - (1 / 2 : ℝ) ^ (I - 1)) := by
      have hsplit : ∑ i ∈ Finset.range (I + 2), (1 / cScale i) =
          1 / cScale 0 + 1 / cScale 1 + ∑ i ∈ Finset.range I, (1 / cScale (i + 2)) := by
        have h0 := Finset.sum_range_add (fun i => 1 / cScale i) 2 I
        rw [Nat.add_comm 2 I] at h0
        rw [h0, Finset.sum_range_succ, Finset.sum_range_one]
        congr 1; refine Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm]
      rw [hsplit]
      have hgeom2 : ∑ i ∈ Finset.range I, (1 / cScale (i + 2)) =
          (7 / 512 : ℝ) * (2 - (1 / 2 : ℝ) ^ (I - 1)) := by
        have hterm : ∀ i : ℕ, 1 / cScale (i + 2) = (7 / 512 : ℝ) * (1 / 2 : ℝ) ^ i := by
          intro i; dsimp only [cScale]; rw [one_div_pow]; field_simp
        simp_rw [hterm, ← Finset.mul_sum]
        rw [geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1),
          show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num]
        have hpow : (1 / 2 : ℝ) ^ I = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (I - 1) := by
          obtain ⟨K, rfl⟩ : ∃ K, I = K + 1 := ⟨I - 1, by omega⟩
          rw [Nat.add_sub_cancel, pow_succ']
        rw [hpow]; ring
      rw [hgeom2]; norm_num [cScale]
    -- Threshold `X0` large enough for all `(i, e)` cutoffs and error absorption
    let cMax : ℝ := (512 / 7 : ℝ) * (2 : ℝ) ^ I
    have hcScale_le_max : ∀ i ∈ Finset.range (I + 2), cScale i ≤ cMax := by
      intro i hi
      have hi_lt : i < I + 2 := Finset.mem_range.mp hi
      dsimp only [cMax]
      cases i with
      | zero =>
        have : (1 : ℝ) ≤ (2 : ℝ) ^ I := one_le_pow₀ (by norm_num)
        dsimp only [cScale]; linarith
      | succ i => cases i with
        | zero =>
          have : (1 : ℝ) ≤ (2 : ℝ) ^ I := one_le_pow₀ (by norm_num)
          dsimp only [cScale]; linarith
        | succ i =>
          dsimp only [cScale]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) (by norm_num)
    let C_const : ℝ := ((I + 2 : ℕ) : ℝ) * ((E : ℝ) * C_pair)
    let X0 : ℕ := max (⌈cMax * (2 : ℝ) ^ (2 * E) * (r m : ℝ)⌉₊) (⌈2 * C_const / ε⌉₊ + 1)
    refine ⟨X0, fun X hX => ?_⟩
    have hX_ge1 : cMax * (2 : ℝ) ^ (2 * E) * (r m : ℝ) ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) hX)
    have hX_ge2 : 2 * C_const / ε ≤ (X : ℝ) :=
      (Nat.le_ceil _).trans (by
        have : ⌈2 * C_const / ε⌉₊ ≤ X := le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hX)
        exact_mod_cast this)
    -- For each `i < I + 2` and `e < 2 * E`, define the disjoint finset `S_ie` of `2^e * ancOf j i ∈ [1, X]`
    let Jset : ℕ → ℕ → Finset ℕ := fun i e =>
      decimalCutFinset r ((X : ℝ) / cScale i / (2 : ℝ) ^ e)
    let Ttriple : Finset (ℕ × ℕ × ℕ) :=
      (Finset.range (I + 2)).biUnion fun i =>
        (Finset.range (2 * E)).biUnion fun e =>
          (Jset i e).image fun j => (i, e, j)
    let phi : ℕ × ℕ × ℕ → ℕ := fun p => 2 ^ p.2.1 * ancOf p.2.2 p.1
    have hphi_mem : ∀ p ∈ Ttriple, phi p ∈ Finset.Icc 1 X ∧ orbitMin T10 (phi p) = r p.2.2 := by
      intro p hp
      simp only [Ttriple, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hp
      obtain ⟨i, _, e, _, j, hj, rfl⟩ := hp
      have hj_mem := Finset.mem_filter.mp hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_mem.1).1
      have hrj_le : (r j : ℝ) ≤ (X : ℝ) / cScale i / (2 : ℝ) ^ e := hj_mem.2
      have hspec := hanc_spec j hj1
      have hanc_ge : r j ≤ ancOf j i := (hspec.2.1 i).2.2
      have hanc_pos : 1 ≤ ancOf j i := le_trans (hr_pos j) hanc_ge
      have hphi_ge1 : 1 ≤ 2 ^ e * ancOf j i := Nat.mul_pos (Nat.two_pow_pos e) hanc_pos
      have hphi_leX : 2 ^ e * ancOf j i ≤ X := by
        have h1 : ((2 ^ e * ancOf j i : ℕ) : ℝ) ≤ (X : ℝ) := by
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
          have h2 := hanc_le_scale j i hj1
          have h3 : (2 : ℝ) ^ e * (cScale i * (r j : ℝ)) ≤ (X : ℝ) := by
            have h4 := (le_div_iff₀ (pow_pos (by norm_num) e)).mp hrj_le
            have h5 := (le_div_iff₀ (hcScale_pos i)).mp (by linarith : (r j : ℝ) * (2 : ℝ) ^ e ≤ (X : ℝ) / cScale i)
            linarith [show (2 : ℝ) ^ e * (cScale i * (r j : ℝ)) = (r j : ℝ) * (2 : ℝ) ^ e * cScale i by ring]
          have hmul := mul_le_mul_of_nonneg_left h2 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) e)
          linarith
        exact_mod_cast h1
      refine ⟨Finset.mem_Icc.mpr ⟨hphi_ge1, hphi_leX⟩, ?_⟩
      exact orbitMin_two_pow_mul_T10 (hr_min j) (hspec.2.1 i).2.1 hanc_ge
    have hphi_inj : Set.InjOn phi (Ttriple : Set (ℕ × ℕ × ℕ)) := by
      rintro ⟨i1, e1, j1⟩ hp1 ⟨i2, e2, j2⟩ hp2 heq
      have hm1 := (hphi_mem _ (Finset.mem_coe.mp hp1)).2
      have hm2 := (hphi_mem _ (Finset.mem_coe.mp hp2)).2
      have hr_eq : r j1 = r j2 := hm1.symm.trans (by rw [heq, hm2])
      have hj_eq : j1 = j2 := hr_strict.injective hr_eq
      subst hj_eq
      have hj1 : 1 ≤ j1 := by
        simp only [Finset.mem_coe, Ttriple, Jset, decimalCutFinset, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_filter, Finset.mem_Icc] at hp1
        obtain ⟨_, _, _, _, _, ⟨⟨h1, _⟩, _⟩, h⟩ := hp1
        cases h; exact h1
      have hodd1 := ((hanc_spec j1 hj1).2.1 i1).1
      have hodd2 := ((hanc_spec j1 hj1).2.1 i2).1
      have hanc_eq : ancOf j1 i1 = ancOf j1 i2 := by
        have h1 := oddPart_two_pow_mul (v := e1) hodd1
        have h2 := oddPart_two_pow_mul (v := e2) hodd2
        dsimp only [phi] at heq
        rw [← h1, heq, h2]
      have hi_eq : i1 = i2 := (hanc_spec j1 hj1).2.2.1.injective hanc_eq
      subst hi_eq
      dsimp only [phi] at heq
      have hanc_pos : 0 < ancOf j1 i1 := by
        have := ((hanc_spec j1 hj1).2.1 i1).2.2; have := hr_pos j1; omega
      have h2eq : 2 ^ e1 = 2 ^ e2 := Nat.eq_of_mul_eq_mul_right hanc_pos heq
      have he_eq : e1 = e2 := Nat.pow_right_injective (by decide : 1 < 2) h2eq
      subst he_eq; rfl
    -- Sum over `Ttriple.image phi ⊆ Finset.Icc 1 X`
    have hsum_img_le : ∑ p ∈ Ttriple, ((r p.2.2 - B : ℕ) : ℝ) ≤
        ∑ n ∈ Finset.Icc 1 X, ((orbitMin T10 n - B : ℕ) : ℝ) := by
      have hsub : Ttriple.image phi ⊆ Finset.Icc 1 X := by
        intro n hn
        obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
        exact (hphi_mem p hp).1
      calc ∑ p ∈ Ttriple, ((r p.2.2 - B : ℕ) : ℝ)
          = ∑ p ∈ Ttriple, ((orbitMin T10 (phi p) - B : ℕ) : ℝ) :=
            Finset.sum_congr rfl fun p hp => by rw [(hphi_mem p hp).2]
        _ = ∑ n ∈ Ttriple.image phi, ((orbitMin T10 n - B : ℕ) : ℝ) := by
            rw [Finset.sum_image (f := fun n => ((orbitMin T10 n - B : ℕ) : ℝ)) hphi_inj]
        _ ≤ ∑ n ∈ Finset.Icc 1 X, ((orbitMin T10 n - B : ℕ) : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.cast_nonneg _)
    -- Evaluate `∑ p ∈ Ttriple` as nested sums of `A`
    have htriple_eq : ∑ p ∈ Ttriple, ((r p.2.2 - B : ℕ) : ℝ) =
        ∑ i ∈ Finset.range (I + 2), ∑ e ∈ Finset.range (2 * E),
          A ((X : ℝ) / cScale i / (2 : ℝ) ^ e) := by
      have hdisj_i : Set.PairwiseDisjoint (Finset.range (I + 2) : Set ℕ) (fun i =>
          (Finset.range (2 * E)).biUnion fun e => (Jset i e).image fun j => (i, e, j)) := by
        intro i1 _ i2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_biUnion, Finset.mem_image] at hp1 hp2
        obtain ⟨_, _, _, _, rfl⟩ := hp1
        obtain ⟨_, _, _, _, h⟩ := hp2
        exact hne (congrArg Prod.fst h).symm
      dsimp only [Ttriple]
      rw [Finset.sum_biUnion hdisj_i]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hdisj_e : Set.PairwiseDisjoint (Finset.range (2 * E) : Set ℕ) (fun e =>
          (Jset i e).image fun j => (i, e, j)) := by
        intro e1 _ e2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [Finset.mem_image] at hp1 hp2
        obtain ⟨_, _, rfl⟩ := hp1
        obtain ⟨_, _, h⟩ := hp2
        exact hne (congrArg (fun q => q.2.1) h).symm
      rw [Finset.sum_biUnion hdisj_e]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.sum_image (fun a _ b _ h => by cases h; rfl)]
      rfl
    -- Bound the nested sum from below using `hdyadic_sum`
    have hnested_lb :
        (16 / (15 * (1 + η))) * (1 - (1 / 4 : ℝ) ^ E) *
          (1 + 1 / 16 + (7 / 512 : ℝ) * (2 - (1 / 2 : ℝ) ^ (I - 1))) * (X : ℝ) - C_const ≤
        ∑ i ∈ Finset.range (I + 2), ∑ e ∈ Finset.range (2 * E),
          A ((X : ℝ) / cScale i / (2 : ℝ) ^ e) := by
      have hterm_i : ∀ i ∈ Finset.range (I + 2),
          (16 / (15 * (1 + η))) * (1 - (1 / 4 : ℝ) ^ E) * ((X : ℝ) / cScale i) - (E : ℝ) * C_pair ≤
            ∑ e ∈ Finset.range (2 * E), A ((X : ℝ) / cScale i / (2 : ℝ) ^ e) := by
        intro i hi
        apply hdyadic_sum ((X : ℝ) / cScale i)
        rw [le_div_iff₀ (hcScale_pos i)]
        have h1 := hcScale_le_max i hi
        have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 : ℝ) ^ (2 * E) * (r m : ℝ))
        linarith [show ((2 : ℝ) ^ (2 * E) * (r m : ℝ)) * cMax = cMax * (2 : ℝ) ^ (2 * E) * (r m : ℝ) by ring]
      calc (16 / (15 * (1 + η))) * (1 - (1 / 4 : ℝ) ^ E) *
              (1 + 1 / 16 + (7 / 512 : ℝ) * (2 - (1 / 2 : ℝ) ^ (I - 1))) * (X : ℝ) - C_const
          = (16 / (15 * (1 + η))) * (1 - (1 / 4 : ℝ) ^ E) * (X : ℝ) *
              (∑ i ∈ Finset.range (I + 2), (1 / cScale i)) - C_const := by
            rw [hsum_inv_cScale]; ring
        _ = ∑ i ∈ Finset.range (I + 2),
              ((16 / (15 * (1 + η))) * (1 - (1 / 4 : ℝ) ^ E) * ((X : ℝ) / cScale i) - (E : ℝ) * C_pair) := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Finset.mul_sum]
            dsimp only [C_const]
            congr 1; refine Finset.sum_congr rfl fun i _ => by ring
        _ ≤ ∑ i ∈ Finset.range (I + 2), ∑ e ∈ Finset.range (2 * E),
              A ((X : ℝ) / cScale i / (2 : ℝ) ^ e) :=
            Finset.sum_le_sum hterm_i
    have hC_absorb : C_const ≤ (ε / 2) * (X : ℝ) := by
      have hmul := (div_le_iff₀ hε).mp hX_ge2
      linarith [show (ε / 2) * (X : ℝ) = ((X : ℝ) * ε) / 2 by ring]
    have hmain_lb : (93 / 80 - ε / 2) * (X : ℝ) - C_const ≤
        ∑ n ∈ Finset.Icc 1 X, ((orbitMin T10 n - B : ℕ) : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right hfactor_ge (Nat.cast_nonneg (α := ℝ) X)
      linarith [hsum_img_le, htriple_eq, hnested_lb]
    rw [sub_mul] at hmain_lb ⊢
    linarith
  · left
    push Not at hesc
    exact hesc

/-! ## 5. Theorem 11(i): Classical `s = 7/8` First-Entry & Dyadic-Lift Moment Equivalence -/

private theorem T3_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ T3 n := by
  unfold T3
  split_ifs <;> omega

private theorem T3_iter_pos {n : ℕ} (hn : 1 ≤ n) (k : ℕ) : 1 ≤ T3^[k] n := by
  induction k with
  | zero => exact hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact T3_pos ih

private theorem T3_iter_two_pow_mul (e m : ℕ) :
    ∀ i ≤ e, T3^[i] (2 ^ e * m) = 2 ^ (e - i) * m := by
  intro i
  induction i with
  | zero => intro _; simp
  | succ i ih =>
    intro hie
    rw [Function.iterate_succ_apply', ih (by omega)]
    obtain ⟨u, hu⟩ : ∃ u, e - i = u + 1 := ⟨e - i - 1, by omega⟩
    rw [hu, pow_succ', mul_assoc]
    unfold T3
    have hev : (2 * (2 ^ u * m)) % 2 = 0 := by omega
    rw [ite_eq_left hev]
    have : e - (i + 1) = u := by omega
    rw [this]; omega

private theorem oddPartAux_spec (fuel n : ℕ) (hn : 1 ≤ n) (hf : n ≤ fuel) :
    ∃ v : ℕ, 2 ^ v * oddPartAux fuel n = n ∧ oddPartAux fuel n % 2 = 1 := by
  induction fuel generalizing n with
  | zero => omega
  | succ fuel ih =>
    unfold oddPartAux
    split_ifs with hev
    · have h2 : 1 ≤ n / 2 := by omega
      have hle : n / 2 ≤ fuel := by omega
      obtain ⟨v, hv, hodd⟩ := ih (n / 2) h2 hle
      refine ⟨v + 1, ?_, hodd⟩
      rw [pow_succ', mul_assoc, hv]; omega
    · exact ⟨0, by simp, by omega⟩

private theorem oddPart_spec {n : ℕ} (hn : 1 ≤ n) :
    ∃ v : ℕ, 2 ^ v * oddPart n = n ∧ oddPart n % 2 = 1 :=
  oddPartAux_spec n n hn le_rfl

private theorem oddPart_eq_of_two_pow_mul {e m : ℕ} (hm : m % 2 = 1) :
    oddPart (2 ^ e * m) = m := by
  have hpos : 1 ≤ 2 ^ e * m := by
    have : 1 ≤ 2 ^ e := Nat.one_le_pow _ _ (by decide)
    have : 1 ≤ m := by omega
    nlinarith
  obtain ⟨v, hv, hodd⟩ := oddPart_spec hpos
  have haux : ∀ (a b x y : ℕ), x % 2 = 1 → y % 2 = 1 → 2 ^ a * x = 2 ^ b * y → x = y := by
    intro a
    induction a with
    | zero =>
      intro b x y hx hy heq
      cases b with
      | zero => simpa using heq
      | succ b => rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq; omega
    | succ a iha =>
      intro b x y hx hy heq
      cases b with
      | zero => rw [pow_zero, one_mul, pow_succ', mul_assoc] at heq; omega
      | succ b =>
        rw [pow_succ', pow_succ', mul_assoc, mul_assoc] at heq
        exact iha b x y hx hy (by omega)
  exact haux v e (oddPart (2 ^ e * m)) m hodd hm hv

private theorem T3_reaches_collatzOddAccel {x : ℕ} (hx_odd : x % 2 = 1) :
    ∃ t : ℕ, 1 ≤ t ∧ T3^[t] x = collatzOddAccel x ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ t → collatzOddAccel x ≤ T3^[i] x := by
  have h3x : 1 ≤ 3 * x + 1 := by omega
  obtain ⟨v, hv, hodd⟩ := oddPart_spec h3x
  have hv1 : 1 ≤ v := by
    by_contra h0
    have hv0 : v = 0 := by omega
    rw [hv0, pow_zero, one_mul] at hv
    omega
  have hT3x : T3 x = 2 ^ (v - 1) * collatzOddAccel x := by
    unfold T3 collatzOddAccel
    have hne : x % 2 ≠ 0 := by omega
    rw [ite_eq_right hne]
    have hsplit : 2 ^ v = 2 * 2 ^ (v - 1) := by
      conv_lhs => rw [show v = (v - 1) + 1 by omega, pow_succ']
    conv_lhs => rw [← hv, hsplit, mul_assoc]
    exact Nat.mul_div_cancel_left (2 ^ (v - 1) * oddPart (3 * x + 1)) (by decide : 0 < 2)
  refine ⟨v, hv1, ?_, ?_⟩
  · have h1 : v = (v - 1) + 1 := by omega
    rw [h1, Function.iterate_succ_apply, hT3x, T3_iter_two_pow_mul (v - 1) _ (v - 1) le_rfl]
    simp
  · intro i hi1 hiv
    have h1 : i = (i - 1) + 1 := by omega
    rw [h1, Function.iterate_succ_apply, hT3x,
      T3_iter_two_pow_mul (v - 1) _ (i - 1) (by omega)]
    exact Nat.le_mul_of_pos_left _ (Nat.one_le_pow _ _ (by decide))

private theorem T3_reaches_of_collatzOddAccel_iter {d n b : ℕ}
    (hodd : n % 2 = 1) (hreach : collatzOddAccel^[d] n = b)
    (hgt : ∀ i < d, b < collatzOddAccel^[i] n) :
    ∃ t : ℕ, T3^[t] n = b ∧ ∀ j ≤ t, b ≤ T3^[j] n := by
  induction d generalizing n with
  | zero =>
    simp only [Function.iterate_zero_apply] at hreach
    refine ⟨0, hreach, fun j hj => ?_⟩
    have hj0 : j = 0 := by omega
    rw [hj0, Function.iterate_zero_apply, hreach]
  | succ d ih =>
    have hn_gt : b < n := by simpa using hgt 0 (Nat.zero_lt_succ d)
    obtain ⟨t1, ht1_pos, ht1_eq, ht1_ge⟩ := T3_reaches_collatzOddAccel hodd
    have hu_odd : collatzOddAccel n % 2 = 1 := by
      unfold collatzOddAccel
      obtain ⟨_, _, h⟩ := oddPart_spec (by omega : 1 ≤ 3 * n + 1)
      exact h
    have hu_reach : collatzOddAccel^[d] (collatzOddAccel n) = b := by
      rwa [← Function.iterate_succ_apply]
    have hu_gt : ∀ i < d, b < collatzOddAccel^[i] (collatzOddAccel n) := by
      intro i hi
      rw [← Function.iterate_succ_apply]
      exact hgt (i + 1) (Nat.succ_lt_succ hi)
    have hu_ge : b ≤ collatzOddAccel n := by
      cases d with
      | zero => simp only [Function.iterate_zero_apply] at hu_reach; omega
      | succ d' => exact (hu_gt 0 (Nat.zero_lt_succ d')).le
    obtain ⟨t2, ht2_eq, ht2_ge⟩ := ih hu_odd hu_reach hu_gt
    refine ⟨t2 + t1, ?_, ?_⟩
    · rw [Function.iterate_add_apply, ht1_eq, ht2_eq]
    · intro j hj
      by_cases hj0 : j = 0
      · rw [hj0, Function.iterate_zero_apply]; omega
      · by_cases hjt : j ≤ t1
        · exact le_trans hu_ge (ht1_ge j (by omega) hjt)
        · have hsub : j = (j - t1) + t1 := by omega
          rw [hsub, Function.iterate_add_apply, ht1_eq]
          exact ht2_ge (j - t1) (by omega)

/-- **Theorem 11(i): Conditional Classical First-Entry Bound & Dyadic-Lift Moment Equivalence
(Paper 4, Theorem 11(i) / U4):**
From ONLY the atomic height-reserve certificate hypotheses (`k ≥ 1`, valuation cutoff `V ≤ 42`
on the row sum `v ∈ [cap24FirstV h, V]`, any `s > 0`, bounded weights `0 ≤ W h r ≤ S`, positive
height-0 lower bound `0 < w_0 ≤ W 0 r` on unit residues, strict surplus `0 < m_* ≤ S`, and the
shared-lift row inequality at exponent `s`; `V ≤ 42` is used for the surplus exponent bump
`s' = s + m_* / (42 S)` in the reverse implication):
1. *First-entry bound:* For every `M ≥ 10`, odd unit `1 ≤ a ≤ M` (`3 ∤ a`), and real
   `X ≥ 16 M + 5`, constructs a finite set `T ⊆ [1, X]` of odd units whose first
   odd-accelerated `U_Col`-entry into `[1, M]` is `a` (with all prior `U_Col`-iterates `> M`),
   of cardinality `|T| ≥ ((1 - 2^{-6s}) / (1 + 2^{-2s})) (w_0 / S) (X / (16 M + 5))^s`
   (specializing to `|T| ≥ (13 w_0 / (18 S)) (X / (16 M + 5))^s` whenever `s ≥ 7/8`).
2. *Dyadic-lift moment equivalence:* Every positive integer enters `1` under `T_3` if and only if
   `liminf_{X → ∞} X^{-s} ∑_{X/2 < n ≤ X} (orbitMin T_3 n - 1)_+^s < ∞`. -/
theorem classical_reserve_first_entry_and_dyadic_moment_iff {k V : ℕ} (hk : 1 ≤ k) (hV : V ≤ 42)
    {s : ℝ} (hs : 0 < s)
    (W : Fin 25 → Fin (3 ^ k) → ℝ) {w0 S m_star : ℝ}
    (hw0 : 0 < w0) (hS : 0 < S) (hm_pos : 0 < m_star) (hm_le : m_star ≤ S)
    (hW_bounds : ∀ (h : Fin 25) (r : Fin (3 ^ k)), 0 ≤ W h r ∧ W h r ≤ S)
    (hW_h0 : ∀ r : Fin (3 ^ k), r.val % 3 ≠ 0 → w0 ≤ W (0 : Fin 25) r)
    (hW_row : ∀ (h : Fin 25) (x : ℕ), x % 2 = 1 → x % 3 ≠ 0 →
      W h ⟨x % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ + m_star ≤
        ∑ v ∈ Finset.Icc (cap24FirstV h) V,
          if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then
            ((2 : ℝ) ^ v / 3) ^ (-s) *
              W (cap24NextH h v)
                ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩
          else 0) :
    (∀ (M a : ℕ) (X : ℝ), 10 ≤ M → 1 ≤ a → a ≤ M → a % 2 = 1 → a % 3 ≠ 0 →
      ((16 * M + 5 : ℕ) : ℝ) ≤ X →
      ∃ T : Finset ℕ,
        (∀ n ∈ T, 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧
          ∃ d : ℕ, 1 ≤ d ∧ collatzOddAccel^[d] n = a ∧ ∀ i < d, M < collatzOddAccel^[i] n) ∧
        ((1 - (2 : ℝ) ^ (-(6 * s))) / (1 + (2 : ℝ) ^ (-(2 * s)))) * (w0 / S) *
          (X / ((16 * M + 5 : ℕ) : ℝ)) ^ s ≤ (T.card : ℝ) ∧
        ((7 / 8 : ℝ) ≤ s →
          (13 * w0 / (18 * S)) * (X / ((16 * M + 5 : ℕ) : ℝ)) ^ s ≤ (T.card : ℝ))) ∧
    ((∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, T3^[t] n = 1) ↔
      ∃ C : ℝ, ∀ X0 : ℕ, ∃ X : ℕ, X0 ≤ X ∧ 1 ≤ X ∧
        (X : ℝ) ^ (-s) *
          ∑ n ∈ Finset.Ioc (X / 2) X, (((orbitMin T3 n - 1 : ℕ) : ℝ)) ^ s ≤ C) := by
  have htree := cap24_tree_count_from_row_inequalities hk hs
    W hw0 hS hm_pos.le hW_bounds hW_h0 hW_row
  have hpart1 : ∀ (M a : ℕ) (X : ℝ), 10 ≤ M → 1 ≤ a → a ≤ M → a % 2 = 1 → a % 3 ≠ 0 →
      ((16 * M + 5 : ℕ) : ℝ) ≤ X →
      ∃ T : Finset ℕ,
        (∀ n ∈ T, 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧
          ∃ d : ℕ, 1 ≤ d ∧ collatzOddAccel^[d] n = a ∧ ∀ i < d, M < collatzOddAccel^[i] n) ∧
        ((1 - (2 : ℝ) ^ (-(6 * s))) / (1 + (2 : ℝ) ^ (-(2 * s)))) * (w0 / S) *
          (X / ((16 * M + 5 : ℕ) : ℝ)) ^ s ≤ (T.card : ℝ) ∧
        ((7 / 8 : ℝ) ≤ s →
          (13 * w0 / (18 * S)) * (X / ((16 * M + 5 : ℕ) : ℝ)) ^ s ≤ (T.card : ℝ)) := by
    intro M a X hM ha1 haM ha2 ha3 hX
    obtain ⟨v, b, hv1, h3b, hMb, hb_le, hb2, hb3⟩ := inverse_stem_first_entry_bound ha1 haM ha2 ha3
    have hb11 : 11 ≤ b := by omega
    have hb_le_X : (b : ℝ) ≤ X := le_trans (by exact_mod_cast hb_le) hX
    obtain ⟨T, hT_mem, hT_card_gen, hT_card_78⟩ := htree.1 b X hb11 hb2 hb3 hb_le_X
    have hUb : collatzOddAccel b = a := by
      unfold collatzOddAccel
      rw [h3b]
      exact oddPart_eq_of_two_pow_mul ha2
    have hX_nn : 0 ≤ X := le_trans (by exact_mod_cast (by omega : 0 ≤ b)) hb_le_X
    have hratio : X / ((16 * M + 5 : ℕ) : ℝ) ≤ X / (b : ℝ) := by
      have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
      exact div_le_div_of_nonneg_left hX_nn hb_pos (by exact_mod_cast hb_le)
    have hpow_le : (X / ((16 * M + 5 : ℕ) : ℝ)) ^ s ≤ (X / (b : ℝ)) ^ s :=
      Real.rpow_le_rpow (div_nonneg hX_nn (by positivity)) hratio hs.le
    refine ⟨T, ?_, ?_, ?_⟩
    · intro n hn
      obtain ⟨hn1, hnX, hn2, hn3, d, hd_eq, hd_gt⟩ := hT_mem n hn
      refine ⟨hn1, hnX, hn2, hn3, d + 1, Nat.succ_pos d, ?_, ?_⟩
      · rw [Function.iterate_succ_apply', hd_eq, hUb]
      · intro i hi
        by_cases hid : i < d
        · exact lt_trans hMb (hd_gt i hid)
        · have hid_eq : i = d := by omega
          rw [hid_eq, hd_eq]; exact hMb
    · have hnum_pos : 0 < 1 - (2 : ℝ) ^ (-(6 * s)) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
      have hden_pos : 0 < 1 + (2 : ℝ) ^ (-(2 * s)) := by positivity
      have hcoeff_nn : 0 ≤ ((1 - (2 : ℝ) ^ (-(6 * s))) / (1 + (2 : ℝ) ^ (-(2 * s)))) * (w0 / S) := by
        positivity
      exact (mul_le_mul_of_nonneg_left hpow_le hcoeff_nn).trans hT_card_gen
    · intro hs78
      have hcoeff_nn : 0 ≤ 13 * w0 / (18 * S) := by positivity
      exact (mul_le_mul_of_nonneg_left hpow_le hcoeff_nn).trans (hT_card_78 hs78)
  refine ⟨hpart1, ?_⟩
  constructor
  · intro huniv
    refine ⟨0, fun X0 => ⟨max X0 1, le_max_left _ _, le_max_right _ _, ?_⟩⟩
    have hsum0 : ∑ n ∈ Finset.Ioc (max X0 1 / 2) (max X0 1),
        (((orbitMin T3 n - 1 : ℕ) : ℝ)) ^ s = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn1 : 1 ≤ n := by
        have h1 := (Finset.mem_Ioc.mp hn).1
        omega
      obtain ⟨t, ht⟩ := huniv n hn1
      have hmin_le : orbitMin T3 n ≤ 1 := ht ▸ orbitMin_le T3 n t
      have hsub0 : orbitMin T3 n - 1 = 0 := by omega
      rw [hsub0, Nat.cast_zero, Real.zero_rpow hs.ne']
    rw [hsum0, mul_zero]
  · intro ⟨C, hC⟩
    by_contra hnot
    push Not at hnot
    have hex_exc : ∃ m : ℕ, 1 ≤ m ∧ ∀ t : ℕ, T3^[t] m ≠ 1 := by
      obtain ⟨n0, hn0, hno⟩ := hnot
      exact ⟨n0, hn0, hno⟩
    let a : ℕ := @Nat.find (fun m : ℕ => 1 ≤ m ∧ ∀ t : ℕ, T3^[t] m ≠ 1)
      (Classical.decPred _) hex_exc
    have ha_spec : 1 ≤ a ∧ ∀ t : ℕ, T3^[t] a ≠ 1 :=
      @Nat.find_spec (fun m : ℕ => 1 ≤ m ∧ ∀ t : ℕ, T3^[t] m ≠ 1) (Classical.decPred _) hex_exc
    have ha_min : ∀ n : ℕ, 1 ≤ n → n < a → ∃ j : ℕ, T3^[j] n = 1 := by
      intro n hn1 hna
      by_contra hno
      push Not at hno
      exact @Nat.find_min (fun m : ℕ => 1 ≤ m ∧ ∀ t : ℕ, T3^[t] m ≠ 1) (Classical.decPred _)
        hex_exc n hna ⟨hn1, hno⟩
    have hshape := least_T3_exception_shape ha_spec.1 ha_min
    have ha_not1 : ¬ ∃ j : ℕ, T3^[j] a = 1 := fun ⟨j, hj⟩ => ha_spec.2 j hj
    obtain ⟨ha2, ha7, ha3ne2, h3b_eq, hT3_3b⟩ := hshape.resolve_left ha_not1
    let b : ℕ := 4 * a + 1
    have hb11 : 11 ≤ b := by dsimp only [b]; omega
    have hb2 : b % 2 = 1 := by dsimp only [b]; omega
    have hb3 : b % 3 ≠ 0 := by dsimp only [b]; omega
    have ha_orb_ge : ∀ j : ℕ, a ≤ T3^[j] a := by
      intro j
      by_contra hlt
      have hpos : 1 ≤ T3^[j] a := T3_iter_pos ha_spec.1 j
      obtain ⟨k, hk⟩ := ha_min (T3^[j] a) hpos (by omega)
      exact ha_spec.2 (k + j) (by rw [Function.iterate_add_apply, hk])
    have hb_orb_ge : ∀ j : ℕ, a ≤ T3^[j] b := by
      intro j
      match j with
      | 0 => simp only [Function.iterate_zero_apply]; dsimp only [b]; omega
      | 1 =>
        simp only [Function.iterate_one]
        unfold T3
        have : b % 2 ≠ 0 := by omega
        rw [ite_eq_right this]; dsimp only [b]; omega
      | 2 =>
        have hstep1 : T3 b = 6 * a + 2 := by
          unfold T3
          have : b % 2 ≠ 0 := by omega
          rw [ite_eq_right this]; dsimp only [b]; omega
        rw [show (2 : ℕ) = 1 + 1 by rfl, Function.iterate_succ_apply',
          Function.iterate_one, hstep1]
        unfold T3
        have : (6 * a + 2) % 2 = 0 := by omega
        rw [ite_eq_left this]; omega
      | j + 3 =>
        rw [show j + 3 = j + 3 by rfl, Function.iterate_add_apply, hT3_3b,
          ← Function.iterate_succ_apply]
        exact ha_orb_ge (j + 1)
    let eps : ℝ := m_star / (42 * S)
    have heps_pos : 0 < eps := by positivity
    let s' : ℝ := s + eps
    have hs'_pos : 0 < s' := by dsimp only [s']; linarith
    have hrow_bump := htree.2 hV hm_le
    have hrow_s' : ∀ (h : Fin 25) (x : ℕ), x % 2 = 1 → x % 3 ≠ 0 →
        W h ⟨x % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ + 0 ≤
          ∑ v ∈ Finset.Icc (cap24FirstV h) V,
            if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then
              ((2 : ℝ) ^ v / 3) ^ (-s') *
                W (cap24NextH h v)
                  ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩
            else 0 := by
      intro h x hx2 hx3
      simpa only [add_zero, s', eps] using hrow_bump h x hx2 hx3
    have htree_s' := (cap24_tree_count_from_row_inequalities hk hs'_pos W hw0 hS le_rfl
      hW_bounds hW_h0 hrow_s').1
    let c_tree : ℝ := ((1 - (2 : ℝ) ^ (-(6 * s'))) / (1 + (2 : ℝ) ^ (-(2 * s')))) * (w0 / S)
    have hc_tree_pos : 0 < c_tree := by
      dsimp only [c_tree]
      have hnum : 0 < 1 - (2 : ℝ) ^ (-(6 * s')) :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
      positivity
    let coeff : ℝ := c_tree * (((a - 1 : ℕ) : ℝ)) ^ s * (b : ℝ) ^ (-s')
    have ha1_pos : (0 : ℝ) < ((a - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 1)
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hcoeff_pos : 0 < coeff := by
      dsimp only [coeff]
      exact mul_pos (mul_pos hc_tree_pos (Real.rpow_pos_of_pos ha1_pos _))
        (Real.rpow_pos_of_pos hb_pos _)
    let target : ℝ := max (C + 1) 1 / coeff
    have htarget_pos : 0 < target := div_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _)) hcoeff_pos
    let X0 : ℕ := max b (⌈target ^ (eps⁻¹)⌉₊ + 1)
    obtain ⟨X, hX_ge, hX1, hX_le_C⟩ := hC X0
    have hXb : (b : ℝ) ≤ (X : ℝ) := by exact_mod_cast (le_trans (le_max_left _ _) hX_ge)
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
    obtain ⟨T, hT_mem, hT_card, _⟩ := htree_s' b (X : ℝ) hb11 hb2 hb3 hXb
    let lift : ℕ → ℕ := fun z => 2 ^ (Nat.log 2 (X / z)) * z
    have hlift_mem : ∀ z ∈ T, lift z ∈ Finset.Ioc (X / 2) X := by
      intro z hz
      obtain ⟨hz1, hzX_r, _, _, _⟩ := hT_mem z hz
      have hzX : z ≤ X := by exact_mod_cast hzX_r
      have hdiv_pos : 1 ≤ X / z := Nat.div_pos hzX (by omega)
      let e := Nat.log 2 (X / z)
      have hpow_le : 2 ^ e ≤ X / z := Nat.pow_log_le_self 2 (by omega)
      have hlt_pow : X / z < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide) (X / z)
      have hle_X : 2 ^ e * z ≤ X := le_trans (Nat.mul_le_mul_right z hpow_le) (Nat.div_mul_le_self X z)
      have hX_lt : X < 2 ^ (e + 1) * z := by
        have h1 : X < (X / z + 1) * z := by
          have hdm := Nat.div_add_mod X z
          have hml := Nat.mod_lt X (by omega : 0 < z)
          nlinarith
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right z (by omega))
      rw [pow_succ', mul_assoc] at hX_lt
      exact Finset.mem_Ioc.mpr ⟨by dsimp only [lift, e] at hX_lt ⊢; omega, hle_X⟩
    have hlift_inj : Set.InjOn lift (T : Set ℕ) := by
      intro z1 hz1 z2 hz2 heq
      have h1 := (hT_mem z1 hz1).2.2.1
      have h2 := (hT_mem z2 hz2).2.2.1
      have := congrArg oddPart heq
      dsimp only [lift] at this
      rwa [oddPart_eq_of_two_pow_mul h1, oddPart_eq_of_two_pow_mul h2] at this
    have hlift_min : ∀ z ∈ T, a ≤ orbitMin T3 (lift z) := by
      intro z hz
      obtain ⟨_, _, hz2, _, d, hd_eq, hd_gt⟩ := hT_mem z hz
      obtain ⟨tz, htz_eq, htz_ge⟩ := T3_reaches_of_collatzOddAccel_iter hz2 hd_eq hd_gt
      have hz_orb : ∀ j : ℕ, a ≤ T3^[j] z := by
        intro j
        by_cases hjt : j ≤ tz
        · exact le_trans (by dsimp only [b]; omega) (htz_ge j hjt)
        · have hsub : j = (j - tz) + tz := by omega
          rw [hsub, Function.iterate_add_apply, htz_eq]
          exact hb_orb_ge (j - tz)
      let e := Nat.log 2 (X / z)
      obtain ⟨k, hk_eq⟩ := orbitMin_mem T3 (lift z)
      rw [← hk_eq]
      by_cases hke : k ≤ e
      · dsimp only [lift]
        rw [T3_iter_two_pow_mul e z k hke]
        have h1 : a ≤ z := by simpa using hz_orb 0
        exact le_trans h1 (Nat.le_mul_of_pos_left z (Nat.one_le_pow _ _ (by decide)))
      · have hsub : k = (k - e) + e := by omega
        dsimp only [lift]
        rw [hsub, Function.iterate_add_apply, T3_iter_two_pow_mul e z e le_rfl,
          Nat.sub_self, pow_zero, one_mul]
        exact hz_orb (k - e)
    have hsum_lb : (T.card : ℝ) * (((a - 1 : ℕ) : ℝ)) ^ s ≤
        ∑ n ∈ Finset.Ioc (X / 2) X, (((orbitMin T3 n - 1 : ℕ) : ℝ)) ^ s := by
      have hsub : T.image lift ⊆ Finset.Ioc (X / 2) X := by
        intro n hn
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
        exact hlift_mem z hz
      have h1 : ∑ n ∈ T.image lift, (((orbitMin T3 n - 1 : ℕ) : ℝ)) ^ s ≤
          ∑ n ∈ Finset.Ioc (X / 2) X, (((orbitMin T3 n - 1 : ℕ) : ℝ)) ^ s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          Real.rpow_nonneg (Nat.cast_nonneg _) _
      have h2 : ((T.image lift).card : ℝ) * (((a - 1 : ℕ) : ℝ)) ^ s ≤
          ∑ n ∈ T.image lift, (((orbitMin T3 n - 1 : ℕ) : ℝ)) ^ s := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun n hn => ?_
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hn
        have hle : a - 1 ≤ orbitMin T3 (lift z) - 1 := Nat.sub_le_sub_right (hlift_min z hz) 1
        exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hle) hs.le
      rw [Finset.card_image_of_injOn hlift_inj] at h2
      exact h2.trans h1
    have hXeps_gt : target ≤ (X : ℝ) ^ eps := by
      have h1 : target ^ (eps⁻¹) ≤ (X : ℝ) := by
        have hceil : target ^ (eps⁻¹) ≤ (⌈target ^ (eps⁻¹)⌉₊ : ℝ) := Nat.le_ceil _
        have hXge2 : (⌈target ^ (eps⁻¹)⌉₊ : ℝ) ≤ (X : ℝ) := by
          exact_mod_cast le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) hX_ge)
        exact hceil.trans hXge2
      have h2 := Real.rpow_le_rpow (Real.rpow_nonneg htarget_pos.le _) h1 heps_pos.le
      rwa [← Real.rpow_mul htarget_pos.le, inv_mul_cancel₀ heps_pos.ne', Real.rpow_one] at h2
    have hfinal : C + 1 ≤ (X : ℝ) ^ (-s) *
        ∑ n ∈ Finset.Ioc (X / 2) X, (((orbitMin T3 n - 1 : ℕ) : ℝ)) ^ s := by
      have hsplit : (X : ℝ) ^ (-s) * ((X : ℝ) / (b : ℝ)) ^ s' =
          (b : ℝ) ^ (-s') * (X : ℝ) ^ eps := by
        rw [Real.div_rpow hX_pos.le hb_pos.le, div_eq_mul_inv ((X : ℝ) ^ s'),
          ← Real.rpow_neg hb_pos.le]
        have hXcomb : (X : ℝ) ^ (-s) * (X : ℝ) ^ s' = (X : ℝ) ^ eps := by
          rw [← Real.rpow_add hX_pos]; dsimp only [s']; congr 1; ring
        calc (X : ℝ) ^ (-s) * ((X : ℝ) ^ s' * (b : ℝ) ^ (-s'))
            = ((X : ℝ) ^ (-s) * (X : ℝ) ^ s') * (b : ℝ) ^ (-s') := by ring
          _ = (X : ℝ) ^ eps * (b : ℝ) ^ (-s') := by rw [hXcomb]
          _ = (b : ℝ) ^ (-s') * (X : ℝ) ^ eps := by ring
      have h1 : coeff * (X : ℝ) ^ eps ≤ (X : ℝ) ^ (-s) *
          ((T.card : ℝ) * (((a - 1 : ℕ) : ℝ)) ^ s) := by
        have hmul := mul_le_mul_of_nonneg_right hT_card (Real.rpow_nonneg ha1_pos.le s)
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.rpow_pos_of_pos hX_pos (-s)).le
        have hlhs_eq : (X : ℝ) ^ (-s) *
            (c_tree * ((X : ℝ) / (b : ℝ)) ^ s' * (((a - 1 : ℕ) : ℝ)) ^ s) =
            coeff * (X : ℝ) ^ eps := by
          dsimp only [coeff]
          calc (X : ℝ) ^ (-s) *
                (c_tree * ((X : ℝ) / (b : ℝ)) ^ s' * (((a - 1 : ℕ) : ℝ)) ^ s)
              = c_tree * (((a - 1 : ℕ) : ℝ)) ^ s *
                  ((X : ℝ) ^ (-s) * ((X : ℝ) / (b : ℝ)) ^ s') := by ring
            _ = c_tree * (((a - 1 : ℕ) : ℝ)) ^ s *
                  ((b : ℝ) ^ (-s') * (X : ℝ) ^ eps) := by rw [hsplit]
            _ = c_tree * (((a - 1 : ℕ) : ℝ)) ^ s *
                  (b : ℝ) ^ (-s') * (X : ℝ) ^ eps := by ring
        change (X : ℝ) ^ (-s) * (c_tree * ((X : ℝ) / (b : ℝ)) ^ s' * (((a - 1 : ℕ) : ℝ)) ^ s) ≤ _ at hmul2
        rwa [hlhs_eq] at hmul2
      have h2 := mul_le_mul_of_nonneg_left hsum_lb (Real.rpow_pos_of_pos hX_pos (-s)).le
      have h3 : max (C + 1) 1 ≤ coeff * (X : ℝ) ^ eps := by
        have := mul_le_mul_of_nonneg_left hXeps_gt hcoeff_pos.le
        dsimp only [target] at this
        rwa [mul_div_cancel₀ _ hcoeff_pos.ne'] at this
      exact (le_max_left (C + 1) 1).trans (h3.trans (h1.trans h2))
    linarith

/-! ## 6. Theorem 11(iii): Decimal `s = 1247/2500` Disjoint Bands, Many-Cycle Case, and `liminf` Equivalence -/

private theorem T10_next_odd_non5 {v : ℕ} (hv1 : 1 ≤ v) (hv_odd : v % 2 = 1) :
    ∃ (e a : ℕ), T10^[e] v = a ∧ a % 2 = 1 ∧ a % 5 ≠ 0 ∧ a ≤ (5 * v + 1) / 2 := by
  by_cases h5 : v % 5 ≠ 0
  · exact ⟨0, v, rfl, hv_odd, h5, by omega⟩
  · push Not at h5
    have hv10 : v % 10 = 5 := by omega
    have hTv : T10 v = (5 * v + 1) / 2 := by
      rw [T10_of_odd hv_odd, hv10]
    have hTv_pos : 1 ≤ T10 v := T10_pos hv1
    obtain ⟨w, hw, ha_odd⟩ := oddPart_spec hTv_pos
    let a := oddPart (T10 v)
    have ha5 : a % 5 ≠ 0 := by
      intro ha0
      have hdiv5 : 5 ∣ T10 v := by
        rw [← hw]
        exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero ha0) _
      omega
    have ha_le : a ≤ (5 * v + 1) / 2 := by
      have : a ≤ 2 ^ w * a := Nat.le_mul_of_pos_left a (Nat.one_le_pow _ _ (by decide))
      rw [hw, hTv] at this
      exact this
    have hreach : T10^[w + 1] v = a := by
      rw [Function.iterate_succ_apply, ← hw]
      exact (T10_iter_two_pow_mul w a).1
    exact ⟨w + 1, a, hreach, ha_odd, ha5, ha_le⟩

private theorem orbitMin_eq_of_first_entry_T10 {n a t : ℕ}
    (hreach : T10^[t] n = a) (hpre : ∀ i < t, a ≤ T10^[i] n) :
    orbitMin T10 n = orbitMin T10 a := by
  apply le_antisymm
  · obtain ⟨k, hk⟩ := orbitMin_mem T10 a
    rw [← hk, ← hreach, ← Function.iterate_add_apply]
    exact orbitMin_le T10 n (k + t)
  · obtain ⟨j, hj⟩ := orbitMin_mem T10 n
    rw [← hj]
    by_cases hjt : j < t
    · exact le_trans (orbitMin_le T10 a 0) (hpre j hjt)
    · have hsub : j = (j - t) + t := by omega
      rw [hsub, Function.iterate_add_apply, hreach]
      exact orbitMin_le T10 a (j - t)

private theorem T10_cycle_of_bounded_subseq {n : ℕ} (hn : 1 ≤ n)
    (hbdd : ∃ M : ℕ, ∀ K : ℕ, ∃ k ≥ K, T10^[k] n ≤ M) :
    ∃ (c p : ℕ), orbitMin T10 n ≤ c ∧ orbitMin T10 c = c ∧ 1 ≤ p ∧ T10^[p] c = c := by
  obtain ⟨M, hM⟩ := hbdd
  let visit : ℕ → ℕ := fun r =>
    Nat.rec (Classical.choose (hM 0))
      (fun _ prev => Classical.choose (hM (prev + 1))) r
  have hvisit_lt : ∀ r : ℕ, visit r < visit (r + 1) := fun r =>
    Nat.lt_of_succ_le (Classical.choose_spec (hM (visit r + 1))).1
  have hvisit_strict : StrictMono visit := strictMono_nat_of_lt_succ hvisit_lt
  have hvisit_le : ∀ r : ℕ, T10^[visit r] n ≤ M := by
    intro r
    cases r with
    | zero => exact (Classical.choose_spec (hM 0)).2
    | succ r => exact (Classical.choose_spec (hM (visit r + 1))).2
  have hmaps : ∀ r ∈ Finset.range (M + 1), T10^[visit r] n ∈ Finset.Icc 1 M := fun r _ =>
    Finset.mem_Icc.mpr ⟨T10_iter_pos hn (visit r), hvisit_le r⟩
  have hcard_lt : (Finset.Icc 1 M).card < (Finset.range (M + 1)).card := by
    rw [Nat.card_Icc, Finset.card_range]; omega
  obtain ⟨r1, _, r2, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  obtain ⟨i1, i2, hi_lt, hval⟩ : ∃ i1 i2, i1 < i2 ∧ T10^[i1] n = T10^[i2] n := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨visit r1, visit r2, hvisit_strict h, heq⟩
    · exact ⟨visit r2, visit r1, hvisit_strict h, heq.symm⟩
  let x0 := T10^[i1] n
  let p := i2 - i1
  have hp1 : 1 ≤ p := by omega
  have hper_x0 : T10^[p] x0 = x0 := by
    dsimp only [x0, p]
    rw [← Function.iterate_add_apply, show i2 - i1 + i1 = i2 by omega, hval]
  let c := orbitMin T10 x0
  obtain ⟨kc, hkc⟩ := orbitMin_mem T10 x0
  have hper_c : T10^[p] c = c := by
    dsimp only [c]
    rw [← hkc, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hper_x0]
  have hc_min : orbitMin T10 c = c := by
    apply le_antisymm
    · exact orbitMin_le T10 c 0
    · obtain ⟨j, hj⟩ := orbitMin_mem T10 c
      rw [← hj]
      conv_rhs => dsimp only [c]; rw [← hkc]
      rw [← Function.iterate_add_apply]
      exact orbitMin_le T10 x0 (j + kc)
  have hc_ge : orbitMin T10 n ≤ c := by
    dsimp only [c]
    rw [← hkc]
    dsimp only [x0]
    rw [← Function.iterate_add_apply]
    exact orbitMin_le T10 n (kc + i1)
  exact ⟨c, p, hc_ge, hc_min, hp1, hper_c⟩

/-- **Theorem 11(iii): Decimal Escaping-Orbit Divergence, Many-Cycle Divergence,
and Globally Bounded Orbit-Minima `liminf` Equivalence (Paper 4, Theorem 11(iii) / U4):**
For any `s > 0` and `c0 > 0`, given the atomic decimal first-odd-entry certificate hypothesis
(specializing to `s = 1247 / 2500`, `c0 = 1 / 80000` from the external 771,750-state table):
1. *Escaping-orbit moment divergence:* Any escaping `T_10`-orbit forces
   `X^{-s} ∑_{1 ≤ n ≤ X} (orbitMin T_10 n - B)_+^s → ∞` for every fixed `B : ℕ` (established in
   the proof via pairwise disjoint last-exit bands `(16^j, 12 · 16^j]`).
2. *Many-cycle divergence:* Unboundedly many distinct periodic cycle minima force
   `X^{-s} ∑_{1 ≤ n ≤ X} (orbitMin T_10 n - B)_+^s → ∞` for every fixed `B : ℕ`.
3. *Exact finite-attractor equivalence:* Globally bounded orbit minima
   (`∃ B : ℕ, ∀ n ≥ 1, orbitMin T_10 n ≤ B` — equivalently, every positive `T_10`-orbit
   eventually enters one of finitely many periodic cycles, ruling out both escaping trajectories
   and unbounded cycle minima) hold if and only if
   `liminf_{X → ∞} X^{-s} ∑_{1 ≤ n ≤ X} (orbitMin T_10 n - B)_+^s < ∞` for some `B : ℕ`. -/
theorem decimal_reserve_finite_attractor_iff
    {s c0 : ℝ} (hs : 0 < s) (hc0 : 0 < c0)
    (hDecTree : ∀ (M a : ℕ) (X : ℝ), 8 ≤ M → 1 ≤ a → a ≤ M → a % 2 = 1 → a % 5 ≠ 0 →
      (288 * (M : ℝ)) ≤ X →
      ∃ T : Finset ℕ,
        (∀ n ∈ T, 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧
          ∃ t : ℕ, T10^[t] n = a ∧ ∀ i < t, a ≤ T10^[i] n) ∧
        c0 * (X / (M : ℝ)) ^ s ≤ (T.card : ℝ)) :
    (∀ (n0 : ℕ), 1 ≤ n0 → (∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M < T10^[k] n0) →
      ∀ (B : ℕ) (C : ℝ), ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
        C < (X : ℝ) ^ (-s) * ∑ n ∈ Finset.Icc 1 X, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s) ∧
    ((∀ M : ℕ, ∃ (c p : ℕ), M < c ∧ orbitMin T10 c = c ∧ 1 ≤ p ∧ T10^[p] c = c) →
      ∀ (B : ℕ) (C : ℝ), ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
        C < (X : ℝ) ^ (-s) * ∑ n ∈ Finset.Icc 1 X, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s) ∧
    ((∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → orbitMin T10 n ≤ B) ↔
      ∃ (B : ℕ) (C : ℝ), ∀ X0 : ℕ, ∃ X : ℕ, X0 ≤ X ∧ 1 ≤ X ∧
        (X : ℝ) ^ (-s) * ∑ n ∈ Finset.Icc 1 X, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s ≤ C) := by
  have hs_pos : 0 < s := hs
  have hpart1 : ∀ (n0 : ℕ), 1 ≤ n0 → (∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M < T10^[k] n0) →
      ∀ (B : ℕ) (C : ℝ), ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
        C < (X : ℝ) ^ (-s) * ∑ n ∈ Finset.Icc 1 X, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s := by
    intro n0 hn0 hesc B C
    have hband : ∀ j : ℕ, max (max 8 (2 * B)) n0 ≤ 16 ^ j →
        ∃ a : ℕ, 16 ^ j < a ∧ a ≤ 12 * 16 ^ j ∧ a % 2 = 1 ∧ a % 5 ≠ 0 ∧
          16 ^ j < orbitMin T10 a ∧ orbitMin T10 a ≤ 12 * 16 ^ j := by
      intro j hj
      let Y : ℕ := 16 ^ j
      have hY8 : 8 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hj
      have hYn0 : n0 ≤ Y := le_trans (le_max_right _ _) hj
      obtain ⟨K, hK⟩ := hesc Y
      let S := (Finset.range (K + 1)).filter (fun k => T10^[k] n0 ≤ Y)
      have h0S : 0 ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_range, Function.iterate_zero_apply]
        exact ⟨Nat.zero_lt_succ K, hYn0⟩
      let klast := S.max' ⟨0, h0S⟩
      have hklast_mem : klast ∈ S := Finset.max'_mem S ⟨0, h0S⟩
      have hklast_leY : T10^[klast] n0 ≤ Y := (Finset.mem_filter.mp hklast_mem).2
      have hgt_after : ∀ k : ℕ, klast < k → Y < T10^[k] n0 := by
        intro k hk
        by_cases hkK : k < K + 1
        · by_contra hle
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hkK, by omega⟩
          exact absurd (Finset.le_max' S k hkS) (by omega)
        · exact hK k (by omega)
      have hklast_odd : T10^[klast] n0 % 2 = 1 := by
        by_contra hne
        have hev : T10^[klast] n0 % 2 = 0 := by omega
        have hstep : T10^[klast + 1] n0 = T10^[klast] n0 / 2 := by
          rw [Function.iterate_succ_apply', T10_of_even hev]
        have := hgt_after (klast + 1) (Nat.lt_succ_self klast)
        omega
      have hnext_le : T10^[klast + 1] n0 ≤ (9 * Y + 1) / 2 := by
        rw [Function.iterate_succ_apply', T10_of_odd hklast_odd]
        have hd9 : T10^[klast] n0 % 10 ≤ 9 := by omega
        have hmul : (T10^[klast] n0 % 10) * T10^[klast] n0 ≤ 9 * Y :=
          Nat.mul_le_mul hd9 hklast_leY
        omega
      obtain ⟨w, hw, hv_odd⟩ := oddPart_spec (T10_iter_pos hn0 (klast + 1))
      let v := oddPart (T10^[klast + 1] n0)
      have hv_reach : T10^[w + (klast + 1)] n0 = v := by
        rw [Function.iterate_add_apply, ← hw]
        exact (T10_iter_two_pow_mul w v).1
      have hv_gtY : Y < v := hv_reach ▸ hgt_after (w + (klast + 1)) (by omega)
      have hv_le : v ≤ (9 * Y + 1) / 2 := by
        have : v ≤ 2 ^ w * v := Nat.le_mul_of_pos_left v (Nat.one_le_pow _ _ (by decide))
        rw [hw] at this
        exact le_trans this hnext_le
      obtain ⟨e, a, ha_eq, ha2, ha5, ha_le_v⟩ := T10_next_odd_non5 (by omega : 1 ≤ v) hv_odd
      have ha_reach : T10^[e + (w + (klast + 1))] n0 = a := by
        rw [Function.iterate_add_apply, hv_reach, ha_eq]
      have ha_gtY : Y < a := ha_reach ▸ hgt_after (e + (w + (klast + 1))) (by omega)
      have ha_le12 : a ≤ 12 * Y := by omega
      have ha_orb_gtY : Y < orbitMin T10 a := by
        obtain ⟨m, hm⟩ := orbitMin_mem T10 a
        rw [← hm, ← ha_reach, ← Function.iterate_add_apply]
        exact hgt_after (m + (e + (w + (klast + 1)))) (by omega)
      have ha_orb_le : orbitMin T10 a ≤ 12 * Y := le_trans (orbitMin_le T10 a 0) ha_le12
      exact ⟨a, ha_gtY, ha_le12, ha2, ha5, ha_orb_gtY, ha_orb_le⟩
    let j0 : ℕ := max (max 8 (2 * B)) n0
    have hj0_pow : ∀ j : ℕ, j0 ≤ j → max (max 8 (2 * B)) n0 ≤ 16 ^ j := by
      intro j hj
      have h1 : j ≤ 16 ^ j := le_trans (Nat.lt_two_pow_self (n := j)).le
        (Nat.pow_le_pow_left (by decide : 2 ≤ 16) j)
      exact le_trans hj h1
    let cBand : ℝ := c0 / (24 : ℝ) ^ s
    have hcBand_pos : 0 < cBand := by positivity
    let N : ℕ := ⌈max (C + 1) 1 / cBand⌉₊ + 1
    let X0 : ℕ := 3456 * 16 ^ (j0 + N) + 1
    refine ⟨X0, fun X hX => ?_⟩
    have hX_pos : (0 : ℝ) < (X : ℝ) := by
      have : 1 ≤ X := le_trans (by dsimp only [X0]; omega) hX
      exact_mod_cast this
    have hex_T : ∀ j ∈ Finset.Ico j0 (j0 + N),
        ∃ T : Finset ℕ,
          T ⊆ Finset.Icc 1 X ∧
          (∀ n ∈ T, 16 ^ j < orbitMin T10 n ∧ orbitMin T10 n ≤ 12 * 16 ^ j) ∧
          (X : ℝ) ^ s * cBand ≤
            ∑ n ∈ T, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s := by
      intro j hj
      obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Ico.mp hj
      obtain ⟨a, ha_gt, ha_le12, ha2, ha5, horb_gt, horb_le⟩ :=
        hband j (hj0_pow j hj_lo)
      have hY_ge8 : 8 ≤ 16 ^ j :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (hj0_pow j hj_lo)
      have hY_ge2B : 2 * B ≤ 16 ^ j :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (hj0_pow j hj_lo)
      have ha8 : 8 ≤ a := by omega
      have h288a : 288 * (a : ℝ) ≤ (X : ℝ) := by
        have h1 : 288 * a ≤ 3456 * 16 ^ (j0 + N) := by
          have hp : 16 ^ j ≤ 16 ^ (j0 + N) := Nat.pow_le_pow_right (by decide) (by omega)
          calc 288 * a ≤ 288 * (12 * 16 ^ j) := Nat.mul_le_mul_left 288 ha_le12
            _ = 3456 * 16 ^ j := by ring
            _ ≤ 3456 * 16 ^ (j0 + N) := Nat.mul_le_mul_left 3456 hp
        exact_mod_cast le_trans h1 (le_trans (by dsimp only [X0]; omega) hX)
      obtain ⟨T, hT_mem, hT_card⟩ := hDecTree a a (X : ℝ) ha8 (by omega) le_rfl ha2 ha5 h288a
      refine ⟨T, ?_, ?_, ?_⟩
      · intro n hn
        obtain ⟨hn1, hnX, _, _⟩ := hT_mem n hn
        exact Finset.mem_Icc.mpr ⟨hn1, by exact_mod_cast hnX⟩
      · intro n hn
        obtain ⟨_, _, _, t, ht_eq, ht_pre⟩ := hT_mem n hn
        rw [orbitMin_eq_of_first_entry_T10 ht_eq ht_pre]
        exact ⟨horb_gt, horb_le⟩
      · have hY_pos : (0 : ℝ) < (16 ^ j : ℕ) := by exact_mod_cast (by omega : 0 < 16 ^ j)
        have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
        have hterm : ∀ n ∈ T,
            (((16 ^ j : ℕ) : ℝ) / 2) ^ s ≤ (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s := by
          intro n hn
          obtain ⟨_, _, _, t, ht_eq, ht_pre⟩ := hT_mem n hn
          rw [orbitMin_eq_of_first_entry_T10 ht_eq ht_pre]
          have hsub : ((16 ^ j : ℕ) : ℝ) / 2 ≤ ((orbitMin T10 a - B : ℕ) : ℝ) := by
            have hnat : 16 ^ j ≤ 2 * (orbitMin T10 a - B) := by omega
            have hr : ((16 ^ j : ℕ) : ℝ) ≤ 2 * ((orbitMin T10 a - B : ℕ) : ℝ) := by exact_mod_cast hnat
            linarith
          exact Real.rpow_le_rpow (by positivity) hsub hs_pos.le
        have hsum1 : (T.card : ℝ) * (((16 ^ j : ℕ) : ℝ) / 2) ^ s ≤
            ∑ n ∈ T, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum hterm
        have hcard_ge : c0 * ((X : ℝ) / (12 * ((16 ^ j : ℕ) : ℝ))) ^ s ≤ (T.card : ℝ) := by
          have ha_le_r : (a : ℝ) ≤ 12 * ((16 ^ j : ℕ) : ℝ) := by exact_mod_cast ha_le12
          have hdiv : (X : ℝ) / (12 * ((16 ^ j : ℕ) : ℝ)) ≤ (X : ℝ) / (a : ℝ) :=
            div_le_div_of_nonneg_left hX_pos.le ha_pos ha_le_r
          have hpow := Real.rpow_le_rpow (by positivity) hdiv hs_pos.le
          exact (mul_le_mul_of_nonneg_left hpow hc0.le).trans hT_card
        have halg : c0 * ((X : ℝ) / (12 * ((16 ^ j : ℕ) : ℝ))) ^ s *
              (((16 ^ j : ℕ) : ℝ) / 2) ^ s = (X : ℝ) ^ s * cBand := by
          rw [Real.div_rpow hX_pos.le (by positivity), Real.div_rpow hY_pos.le (by norm_num),
            Real.mul_rpow (by norm_num) hY_pos.le]
          have h24 : (12 : ℝ) ^ s * (2 : ℝ) ^ s = (24 : ℝ) ^ s := by
            rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
          have hYs_ne : ((16 ^ j : ℕ) : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hY_pos s).ne'
          dsimp only [cBand]
          rw [← h24]; field_simp [hYs_ne]
        have hmul := mul_le_mul_of_nonneg_right hcard_ge
          (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ ((16 ^ j : ℕ) : ℝ) / 2) s)
        rw [halg] at hmul
        exact hmul.trans hsum1
    let Tfam : ℕ → Finset ℕ := fun j =>
      if h : j ∈ Finset.Ico j0 (j0 + N) then Classical.choose (hex_T j h) else ∅
    have hdisj : Set.PairwiseDisjoint (Finset.Ico j0 (j0 + N) : Set ℕ) Tfam := by
      intro j1 hj1 j2 hj2 hne
      have hj1' : j1 ∈ Finset.Ico j0 (j0 + N) := Finset.mem_coe.mp hj1
      have hj2' : j2 ∈ Finset.Ico j0 (j0 + N) := Finset.mem_coe.mp hj2
      show Disjoint (Tfam j1) (Tfam j2)
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      dsimp only [Tfam] at hn1 hn2
      rw [dite_eq_left hj1'] at hn1
      rw [dite_eq_left hj2'] at hn2
      have hb1 := (Classical.choose_spec (hex_T j1 hj1')).2.1 n hn1
      have hb2 := (Classical.choose_spec (hex_T j2 hj2')).2.1 n hn2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hp : 16 ^ (j1 + 1) ≤ 16 ^ j2 := Nat.pow_le_pow_right (by decide) hlt
        rw [pow_succ'] at hp; omega
      · have hp : 16 ^ (j2 + 1) ≤ 16 ^ j1 := Nat.pow_le_pow_right (by decide) hgt
        rw [pow_succ'] at hp; omega
    have hsub_u : (Finset.Ico j0 (j0 + N)).biUnion Tfam ⊆ Finset.Icc 1 X := by
      intro n hn
      obtain ⟨j, hj, hnj⟩ := Finset.mem_biUnion.mp hn
      dsimp only [Tfam] at hnj
      rw [dite_eq_left hj] at hnj
      exact (Classical.choose_spec (hex_T j hj)).1 hnj
    have hsum_all : (N : ℝ) * ((X : ℝ) ^ s * cBand) ≤
        ∑ n ∈ Finset.Icc 1 X, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s := by
      have h1 : ∑ n ∈ (Finset.Ico j0 (j0 + N)).biUnion Tfam,
            (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s ≤
          ∑ n ∈ Finset.Icc 1 X, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ =>
          Real.rpow_nonneg (Nat.cast_nonneg _) _
      rw [Finset.sum_biUnion hdisj] at h1
      have h2 : (N : ℝ) * ((X : ℝ) ^ s * cBand) ≤
          ∑ j ∈ Finset.Ico j0 (j0 + N),
            ∑ n ∈ Tfam j, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s := by
        have hcard : (Finset.Ico j0 (j0 + N)).card = N := by rw [Nat.card_Ico]; omega
        conv_lhs => rw [← hcard]
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun j hj => ?_
        dsimp only [Tfam]
        rw [dite_eq_left hj]
        exact (Classical.choose_spec (hex_T j hj)).2.2
      exact h2.trans h1
    have hmul_s := mul_le_mul_of_nonneg_left hsum_all (Real.rpow_pos_of_pos hX_pos (-s)).le
    have hcancel : (X : ℝ) ^ (-s) * ((N : ℝ) * ((X : ℝ) ^ s * cBand)) = (N : ℝ) * cBand := by
      have hXs : (X : ℝ) ^ (-s) * (X : ℝ) ^ s = 1 := by
        rw [← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero]
      calc (X : ℝ) ^ (-s) * ((N : ℝ) * ((X : ℝ) ^ s * cBand))
          = ((X : ℝ) ^ (-s) * (X : ℝ) ^ s) * ((N : ℝ) * cBand) := by ring
        _ = (N : ℝ) * cBand := by rw [hXs, one_mul]
    rw [hcancel] at hmul_s
    have hN_gt : C < (N : ℝ) * cBand := by
      have h1 : max (C + 1) 1 / cBand < (N : ℝ) := by
        dsimp only [N]; push_cast
        linarith [Nat.le_ceil (max (C + 1) 1 / cBand)]
      have h2 := mul_lt_mul_of_pos_right h1 hcBand_pos
      rw [div_mul_cancel₀ _ hcBand_pos.ne'] at h2
      linarith [le_max_left (C + 1) 1]
    exact lt_of_lt_of_le hN_gt hmul_s
  have hpart2 : (∀ M : ℕ, ∃ (c p : ℕ), M < c ∧ orbitMin T10 c = c ∧ 1 ≤ p ∧ T10^[p] c = c) →
      ∀ (B : ℕ) (C : ℝ), ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X →
        C < (X : ℝ) ^ (-s) * ∑ n ∈ Finset.Icc 1 X, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s := by
    intro hmany B C
    let cCyc : ℝ := c0 / (6 : ℝ) ^ s
    have hcCyc_pos : 0 < cCyc := by positivity
    let K : ℕ := ⌈max (C + 1) 1 / cCyc⌉₊ + 1
    let cyc : ℕ → ℕ := fun m =>
      Nat.rec (Classical.choose (hmany (max 8 (2 * B))))
        (fun _ prev => Classical.choose (hmany prev)) m
    have hcyc_spec : ∀ m : ℕ,
        max 8 (2 * B) < cyc m ∧ orbitMin T10 (cyc m) = cyc m ∧
        ∃ p : ℕ, 1 ≤ p ∧ T10^[p] (cyc m) = cyc m := by
      intro m
      induction m with
      | zero =>
        obtain ⟨p, hlt, hmin, hp1, hper⟩ := Classical.choose_spec (hmany (max 8 (2 * B)))
        exact ⟨hlt, hmin, p, hp1, hper⟩
      | succ m ih =>
        obtain ⟨p, hlt, hmin, hp1, hper⟩ := Classical.choose_spec (hmany (cyc m))
        exact ⟨lt_trans ih.1 hlt, hmin, p, hp1, hper⟩
    have hcyc_lt : ∀ m : ℕ, cyc m < cyc (m + 1) := fun m =>
      (Classical.choose_spec (hmany (cyc m))).choose_spec.1
    have hcyc_strict : StrictMono cyc := strictMono_nat_of_lt_succ hcyc_lt
    let X0 : ℕ := 864 * cyc K + 1
    refine ⟨X0, fun X hX => ?_⟩
    have hX_pos : (0 : ℝ) < (X : ℝ) := by
      have : 1 ≤ X := le_trans (by dsimp only [X0]; omega) hX
      exact_mod_cast this
    have hex_T : ∀ m ∈ Finset.range K,
        ∃ T : Finset ℕ,
          T ⊆ Finset.Icc 1 X ∧
          (∀ n ∈ T, orbitMin T10 n = cyc m) ∧
          (X : ℝ) ^ s * cCyc ≤ ∑ n ∈ T, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s := by
      intro m hm
      have hmK : m < K := Finset.mem_range.mp hm
      obtain ⟨hgt, hmin, p, hp1, hper⟩ := hcyc_spec m
      have ha_odd : cyc m % 2 = 1 := by
        by_contra hne
        have hev : cyc m % 2 = 0 := by omega
        have hstep : T10^[1] (cyc m) = cyc m / 2 := by rw [Function.iterate_one, T10_of_even hev]
        have hle := orbitMin_le T10 (cyc m) 1
        rw [hmin, hstep] at hle
        have : 8 < cyc m := lt_of_le_of_lt (le_max_left _ _) hgt
        omega
      obtain ⟨e, r, hr_eq, hr2, hr5, hr_le⟩ := T10_next_odd_non5 (by omega : 1 ≤ cyc m) ha_odd
      have hr_min : orbitMin T10 r = cyc m := by
        apply le_antisymm
        · have hmod : ∃ q : ℕ, T10^[q] r = cyc m := by
            let q := p - (e % p)
            refine ⟨q, ?_⟩
            have hdiv : e + q = p * (e / p + 1) := by
              have h1 := Nat.div_add_mod e p
              have h2 : e % p < p := Nat.mod_lt e (by omega)
              rw [Nat.mul_succ]; dsimp only [q]; omega
            have hper_mul : ∀ k : ℕ, T10^[p * k] (cyc m) = cyc m := by
              intro k
              induction k with
              | zero => simp
              | succ k ihk =>
                rw [Nat.mul_succ, Function.iterate_add_apply, hper, ihk]
            rw [← hr_eq, ← Function.iterate_add_apply, add_comm, hdiv]
            exact hper_mul (e / p + 1)
          obtain ⟨q, hq⟩ := hmod
          rw [← hq]; exact orbitMin_le T10 r q
        · obtain ⟨j, hj⟩ := orbitMin_mem T10 r
          rw [← hj, ← hr_eq, ← Function.iterate_add_apply]
          conv_lhs => rw [← hmin]
          exact orbitMin_le T10 (cyc m) (j + e)
      have hr_ge : cyc m ≤ r := by
        have := orbitMin_le T10 r 0
        simpa [hr_min] using this
      have hr8 : 8 ≤ r := by
        have : 8 < cyc m := lt_of_le_of_lt (le_max_left _ _) hgt
        omega
      have hr_le3 : r ≤ 3 * cyc m := by omega
      have h288r : 288 * (r : ℝ) ≤ (X : ℝ) := by
        have h1 : 288 * r ≤ 864 * cyc K := by
          have hcm : cyc m ≤ cyc K := (hcyc_strict hmK).le
          calc 288 * r ≤ 288 * (3 * cyc m) := Nat.mul_le_mul_left 288 hr_le3
            _ = 864 * cyc m := by ring
            _ ≤ 864 * cyc K := Nat.mul_le_mul_left 864 hcm
        exact_mod_cast le_trans h1 (le_trans (by dsimp only [X0]; omega) hX)
      obtain ⟨T, hT_mem, hT_card⟩ := hDecTree r r (X : ℝ) hr8 (by omega) le_rfl hr2 hr5 h288r
      refine ⟨T, ?_, ?_, ?_⟩
      · intro n hn
        obtain ⟨hn1, hnX, _, _⟩ := hT_mem n hn
        exact Finset.mem_Icc.mpr ⟨hn1, by exact_mod_cast hnX⟩
      · intro n hn
        obtain ⟨_, _, _, t, ht_eq, ht_pre⟩ := hT_mem n hn
        rw [orbitMin_eq_of_first_entry_T10 ht_eq ht_pre, hr_min]
      · obtain ⟨cm, hcm_eq⟩ : ∃ cm : ℕ, cm = cyc m := ⟨cyc m, rfl⟩
        have hgt_cm : max 8 (2 * B) < cm := hcm_eq.symm ▸ hgt
        have hr_le3_cm : r ≤ 3 * cm := hcm_eq.symm ▸ hr_le3
        have hr_min_cm : orbitMin T10 r = cm := hr_min.trans hcm_eq.symm
        have hcm_pos : (0 : ℝ) < (cm : ℝ) := by
          have : 8 < cm := lt_of_le_of_lt (le_max_left _ _) hgt_cm
          exact_mod_cast (by omega : 0 < cm)
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
        have hsub : (cm : ℝ) / 2 ≤ ((cm - B : ℕ) : ℝ) := by
          have h2B : 2 * B < cm := lt_of_le_of_lt (le_max_right _ _) hgt_cm
          have hnat : cm ≤ 2 * (cm - B) := by omega
          have hreal : (cm : ℝ) ≤ 2 * ((cm - B : ℕ) : ℝ) := by exact_mod_cast hnat
          linarith
        have hsum1 : (T.card : ℝ) * ((cm : ℝ) / 2) ^ s ≤
            ∑ n ∈ T, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨_, _, _, t, ht_eq, ht_pre⟩ := hT_mem n hn
          rw [orbitMin_eq_of_first_entry_T10 ht_eq ht_pre, hr_min_cm]
          exact Real.rpow_le_rpow (by positivity) hsub hs_pos.le
        have hcard_ge : c0 * ((X : ℝ) / (3 * (cm : ℝ))) ^ s ≤ (T.card : ℝ) := by
          have hr_le_r : (r : ℝ) ≤ 3 * (cm : ℝ) := by exact_mod_cast hr_le3_cm
          have hdiv := div_le_div_of_nonneg_left hX_pos.le hr_pos hr_le_r
          have hpow := Real.rpow_le_rpow (by positivity) hdiv hs_pos.le
          exact (mul_le_mul_of_nonneg_left hpow hc0.le).trans hT_card
        have halg : c0 * ((X : ℝ) / (3 * (cm : ℝ))) ^ s *
              ((cm : ℝ) / 2) ^ s = (X : ℝ) ^ s * cCyc := by
          rw [Real.div_rpow hX_pos.le (by positivity), Real.div_rpow hcm_pos.le (by norm_num),
            Real.mul_rpow (by norm_num) hcm_pos.le]
          have h6 : (3 : ℝ) ^ s * (2 : ℝ) ^ s = (6 : ℝ) ^ s := by
            rw [← Real.mul_rpow (by norm_num) (by norm_num)]; norm_num
          have hcms_ne : (cm : ℝ) ^ s ≠ 0 := (Real.rpow_pos_of_pos hcm_pos s).ne'
          dsimp only [cCyc]
          rw [← h6]; field_simp [hcms_ne]
        have hmul := mul_le_mul_of_nonneg_right hcard_ge
          (Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ (cm : ℝ) / 2) s)
        rw [halg] at hmul
        exact hmul.trans hsum1
    let Tfam : ℕ → Finset ℕ := fun m =>
      if h : m ∈ Finset.range K then Classical.choose (hex_T m h) else ∅
    have hdisj : Set.PairwiseDisjoint (Finset.range K : Set ℕ) Tfam := by
      intro m1 hm1 m2 hm2 hne
      have hm1' : m1 ∈ Finset.range K := Finset.mem_coe.mp hm1
      have hm2' : m2 ∈ Finset.range K := Finset.mem_coe.mp hm2
      show Disjoint (Tfam m1) (Tfam m2)
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      dsimp only [Tfam] at hn1 hn2
      rw [dite_eq_left hm1'] at hn1
      rw [dite_eq_left hm2'] at hn2
      have h1 := (Classical.choose_spec (hex_T m1 hm1')).2.1 n hn1
      have h2 := (Classical.choose_spec (hex_T m2 hm2')).2.1 n hn2
      exact hne (hcyc_strict.injective (h1.symm.trans h2))
    have hsub_u : (Finset.range K).biUnion Tfam ⊆ Finset.Icc 1 X := by
      intro n hn
      obtain ⟨m, hm, hnm⟩ := Finset.mem_biUnion.mp hn
      dsimp only [Tfam] at hnm
      rw [dite_eq_left hm] at hnm
      exact (Classical.choose_spec (hex_T m hm)).1 hnm
    have hsum_all : (K : ℝ) * ((X : ℝ) ^ s * cCyc) ≤
        ∑ n ∈ Finset.Icc 1 X, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s := by
      have h1 : ∑ n ∈ (Finset.range K).biUnion Tfam,
            (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s ≤
          ∑ n ∈ Finset.Icc 1 X, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_u fun _ _ _ =>
          Real.rpow_nonneg (Nat.cast_nonneg _) _
      rw [Finset.sum_biUnion hdisj] at h1
      have h2 : (K : ℝ) * ((X : ℝ) ^ s * cCyc) ≤
          ∑ m ∈ Finset.range K, ∑ n ∈ Tfam m, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s := by
        conv_lhs => rw [← Finset.card_range K]
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun m hm => ?_
        dsimp only [Tfam]
        rw [dite_eq_left hm]
        exact (Classical.choose_spec (hex_T m hm)).2.2
      exact h2.trans h1
    have hmul_s := mul_le_mul_of_nonneg_left hsum_all (Real.rpow_pos_of_pos hX_pos (-s)).le
    have hcancel : (X : ℝ) ^ (-s) * ((K : ℝ) * ((X : ℝ) ^ s * cCyc)) = (K : ℝ) * cCyc := by
      have hXs : (X : ℝ) ^ (-s) * (X : ℝ) ^ s = 1 := by
        rw [← Real.rpow_add hX_pos, neg_add_cancel, Real.rpow_zero]
      calc (X : ℝ) ^ (-s) * ((K : ℝ) * ((X : ℝ) ^ s * cCyc))
          = ((X : ℝ) ^ (-s) * (X : ℝ) ^ s) * ((K : ℝ) * cCyc) := by ring
        _ = (K : ℝ) * cCyc := by rw [hXs, one_mul]
    rw [hcancel] at hmul_s
    have hK_gt : C < (K : ℝ) * cCyc := by
      have h1 : max (C + 1) 1 / cCyc < (K : ℝ) := by
        dsimp only [K]; push_cast
        linarith [Nat.le_ceil (max (C + 1) 1 / cCyc)]
      have h2 := mul_lt_mul_of_pos_right h1 hcCyc_pos
      rw [div_mul_cancel₀ _ hcCyc_pos.ne'] at h2
      linarith [le_max_left (C + 1) 1]
    exact lt_of_lt_of_le hK_gt hmul_s
  refine ⟨hpart1, hpart2, ?_⟩
  constructor
  · intro ⟨B, hB⟩
    refine ⟨B, 0, fun X0 => ⟨max X0 1, le_max_left _ _, le_max_right _ _, ?_⟩⟩
    have hsum0 : ∑ n ∈ Finset.Icc 1 (max X0 1),
        (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hsub0 : orbitMin T10 n - B = 0 := by have := hB n hn1; omega
      rw [hsub0, Nat.cast_zero, Real.zero_rpow hs_pos.ne']
    rw [hsum0, mul_zero]
  · intro ⟨B, C, hC⟩
    by_contra hunb
    push Not at hunb
    by_cases hesc : ∃ n0 : ℕ, 1 ≤ n0 ∧ ∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M < T10^[k] n0
    · obtain ⟨n0, hn0, hesc_n0⟩ := hesc
      obtain ⟨X0, hX0⟩ := hpart1 n0 hn0 hesc_n0 B C
      obtain ⟨X, hX_ge, _, hX_le⟩ := hC X0
      linarith [hX0 X hX_ge]
    · push Not at hesc
      have hmany : ∀ M : ℕ, ∃ (c p : ℕ), M < c ∧ orbitMin T10 c = c ∧ 1 ≤ p ∧ T10^[p] c = c := by
        intro M
        obtain ⟨n, hn1, hn_gt⟩ := hunb M
        obtain ⟨c, p, hc_ge, hc_min, hp1, hper⟩ := T10_cycle_of_bounded_subseq hn1 (hesc n hn1)
        exact ⟨c, p, lt_of_lt_of_le hn_gt hc_ge, hc_min, hp1, hper⟩
      obtain ⟨X0, hX0⟩ := hpart2 hmany B C
      obtain ⟨X, hX_ge, _, hX_le⟩ := hC X0
      linarith [hX0 X hX_ge]

end CollatzBarriers

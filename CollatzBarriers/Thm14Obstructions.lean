/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers.Defs
public import CollatzBarriers.TailCutoff
import CollatzBarriers.Thm1Transport
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Group.Embedding
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Count
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Find
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify

/-!
# Theorem 14 Cores: Rotation Lemma, Conditioning Wall, Fejér Majorant, and Avoid-Five SRS

Pure-kernel Lean 4 formalization of the four structural obstruction cores of Paper 4,
Theorem 14 (*Four Structural Obstructions Beyond Two Windows*):

1. `cyclic_nonneg_prefix_rotation`: every nonempty finite real sequence with nonnegative total has a
   cyclic rotation with all prefix sums nonnegative (a basic finite-sequence rotation step
   related in spirit to the classical cycle lemmas of Spitzer 1956 and Raney 1960, without
   asserting their stronger uniqueness or power-series inversion statements).
2. `prob_dist_max_cell_ge_inv`: every probability law on `Fin (2^p)` has a cell of mass
   `≥ 2^{-p}` (hence effective dimension `d ≤ 1`).
3. `classical_entropy_conditioning_copy_constants`: tight 8-digit enclosure of `H_2(log_3 2)` and
   `H_2(log_3 2)/2`, impossible failed-stage dimension walls `d > 1.3293` and `d > 1.4027`,
   and all three copy-count ceilings for `q ∈ {4, 6, 8}`.
4. `dyadic_fejer_dirichlet_majorant`: exact pointwise dyadic Fejér majorant
   `‖D_N(z)‖ ≤ 10 ∑_{j ≤ ⌊log_2(N+1)⌋} F_{2^j}(z)` for all `N : ℕ` and `z : ℝ`.
5. `fejer_overlap_domination`: finite-group Parseval equivalence `S ≤ A ≤ C · S` on `Fin m`
   (`m > 0`) for nonnegative signals `f` and shift weights `W, W'` with real DFTs
   (`(finDFT m W ξ).im = 0`, `(finDFT m W' ξ).im = 0`), pointwise domination `W' ≤ C · W`, and
   Fourier majorization `‖finDFT m W ξ‖ ≤ (finDFT m W' ξ).re`.
6. `af_srs_faithful_and_s1_terminates`: universal mixed-radix faithfulness of all 12 rules of
   the avoid-five string rewriting system `AF` and strong normalization of side system `S1`.
7. `dyadic_fejer_coefficients`, `rational_shift_fejer_majorant`, `rational_shift_overlap_domination`:
   complete Theorem 14(c) rational-shift Fejér overlap domination `S ≤ A ≤ 100 J_T J_V S`.
8. `decimal_eulerian_walk_count_lower_bound`, `classical_symbolic_entropy_and_deadline_wall`,
   `decimal_tilted_flow_to_words_and_deadline_wall`: Theorem 14(a) classical unconditional and
   decimal tilted-flow word lower bounds, multi-block concatenation, and one-sided deadline-wall
   obstructions.
9. `failed_stage_division_budget`: Theorem 14(b) asymptotic affine division-budget obstruction.
10. `af_simulation_normalization_and_termination`: Theorem 14(d) complete `AF` rewriting semantics,
    uniqueness of the successor on canonical binary words, `S1` normalization, exact `T_10` avoid-five simulation, and equivalence
    between `AF` termination on well-formed words and every positive `T_10` orbit hitting `1` or
    an odd multiple of `5`.

Generated and checked by AI systems.
-/

@[expose] public section

open scoped ComplexConjugate

namespace CollatzBarriers

/-- **Elementary Cyclic Nonnegative Prefix Rotation Lemma (Paper 4, Theorem 14(a)):**
For any `n ≥ 1` and any finite sequence `u : Fin n → ℝ` with nonnegative total sum
`∑ i : Fin n, u i ≥ 0`, there exists a cyclic rotation `r : Fin n` whose every prefix sum
`∑ j ∈ Finset.range m, u ⟨(r + j) % n, _⟩` (`0 ≤ m ≤ n`) is nonnegative.
Note: this is the direct elementary rotation proved by choosing an argmin of the prefix sums;
it is distinct from the stronger uniqueness and power-series inversion theorems of
Spitzer (1956) and Raney (1960). -/
theorem cyclic_nonneg_prefix_rotation {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ)
    (hsum : 0 ≤ ∑ i : Fin n, u i) :
    ∃ r : Fin n, ∀ m : ℕ, m ≤ n →
      0 ≤ ∑ j ∈ Finset.range m, u ⟨(r.val + j) % n, Nat.mod_lt _ hn⟩ := by
  let P : ℕ → ℝ := fun k => ∑ i ∈ Finset.range k, u ⟨i % n, Nat.mod_lt _ hn⟩
  have hP_univ : P n = ∑ i : Fin n, u i := by
    dsimp [P]
    rw [← Fin.sum_univ_eq_sum_range (fun i => u ⟨i % n, Nat.mod_lt _ hn⟩) n]
    apply Finset.sum_congr rfl
    intro i _
    congr 1; ext; exact Nat.mod_eq_of_lt i.isLt
  have hP_split : ∀ a b : ℕ, P (a + b) = P a + ∑ j ∈ Finset.range b, u ⟨(a + j) % n, Nat.mod_lt _ hn⟩ := by
    intro a b
    dsimp [P]
    rw [Finset.sum_range_add]
  have hP_mod : ∀ a : ℕ, P (n + a) = P n + P a := by
    intro a
    rw [hP_split]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    congr 1; ext; exact Nat.add_mod_left n j
  have hnonempty : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨r, _, hr_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin n)) (fun i => P i.val) hnonempty
  refine ⟨r, fun m hm => ?_⟩
  have hrot : ∑ j ∈ Finset.range m, u ⟨(r.val + j) % n, Nat.mod_lt _ hn⟩ = P (r.val + m) - P r.val := by
    linarith [hP_split r.val m]
  rw [hrot, sub_nonneg]
  by_cases hlt : r.val + m < n
  · exact hr_min ⟨r.val + m, hlt⟩ (Finset.mem_univ _)
  · have hge : n ≤ r.val + m := Nat.le_of_not_lt hlt
    have hrem_lt : r.val + m - n < n := by omega
    have hdecomp : r.val + m = n + (r.val + m - n) := by omega
    rw [hdecomp, hP_mod, hP_univ]
    have hmin_rem := hr_min ⟨r.val + m - n, hrem_lt⟩ (Finset.mem_univ _)
    linarith

/-- **Probability-Law Cell-Mass Ceiling `d ≤ 1` (Paper 4, Theorem 14(b)):**
Every probability distribution `w : Fin (2^p) → ℝ` (`∑ i, w i = 1`) has at least one cell with
mass `w i ≥ 2^{-p}`, proving that effective dimension `d > 1` is impossible. -/
theorem prob_dist_max_cell_ge_inv (p : ℕ) (w : Fin (2 ^ p) → ℝ)
    (hsum : ∑ i : Fin (2 ^ p), w i = 1) :
    ∃ i : Fin (2 ^ p), ((2 : ℝ) ^ p)⁻¹ ≤ w i := by
  by_contra h
  have hlt : ∀ i : Fin (2 ^ p), w i < ((2 : ℝ) ^ p)⁻¹ := by
    intro i
    exact lt_of_not_ge (fun hi => h ⟨i, hi⟩)
  have hne : (Finset.univ : Finset (Fin (2 ^ p))).Nonempty :=
    ⟨⟨0, Nat.two_pow_pos p⟩, Finset.mem_univ _⟩
  have hsum_lt : ∑ i : Fin (2 ^ p), w i < ∑ _i : Fin (2 ^ p), ((2 : ℝ) ^ p)⁻¹ :=
    Finset.sum_lt_sum_of_nonempty hne (fun i _ => hlt i)
  have hconst : ∑ _i : Fin (2 ^ p), ((2 : ℝ) ^ p)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ p := pow_pos (by norm_num) p
    push_cast
    exact mul_inv_cancel₀ hpos.ne'
  linarith

private theorem log_one_sub_bounds_t14 {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - |x| ^ (n + 1) / (1 - |x|) ≤
      Real.log (1 - x) ∧
    Real.log (1 - x) ≤
      -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + |x| ^ (n + 1) / (1 - |x|) := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le hx n)
  constructor <;> linarith [h.1, h.2]

private theorem pow_sq_bounds_t14 {x a b lo hi : ℝ}
    (hx_lo : a ≤ x) (hx_hi : x ≤ b) (ha : 0 ≤ a)
    (hlo : lo ≤ a * a) (hhi : b * b ≤ hi) :
    lo ≤ x ^ 2 ∧ x ^ 2 ≤ hi := by
  have hx_nn : 0 ≤ x := ha.trans hx_lo
  rw [sq]
  exact ⟨hlo.trans (mul_le_mul hx_lo hx_lo ha hx_nn),
    (mul_le_mul hx_hi hx_hi hx_nn (hx_nn.trans hx_hi)).trans hhi⟩

private theorem pow_step_bounds_t14 {k : ℕ} {x a b c d lo hi : ℝ}
    (hx_lo : a ≤ x) (hx_hi : x ≤ b) (hpk_lo : c ≤ x ^ k) (hpk_hi : x ^ k ≤ d)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hlo : lo ≤ c * a) (hhi : d * b ≤ hi) :
    lo ≤ x ^ (k + 1) ∧ x ^ (k + 1) ≤ hi := by
  have hx_nn : 0 ≤ x := ha.trans hx_lo
  have hpk_nn : 0 ≤ x ^ k := hc.trans hpk_lo
  rw [pow_succ]
  exact ⟨hlo.trans (mul_le_mul hpk_lo hx_lo ha hpk_nn),
    (mul_le_mul hpk_hi hx_hi hx_nn (hpk_nn.trans hpk_hi)).trans hhi⟩

private theorem sum_range_4_neg (a : ℝ) :
    -(∑ i ∈ Finset.range 4, (-a) ^ (i + 1) / (i + 1)) =
      a - a ^ 2 / 2 + a ^ 3 / 3 - a ^ 4 / 4 := by
  simp [Finset.sum_range_succ]
  ring

private theorem sum_range_4_pos (x : ℝ) :
    -(∑ i ∈ Finset.range 4, x ^ (i + 1) / (i + 1)) =
      -(x + x ^ 2 / 2 + x ^ 3 / 3 + x ^ 4 / 4) := by
  simp [Finset.sum_range_succ]
  ring

/-- **Classical Conditioning Dimension Walls and Copy-Count Extra-Saving Ceilings
(Paper 4, Theorem 14(b)):**
With `H := H_2(log_3 2)`:
1. `94995552 / 10^8 < H < 94995553 / 10^8` and `47497776 / 10^8 < H/2 < 47497777 / 10^8`;
2. Failed-stage conditioning requires impossible dimensions
   `H + 0.05 / 0.1318 > 1.3293` and `H + (2 · 0.0548647 - (1 - H)) / 0.1318 > 1.4027`;
3. For `q ∈ {4, 6, 8}` copies, the limiting extra saving `(1 - H) / (q + log_2 3)` is
   strictly below `0.0089606`, `0.0065979`, and `0.0052212`. -/
theorem classical_entropy_conditioning_copy_constants :
    let H : ℝ := binaryEntropy (Real.logb 3 2)
    ((94995552 : ℝ) / 10 ^ 8 < H ∧ H < (94995553 : ℝ) / 10 ^ 8) ∧
    ((47497776 : ℝ) / 10 ^ 8 < H / 2 ∧ H / 2 < (47497777 : ℝ) / 10 ^ 8) ∧
    ((13293 : ℝ) / 10 ^ 4 < H + ((5 : ℝ) / 100) / ((1318 : ℝ) / 10 ^ 4)) ∧
    ((14027 : ℝ) / 10 ^ 4 < H + (2 * ((548647 : ℝ) / 10 ^ 7) - (1 - H)) / ((1318 : ℝ) / 10 ^ 4)) ∧
    ((1 - H) / (4 + Real.logb 2 3) < (89606 : ℝ) / 10 ^ 7) ∧
    ((1 - H) / (6 + Real.logb 2 3) < (65979 : ℝ) / 10 ^ 7) ∧
    ((1 - H) / (8 + Real.logb 2 3) < (52212 : ℝ) / 10 ^ 7) := by
  intro H
  have hln2 := abs_le.mp Real.log_two_near_10
  have hln3 := abs_le.mp Real.log_three_near_10
  have hln5 := abs_le.mp Real.log_five_near_10
  have h10_10 : (10 ^ 10 : ℝ) = 10000000000 := by norm_num
  have h10_8 : (10 ^ 8 : ℝ) = 100000000 := by norm_num
  have h10_7 : (10 ^ 7 : ℝ) = 10000000 := by norm_num
  have h10_4 : (10 ^ 4 : ℝ) = 10000 := by norm_num
  rw [h10_10] at hln2 hln3 hln5
  have hln2_lo : (287209 : ℝ) / 414355 - 1 / 10000000000 ≤ Real.log 2 := by linarith [hln2.1]
  have hln2_hi : Real.log 2 ≤ (287209 : ℝ) / 414355 + 1 / 10000000000 := by linarith [hln2.2]
  have hln3_lo : (109861228867 : ℝ) / 100000000000 - 1 / 10000000000 ≤ Real.log 3 := by linarith [hln3.1]
  have hln3_hi : Real.log 3 ≤ (109861228867 : ℝ) / 100000000000 + 1 / 10000000000 := by linarith [hln3.2]
  have hln5_lo : (160943791243 : ℝ) / 100000000000 - 1 / 10000000000 ≤ Real.log 5 := by linarith [hln5.1]
  have hln5_hi : Real.log 5 ≤ (160943791243 : ℝ) / 100000000000 + 1 / 10000000000 := by linarith [hln5.2]
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let pA : ℝ := 630929753 / 1000000000
  let pB : ℝ := 630929754 / 1000000000
  have hp_lo : pA < Real.logb 3 2 := by
    unfold Real.logb; rw [lt_div_iff₀ hln3_pos]; dsimp [pA]; linarith [hln2_lo, hln3_hi]
  have hp_hi : Real.logb 3 2 < pB := by
    unfold Real.logb; rw [div_lt_iff₀ hln3_pos]; dsimp [pB]; linarith [hln2_hi, hln3_lo]
  have hHB_lt : binaryEntropy pB < H :=
    binaryEntropy_strictAntiOn_half_one (lt_trans (by dsimp [pA]; norm_num) hp_lo) hp_hi
      (by dsimp [pB]; norm_num)
  have hH_ltA : H < binaryEntropy pA :=
    binaryEntropy_strictAntiOn_half_one (by dsimp [pA]; norm_num) hp_lo
      (lt_trans hp_hi (by dsimp [pB]; norm_num))
  have hH_lo_num : (949955525 : ℝ) / 1000000000 < binaryEntropy pB := by
    let a1 : ℝ := (8 / 5 : ℝ) * pB - 1
    let x2 : ℝ := 1 - (8 / 3 : ℝ) * (1 - pB)
    have ha1_1 : (948760640 : ℝ) / 100000000000 ≤ a1 ∧ a1 ≤ (948760640 : ℝ) / 100000000000 := by
      dsimp [a1, pB]; constructor <;> norm_num
    have hx2_1 : (1581267733 : ℝ) / 100000000000 ≤ x2 ∧ x2 ≤ (1581267734 : ℝ) / 100000000000 := by
      dsimp [x2, pB]; constructor <;> norm_num
    have ha1_pos : 0 < a1 := lt_of_lt_of_le (by norm_num) ha1_1.1
    have hx2_pos : 0 < x2 := lt_of_lt_of_le (by norm_num) hx2_1.1
    have hx1_abs : |-a1| < 1 := by
      rw [abs_neg, abs_of_pos ha1_pos]
      exact lt_of_le_of_lt ha1_1.2 (by norm_num)
    have hx2_abs : |x2| < 1 := by
      rw [abs_of_pos hx2_pos]
      exact lt_of_le_of_lt hx2_1.2 (by norm_num)
    have hlog_pB : Real.log pB = Real.log 5 - 3 * Real.log 2 + Real.log (1 - (-a1)) := by
      have hp_eq : pB = ((5 : ℝ) / (2 : ℝ) ^ (3 : ℕ)) * (1 - (-a1)) := by dsimp [a1, pB]; norm_num
      have hpos1 : (0 : ℝ) < 1 - (-a1) := by linarith [ha1_1.1]
      rw [hp_eq, Real.log_mul (by positivity) hpos1.ne',
        Real.log_div (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have hlog_qB : Real.log (1 - pB) = Real.log 3 - 3 * Real.log 2 + Real.log (1 - x2) := by
      have hq_eq : 1 - pB = ((3 : ℝ) / (2 : ℝ) ^ (3 : ℕ)) * (1 - x2) := by dsimp [x2, pB]; norm_num
      have hpos2 : (0 : ℝ) < 1 - x2 := sub_pos.mpr (lt_of_le_of_lt hx2_1.2 (by norm_num))
      rw [hq_eq, Real.log_mul (by positivity) hpos2.ne',
        Real.log_div (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have ha1_2 : (9001467 : ℝ) / 100000000000 ≤ a1 ^ 2 ∧ a1 ^ 2 ≤ (9001468 : ℝ) / 100000000000 :=
      pow_sq_bounds_t14 ha1_1.1 ha1_1.2 (by norm_num) (by norm_num) (by norm_num)
    have ha1_3 : (85402 : ℝ) / 100000000000 ≤ a1 ^ 3 ∧ a1 ^ 3 ≤ (85403 : ℝ) / 100000000000 :=
      pow_step_bounds_t14 ha1_1.1 ha1_1.2 ha1_2.1 ha1_2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have ha1_4 : (810 : ℝ) / 100000000000 ≤ a1 ^ 4 ∧ a1 ^ 4 ≤ (811 : ℝ) / 100000000000 :=
      pow_step_bounds_t14 ha1_1.1 ha1_1.2 ha1_3.1 ha1_3.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have ha1_5 : (7 : ℝ) / 100000000000 ≤ a1 ^ 5 ∧ a1 ^ 5 ≤ (8 : ℝ) / 100000000000 :=
      pow_step_bounds_t14 ha1_1.1 ha1_1.2 ha1_4.1 ha1_4.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hrem1 : a1 ^ 5 / (1 - a1) ≤ (9 : ℝ) / 100000000000 := by
      have hsub : (9 : ℝ) / 10 ≤ 1 - a1 := by linarith [ha1_1.2]
      have hsub_pos : (0 : ℝ) < 1 - a1 := lt_of_lt_of_le (by norm_num) hsub
      rw [div_le_iff₀ hsub_pos]
      linarith [ha1_5.2, hsub]
    have hb1 := (log_one_sub_bounds_t14 hx1_abs 4).2
    rw [abs_neg, abs_of_pos ha1_pos, sum_range_4_neg a1, show (4 + 1 : ℕ) = 5 from rfl] at hb1
    have he1 : Real.log (1 - (-a1)) < (94428820 : ℝ) / 10000000000 := by
      linarith [hb1, ha1_1.2, ha1_2.1, ha1_3.2, ha1_4.1, hrem1]
    have hx2_2 : (25004076 : ℝ) / 100000000000 ≤ x2 ^ 2 ∧ x2 ^ 2 ≤ (25004077 : ℝ) / 100000000000 :=
      pow_sq_bounds_t14 hx2_1.1 hx2_1.2 (by norm_num) (by norm_num) (by norm_num)
    have hx2_3 : (395381 : ℝ) / 100000000000 ≤ x2 ^ 3 ∧ x2 ^ 3 ≤ (395382 : ℝ) / 100000000000 :=
      pow_step_bounds_t14 hx2_1.1 hx2_1.2 hx2_2.1 hx2_2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hx2_4 : (6252 : ℝ) / 100000000000 ≤ x2 ^ 4 ∧ x2 ^ 4 ≤ (6253 : ℝ) / 100000000000 :=
      pow_step_bounds_t14 hx2_1.1 hx2_1.2 hx2_3.1 hx2_3.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hx2_5 : (98 : ℝ) / 100000000000 ≤ x2 ^ 5 ∧ x2 ^ 5 ≤ (99 : ℝ) / 100000000000 :=
      pow_step_bounds_t14 hx2_1.1 hx2_1.2 hx2_4.1 hx2_4.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hrem2 : x2 ^ 5 / (1 - x2) ≤ (110 : ℝ) / 100000000000 := by
      have hsub : (9 : ℝ) / 10 ≤ 1 - x2 := by linarith [hx2_1.2]
      have hsub_pos : (0 : ℝ) < 1 - x2 := lt_of_lt_of_le (by norm_num) hsub
      rw [div_le_iff₀ hsub_pos]
      linarith [hx2_5.2, hsub]
    have hb2 := (log_one_sub_bounds_t14 hx2_abs 4).2
    rw [abs_of_pos hx2_pos, sum_range_4_pos x2, show (4 + 1 : ℕ) = 5 from rfl] at hb2
    have he2 : Real.log (1 - x2) < -(159390300 : ℝ) / 10000000000 := by
      linarith [hb2, hx2_1.1, hx2_2.1, hx2_3.1, hx2_4.1, hrem2]
    unfold binaryEntropy Real.logb
    rw [show -(pB * (Real.log pB / Real.log 2) + (1 - pB) * (Real.log (1 - pB) / Real.log 2)) =
        -(pB * Real.log pB + (1 - pB) * Real.log (1 - pB)) / Real.log 2 by ring,
      lt_div_iff₀ hln2_pos, hlog_pB, hlog_qB]
    dsimp [pB]
    linarith [he1, he2, hln2_lo, hln3_hi, hln5_hi]
  have hH_hi_num : binaryEntropy pA < (949955529 : ℝ) / 1000000000 := by
    let a1 : ℝ := (8 / 5 : ℝ) * pA - 1
    let x2 : ℝ := 1 - (8 / 3 : ℝ) * (1 - pA)
    have ha1_1 : (948760480 : ℝ) / 100000000000 ≤ a1 ∧ a1 ≤ (948760480 : ℝ) / 100000000000 := by
      dsimp [a1, pA]; constructor <;> norm_num
    have hx2_1 : (1581267466 : ℝ) / 100000000000 ≤ x2 ∧ x2 ≤ (1581267467 : ℝ) / 100000000000 := by
      dsimp [x2, pA]; constructor <;> norm_num
    have ha1_pos : 0 < a1 := lt_of_lt_of_le (by norm_num) ha1_1.1
    have hx2_pos : 0 < x2 := lt_of_lt_of_le (by norm_num) hx2_1.1
    have hx1_abs : |-a1| < 1 := by
      rw [abs_neg, abs_of_pos ha1_pos]
      exact lt_of_le_of_lt ha1_1.2 (by norm_num)
    have hx2_abs : |x2| < 1 := by
      rw [abs_of_pos hx2_pos]
      exact lt_of_le_of_lt hx2_1.2 (by norm_num)
    have hlog_pA : Real.log pA = Real.log 5 - 3 * Real.log 2 + Real.log (1 - (-a1)) := by
      have hp_eq : pA = ((5 : ℝ) / (2 : ℝ) ^ (3 : ℕ)) * (1 - (-a1)) := by dsimp [a1, pA]; norm_num
      have hpos1 : (0 : ℝ) < 1 - (-a1) := by linarith [ha1_1.1]
      rw [hp_eq, Real.log_mul (by positivity) hpos1.ne',
        Real.log_div (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have hlog_qA : Real.log (1 - pA) = Real.log 3 - 3 * Real.log 2 + Real.log (1 - x2) := by
      have hq_eq : 1 - pA = ((3 : ℝ) / (2 : ℝ) ^ (3 : ℕ)) * (1 - x2) := by dsimp [x2, pA]; norm_num
      have hpos2 : (0 : ℝ) < 1 - x2 := sub_pos.mpr (lt_of_le_of_lt hx2_1.2 (by norm_num))
      rw [hq_eq, Real.log_mul (by positivity) hpos2.ne',
        Real.log_div (by norm_num) (by positivity), Real.log_pow]
      push_cast; ring
    have ha1_2 : (9001464 : ℝ) / 100000000000 ≤ a1 ^ 2 ∧ a1 ^ 2 ≤ (9001465 : ℝ) / 100000000000 :=
      pow_sq_bounds_t14 ha1_1.1 ha1_1.2 (by norm_num) (by norm_num) (by norm_num)
    have ha1_3 : (85402 : ℝ) / 100000000000 ≤ a1 ^ 3 ∧ a1 ^ 3 ≤ (85403 : ℝ) / 100000000000 :=
      pow_step_bounds_t14 ha1_1.1 ha1_1.2 ha1_2.1 ha1_2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have ha1_4 : (810 : ℝ) / 100000000000 ≤ a1 ^ 4 ∧ a1 ^ 4 ≤ (811 : ℝ) / 100000000000 :=
      pow_step_bounds_t14 ha1_1.1 ha1_1.2 ha1_3.1 ha1_3.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have ha1_5 : (7 : ℝ) / 100000000000 ≤ a1 ^ 5 ∧ a1 ^ 5 ≤ (8 : ℝ) / 100000000000 :=
      pow_step_bounds_t14 ha1_1.1 ha1_1.2 ha1_4.1 ha1_4.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hrem1 : a1 ^ 5 / (1 - a1) ≤ (9 : ℝ) / 100000000000 := by
      have hsub : (9 : ℝ) / 10 ≤ 1 - a1 := by linarith [ha1_1.2]
      have hsub_pos : (0 : ℝ) < 1 - a1 := lt_of_lt_of_le (by norm_num) hsub
      rw [div_le_iff₀ hsub_pos]
      linarith [ha1_5.2, hsub]
    have hb1 := (log_one_sub_bounds_t14 hx1_abs 4).1
    rw [abs_neg, abs_of_pos ha1_pos, sum_range_4_neg a1, show (4 + 1 : ℕ) = 5 from rfl] at hb1
    have he1 : (94428800 : ℝ) / 10000000000 < Real.log (1 - (-a1)) := by
      linarith [hb1, ha1_1.1, ha1_2.2, ha1_3.1, ha1_4.2, hrem1]
    have hx2_2 : (25004067 : ℝ) / 100000000000 ≤ x2 ^ 2 ∧ x2 ^ 2 ≤ (25004069 : ℝ) / 100000000000 :=
      pow_sq_bounds_t14 hx2_1.1 hx2_1.2 (by norm_num) (by norm_num) (by norm_num)
    have hx2_3 : (395381 : ℝ) / 100000000000 ≤ x2 ^ 3 ∧ x2 ^ 3 ≤ (395382 : ℝ) / 100000000000 :=
      pow_step_bounds_t14 hx2_1.1 hx2_1.2 hx2_2.1 hx2_2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hx2_4 : (6252 : ℝ) / 100000000000 ≤ x2 ^ 4 ∧ x2 ^ 4 ≤ (6253 : ℝ) / 100000000000 :=
      pow_step_bounds_t14 hx2_1.1 hx2_1.2 hx2_3.1 hx2_3.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hx2_5 : (98 : ℝ) / 100000000000 ≤ x2 ^ 5 ∧ x2 ^ 5 ≤ (99 : ℝ) / 100000000000 :=
      pow_step_bounds_t14 hx2_1.1 hx2_1.2 hx2_4.1 hx2_4.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hrem2 : x2 ^ 5 / (1 - x2) ≤ (110 : ℝ) / 100000000000 := by
      have hsub : (9 : ℝ) / 10 ≤ 1 - x2 := by linarith [hx2_1.2]
      have hsub_pos : (0 : ℝ) < 1 - x2 := lt_of_lt_of_le (by norm_num) hsub
      rw [div_le_iff₀ hsub_pos]
      linarith [hx2_5.2, hsub]
    have hb2 := (log_one_sub_bounds_t14 hx2_abs 4).1
    rw [abs_of_pos hx2_pos, sum_range_4_pos x2, show (4 + 1 : ℕ) = 5 from rfl] at hb2
    have he2 : -(159390300 : ℝ) / 10000000000 < Real.log (1 - x2) := by
      linarith [hb2, hx2_1.2, hx2_2.2, hx2_3.2, hx2_4.2, hrem2]
    unfold binaryEntropy Real.logb
    rw [show -(pA * (Real.log pA / Real.log 2) + (1 - pA) * (Real.log (1 - pA) / Real.log 2)) =
        -(pA * Real.log pA + (1 - pA) * Real.log (1 - pA)) / Real.log 2 by ring,
      div_lt_iff₀ hln2_pos, hlog_pA, hlog_qA]
    dsimp [pA]
    linarith [he1, he2, hln2_hi, hln3_lo, hln5_lo]
  have hH_lo : (949955525 : ℝ) / 1000000000 < H := lt_trans hH_lo_num hHB_lt
  have hH_hi : H < (949955529 : ℝ) / 1000000000 := lt_trans hH_ltA hH_hi_num
  have hlog2_3_lo : (1584962 : ℝ) / 1000000 < Real.logb 2 3 := by
    unfold Real.logb; rw [lt_div_iff₀ hln2_pos]; linarith [hln3_lo, hln2_hi]
  have hden4 : (0 : ℝ) < 4 + Real.logb 2 3 := by linarith
  have hden6 : (0 : ℝ) < 6 + Real.logb 2 3 := by linarith
  have hden8 : (0 : ℝ) < 8 + Real.logb 2 3 := by linarith
  refine ⟨⟨by rw [h10_8]; linarith, by rw [h10_8]; linarith⟩,
    ⟨by rw [h10_8]; linarith, by rw [h10_8]; linarith⟩,
    by rw [h10_4]; linarith,
    by rw [h10_4, h10_7]; linarith, ?_, ?_, ?_⟩
  · rw [h10_7, div_lt_iff₀ hden4]; linarith
  · rw [h10_7, div_lt_iff₀ hden6]; linarith
  · rw [h10_7, div_lt_iff₀ hden8]; linarith

private theorem norm_exp_two_pi_I_sub_one (x : ℝ) :
    ‖Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) - 1‖ = 2 * |Real.sin (Real.pi * x)| := by
  have hfac : Complex.exp ((2 * Real.pi * x : ℝ) * Complex.I) - 1 =
      Complex.exp ((Real.pi * x : ℝ) * Complex.I) *
        (Complex.exp ((Real.pi * x : ℝ) * Complex.I) - Complex.exp ((-(Real.pi * x) : ℝ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    have h1 : ((Real.pi * x : ℝ) : ℂ) * Complex.I + ((Real.pi * x : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have h2 : ((Real.pi * x : ℝ) : ℂ) * Complex.I + ((-(Real.pi * x) : ℝ) : ℂ) * Complex.I = 0 := by
      push_cast; ring
    rw [h1, h2, Complex.exp_zero]
  have hdiff : Complex.exp ((Real.pi * x : ℝ) * Complex.I) -
      Complex.exp ((-(Real.pi * x) : ℝ) * Complex.I) =
      ((2 * Real.sin (Real.pi * x) : ℝ) : ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_sin]
    push_cast; ring
  rw [hfac, hdiff, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

private theorem norm_geom_exp_sum_eq (M : ℕ) (z : ℝ) (hsin : Real.sin (Real.pi * z) ≠ 0) :
    ‖∑ a ∈ Finset.range M, Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I)‖ =
    |Real.sin (Real.pi * (M : ℝ) * z)| / |Real.sin (Real.pi * z)| := by
  let ζ : ℂ := Complex.exp ((2 * Real.pi * z : ℝ) * Complex.I)
  have hterm : ∀ a : ℕ, Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I) = ζ ^ a := by
    intro a
    dsimp [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    have h0 := norm_exp_two_pi_I_sub_one z
    rw [show Complex.exp ((2 * Real.pi * z : ℝ) * Complex.I) = ζ from rfl, h1, sub_self,
      norm_zero] at h0
    have : |Real.sin (Real.pi * z)| = 0 := by linarith
    exact hsin (abs_eq_zero.mp this)
  simp_rw [hterm]
  rw [geom_sum_eq hζ_ne M, Complex.norm_div]
  have hpow : ζ ^ M = Complex.exp ((2 * Real.pi * ((M : ℝ) * z) : ℝ) * Complex.I) := by
    dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [hpow, norm_exp_two_pi_I_sub_one ((M : ℝ) * z), norm_exp_two_pi_I_sub_one z]
  have hmul_arg : Real.pi * ((M : ℝ) * z) = Real.pi * (M : ℝ) * z := by ring
  rw [hmul_arg, mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0)]

/-- **Pointwise Dyadic Fejér Majorant of the Dirichlet Kernel (Paper 4, Theorem 14(c)):**
For EVERY `N : ℕ` and EVERY real `z : ℝ`,
`‖D_N(z)‖ ≤ 10 · ∑_{j = 0}^{⌊log_2(N + 1)⌋} F_{2^j}(z)`. -/
theorem dyadic_fejer_dirichlet_majorant (N : ℕ) (z : ℝ) :
    ‖dirichletKernel N z‖ ≤
      10 * ∑ j ∈ Finset.range (Nat.log 2 (N + 1) + 1), fejerKernel (2 ^ j) z := by
  classical
  have hF_nn : ∀ j : ℕ, 0 ≤ fejerKernel (2 ^ j) z := fun j => by
    unfold fejerKernel; positivity
  have hsingle : ∀ j : ℕ, j ≤ Nat.log 2 (N + 1) →
      10 * fejerKernel (2 ^ j) z ≤
        10 * ∑ i ∈ Finset.range (Nat.log 2 (N + 1) + 1), fejerKernel (2 ^ i) z := by
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Finset.single_le_sum (fun i _ => hF_nn i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  have hD_triv : ‖dirichletKernel N z‖ ≤ (2 * N + 1 : ℝ) := by
    unfold dirichletKernel
    have h1 := norm_sum_le (Finset.Icc (-(N : ℤ)) (N : ℤ))
      (fun a => Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I))
    have hunit : ∀ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ‖Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I)‖ = 1 := by
      intro a _
      have heq : 2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I =
          ((2 * Real.pi * (a : ℝ) * z : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    rw [Finset.sum_congr rfl hunit, Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc] at h1
    have hcard : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
    rw [hcard] at h1
    push_cast at h1
    exact h1
  let k0 : ℤ := round z
  let u : ℝ := z - (k0 : ℝ)
  let d : ℝ := |u|
  have hd_le : d ≤ 1 / 2 := abs_sub_round z
  have hsin_eq : |Real.sin (Real.pi * z)| = Real.sin (Real.pi * d) := by
    have hz_eq : Real.pi * z = Real.pi * u + (k0 : ℝ) * Real.pi := by dsimp [u]; ring
    rw [hz_eq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    rcases le_or_gt 0 u with hu | hu
    · have hdu : d = u := abs_of_nonneg hu
      rw [hdu, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hu)
        (by nlinarith [hd_le, Real.pi_pos])
    · have hdu : d = -u := abs_of_neg hu
      rw [show Real.pi * u = -(Real.pi * d) by rw [hdu]; ring, Real.sin_neg, abs_neg, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le (abs_nonneg _))
        (by nlinarith [hd_le, Real.pi_pos])
  by_cases hd0 : d = 0
  · have hu0 : u = 0 := abs_eq_zero.mp hd0
    have hz_int : z = (k0 : ℝ) := by dsimp [u] at hu0; linarith
    let j0 : ℕ := Nat.log 2 (N + 1)
    have hM_gt : N + 1 < 2 ^ (j0 + 1) := Nat.lt_pow_succ_log_self (by decide) (N + 1)
    have hF_eq : fejerKernel (2 ^ j0) z = (2 ^ j0 : ℝ) := by
      unfold fejerKernel
      have hone : ∀ a ∈ Finset.range (2 ^ j0),
          Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I) = 1 := by
        intro a _
        rw [hz_int]
        have heq : 2 * Real.pi * (a : ℂ) * ((k0 : ℝ) : ℂ) * Complex.I =
            (((a : ℤ) * k0 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
        rw [heq, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
      rw [Finset.sum_congr rfl hone, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      have hpos : (0 : ℝ) < ((2 ^ j0 : ℕ) : ℝ) := by exact_mod_cast Nat.two_pow_pos j0
      rw [Complex.norm_natCast, sq, one_div, inv_mul_cancel_left₀ hpos.ne']
      push_cast; rfl
    have hcmp : (2 * N + 1 : ℝ) ≤ 10 * (2 ^ j0 : ℝ) := by
      have hnat : 2 * N + 1 ≤ 10 * 2 ^ j0 := by rw [pow_succ] at hM_gt; omega
      exact_mod_cast hnat
    calc ‖dirichletKernel N z‖ ≤ (2 * N + 1 : ℝ) := hD_triv
      _ ≤ 10 * (2 ^ j0 : ℝ) := hcmp
      _ = 10 * fejerKernel (2 ^ j0) z := by rw [hF_eq]
      _ ≤ 10 * ∑ j ∈ Finset.range (Nat.log 2 (N + 1) + 1), fejerKernel (2 ^ j) z :=
          hsingle j0 le_rfl
  · have hd_pos : 0 < d := lt_of_le_of_ne (abs_nonneg u) (Ne.symm hd0)
    have hsin_ge : 2 * d ≤ |Real.sin (Real.pi * z)| := by
      rw [hsin_eq]
      have h1 := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hd_pos.le)
        (by nlinarith [hd_le, Real.pi_pos])
      have h2 : 2 / Real.pi * (Real.pi * d) = 2 * d := by field_simp [Real.pi_pos.ne'] <;> ring
      linarith
    have hsin_ne : Real.sin (Real.pi * z) ≠ 0 := by
      intro h0; rw [h0, abs_zero] at hsin_ge; linarith
    have hD_inv : ‖dirichletKernel N z‖ ≤ 1 / (2 * d) := by
      have hshift : dirichletKernel N z =
          Complex.exp ((-(2 * Real.pi * (N : ℝ) * z) : ℝ) * Complex.I) *
            ∑ k ∈ Finset.range (2 * N + 1),
              Complex.exp (2 * Real.pi * (k : ℂ) * (z : ℂ) * Complex.I) := by
        unfold dirichletKernel
        rw [Int.Icc_eq_finset_map, Finset.sum_map, Finset.mul_sum]
        have hcard : ((N : ℤ) + 1 - -(N : ℤ)).toNat = 2 * N + 1 := by omega
        rw [hcard]
        apply Finset.sum_congr rfl
        intro k _
        simp only [Function.Embedding.trans_apply, Nat.castEmbedding_apply, addLeftEmbedding_apply]
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hshift, Complex.norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
        norm_geom_exp_sum_eq (2 * N + 1) z hsin_ne]
      calc |Real.sin (Real.pi * ((2 * N + 1 : ℕ) : ℝ) * z)| / |Real.sin (Real.pi * z)|
          ≤ 1 / |Real.sin (Real.pi * z)| :=
            div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (abs_nonneg _)
        _ ≤ 1 / (2 * d) := one_div_le_one_div_of_le (by linarith) hsin_ge
    let Jmax : ℕ := Nat.log 2 (N + 1)
    let Sgood : Finset ℕ := (Finset.range (Jmax + 1)).filter (fun j => ((2 ^ j : ℕ) : ℝ) * d ≤ 1 / 2)
    have h0_mem : 0 ∈ Sgood := by
      simp only [Sgood, Finset.mem_filter, Finset.mem_range, pow_zero, Nat.cast_one, one_mul]
      exact ⟨Nat.succ_pos _, hd_le⟩
    obtain ⟨jstar, hj_mem, hj_max⟩ := Finset.exists_max_image Sgood id ⟨0, h0_mem⟩
    have hj_le : jstar ≤ Jmax := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj_mem).1)
    have hj_md : ((2 ^ jstar : ℕ) : ℝ) * d ≤ 1 / 2 := (Finset.mem_filter.mp hj_mem).2
    let M : ℕ := 2 ^ jstar
    have hM_pos : (0 : ℝ) < (M : ℝ) := by dsimp [M]; exact_mod_cast Nat.two_pow_pos jstar
    have hF_lb : 4 * (M : ℝ) / Real.pi ^ 2 ≤ fejerKernel M z := by
      unfold fejerKernel
      rw [norm_geom_exp_sum_eq M z hsin_ne]
      have hsinM : 2 * (M : ℝ) * d ≤ |Real.sin (Real.pi * (M : ℝ) * z)| := by
        have hM_eq : Real.pi * (M : ℝ) * z = Real.pi * ((M : ℝ) * u) + ((M : ℤ) * k0 : ℤ) * Real.pi := by
          dsimp [u]; push_cast; ring
        rw [hM_eq, Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
        have harg : |Real.pi * ((M : ℝ) * u)| ≤ Real.pi / 2 := by
          rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hM_pos]
          dsimp [M, d] at hj_md ⊢
          nlinarith [Real.pi_pos]
        have h1 := Real.mul_abs_le_abs_sin harg
        rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hM_pos] at h1
        have h2 : 2 / Real.pi * (Real.pi * ((M : ℝ) * |u|)) = 2 * (M : ℝ) * d := by
          dsimp [d]; field_simp [Real.pi_pos.ne'] <;> ring
        linarith
      have hsin_ub : |Real.sin (Real.pi * z)| ≤ Real.pi * d := by
        rw [hsin_eq]
        exact Real.sin_le (mul_nonneg Real.pi_pos.le hd_pos.le)
      have hratio : 2 * (M : ℝ) / Real.pi ≤ |Real.sin (Real.pi * (M : ℝ) * z)| / |Real.sin (Real.pi * z)| := by
        calc 2 * (M : ℝ) / Real.pi = (2 * (M : ℝ) * d) / (Real.pi * d) := by
              field_simp [Real.pi_pos.ne', hd_pos.ne'] <;> ring
          _ ≤ |Real.sin (Real.pi * (M : ℝ) * z)| / (Real.pi * d) :=
              div_le_div_of_nonneg_right hsinM (by positivity)
          _ ≤ |Real.sin (Real.pi * (M : ℝ) * z)| / |Real.sin (Real.pi * z)| :=
              div_le_div_of_nonneg_left (abs_nonneg _) (lt_of_lt_of_le (by linarith) hsin_ge) hsin_ub
      have hsq : (2 * (M : ℝ) / Real.pi) ^ 2 ≤
          (|Real.sin (Real.pi * (M : ℝ) * z)| / |Real.sin (Real.pi * z)|) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hratio 2
      have hclean : 4 * (M : ℝ) / Real.pi ^ 2 = (1 / (M : ℝ)) * (2 * (M : ℝ) / Real.pi) ^ 2 := by
        field_simp [hM_pos.ne', Real.pi_pos.ne'] <;> ring
      rw [hclean]
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hD_le_4M : ‖dirichletKernel N z‖ ≤ 4 * (M : ℝ) := by
      by_cases htop : jstar = Jmax
      · have hM_gt : N + 1 < 2 * M := by
          dsimp [M]; rw [htop, mul_comm, ← pow_succ]
          exact Nat.lt_pow_succ_log_self (by decide) (N + 1)
        have hnat : 2 * N + 1 ≤ 4 * M := by omega
        exact hD_triv.trans (by exact_mod_cast hnat)
      · have hj_succ_le : jstar + 1 ≤ Jmax := by omega
        have hnot_mem : ¬ (jstar + 1 ∈ Sgood) := by
          intro hmem
          have hle := hj_max (jstar + 1) hmem
          dsimp [id] at hle; omega
        have h2Md_gt : 1 / 2 < ((2 ^ (jstar + 1) : ℕ) : ℝ) * d := by
          by_contra hle
          exact hnot_mem (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), le_of_not_gt hle⟩)
        have h2M_eq : ((2 ^ (jstar + 1) : ℕ) : ℝ) = 2 * (M : ℝ) := by
          dsimp [M]; rw [pow_succ]; push_cast; ring
        rw [h2M_eq] at h2Md_gt
        have hinv_le : 1 / (2 * d) ≤ 4 * (M : ℝ) := by
          rw [div_le_iff₀ (by linarith)]; linarith
        exact hD_inv.trans hinv_le
    have hpi_sq : Real.pi ^ 2 < 10 := by
      have hlt : Real.pi < 3.15 := Real.pi_lt_d2
      nlinarith [Real.pi_pos]
    have h10F : 4 * (M : ℝ) ≤ 10 * fejerKernel M z := by
      have h1 : Real.pi ^ 2 * (4 * (M : ℝ) / Real.pi ^ 2) = 4 * (M : ℝ) := by
        field_simp [Real.pi_pos.ne'] <;> ring
      calc 4 * (M : ℝ) = Real.pi ^ 2 * (4 * (M : ℝ) / Real.pi ^ 2) := h1.symm
        _ ≤ 10 * (4 * (M : ℝ) / Real.pi ^ 2) :=
            mul_le_mul_of_nonneg_right hpi_sq.le (by positivity)
        _ ≤ 10 * fejerKernel M z := mul_le_mul_of_nonneg_left hF_lb (by norm_num)
    exact hD_le_4M.trans (h10F.trans (hsingle jstar hj_le))

private theorem fin_char_orthogonality {m : ℕ} (hm : 0 < m) (k : ℤ) :
    (∑ ξ : Fin m, Complex.exp (2 * Real.pi * (k : ℂ) * (ξ.val : ℂ) / (m : ℂ) * Complex.I)) =
    if (m : ℤ) ∣ k then (m : ℂ) else 0 := by
  have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  by_cases hdvd : (m : ℤ) ∣ k
  · rw [if_pos hdvd]
    obtain ⟨q, rfl⟩ := hdvd
    have hone : ∀ ξ : Fin m,
        Complex.exp (2 * Real.pi * (((m : ℤ) * q : ℤ) : ℂ) * (ξ.val : ℂ) / (m : ℂ) * Complex.I) = 1 := by
      intro ξ
      have heq : 2 * Real.pi * (((m : ℤ) * q : ℤ) : ℂ) * (ξ.val : ℂ) / (m : ℂ) * Complex.I =
          ((q * (ξ.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hmC] <;> ring
      rw [heq, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [Finset.sum_congr rfl (fun ξ _ => hone ξ), Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  · rw [if_neg hdvd]
    let ζ : ℂ := Complex.exp ((2 * Real.pi * ((k : ℝ) / (m : ℝ)) : ℝ) * Complex.I)
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      have h0 := norm_exp_two_pi_I_sub_one ((k : ℝ) / (m : ℝ))
      rw [show Complex.exp ((2 * Real.pi * ((k : ℝ) / (m : ℝ)) : ℝ) * Complex.I) = ζ from rfl,
        h1, sub_self, norm_zero] at h0
      have hsin0 : Real.sin (Real.pi * ((k : ℝ) / (m : ℝ))) = 0 :=
        abs_eq_zero.mp (by linarith)
      obtain ⟨q, hq⟩ := Real.sin_eq_zero_iff.mp hsin0
      have hkq : (k : ℝ) = (q : ℝ) * (m : ℝ) := by
        have hpi := Real.pi_pos.ne'
        have : (k : ℝ) / (m : ℝ) = (q : ℝ) := by
          apply mul_left_cancel₀ hpi
          rw [mul_comm] at hq
          exact hq.symm
        exact (div_eq_iff hmR).mp this
      have hkint : k = (m : ℤ) * q := by
        have : (k : ℝ) = (((m : ℤ) * q : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      exact hdvd ⟨q, hkint⟩
    have hsum_range :
        (∑ ξ : Fin m, Complex.exp (2 * Real.pi * (k : ℂ) * (ξ.val : ℂ) / (m : ℂ) * Complex.I)) =
        ∑ j ∈ Finset.range m, ζ ^ j := by
      rw [Fin.sum_univ_eq_sum_range (fun j => Complex.exp (2 * Real.pi * (k : ℂ) * (j : ℂ) / (m : ℂ) * Complex.I)) m]
      apply Finset.sum_congr rfl
      intro j _
      dsimp [ζ]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    rw [hsum_range, geom_sum_eq hζ_ne m]
    have hpow : ζ ^ m = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have heq : (m : ℂ) * (((2 * Real.pi * ((k : ℝ) / (m : ℝ)) : ℝ) : ℂ) * Complex.I) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hmC] <;> ring
      rw [heq, Complex.exp_int_mul, Complex.exp_two_pi_mul_I, one_zpow]
    rw [hpow, sub_self, zero_div]

private theorem fin_parseval_real {m : ℕ} (hm : 0 < m) (f g : Fin m → ℝ)
    (hg_real : ∀ ξ : Fin m, (finDFT m g ξ).im = 0) :
    (1 / (m : ℝ)) * ∑ ξ : Fin m, ‖finDFT m f ξ‖ ^ 2 * (finDFT m g ξ).re =
    ∑ h : Fin m, g h * ∑ x : Fin m, f x * f ⟨(x.val + h.val) % m, Nat.mod_lt _ hm⟩ := by
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hreal_sum :
      ((∑ ξ : Fin m, ‖finDFT m f ξ‖ ^ 2 * (finDFT m g ξ).re : ℝ) : ℂ) =
      ∑ ξ : Fin m, (finDFT m f ξ * conj (finDFT m f ξ)) * finDFT m g ξ := by
    push_cast
    apply Finset.sum_congr rfl
    intro ξ _
    have hns : (‖finDFT m f ξ‖ : ℂ) ^ 2 = finDFT m f ξ * conj (finDFT m f ξ) := by
      rw [Complex.mul_conj, ← Complex.norm_mul_self_eq_normSq, ← sq]; push_cast; rfl
    have hgre : ((finDFT m g ξ).re : ℂ) = finDFT m g ξ :=
      Complex.ext rfl (by simp [hg_real ξ])
    rw [hns, hgre]
  have hexpand :
      (∑ ξ : Fin m, (finDFT m f ξ * conj (finDFT m f ξ)) * finDFT m g ξ) =
      ∑ h : Fin m, (g h : ℂ) *
        ∑ x : Fin m, (f x : ℂ) *
          ∑ y : Fin m, (f y : ℂ) *
            ∑ ξ : Fin m, Complex.exp
              (2 * Real.pi * (((y.val : ℤ) - (x.val : ℤ) - (h.val : ℤ) : ℤ) : ℂ) *
                (ξ.val : ℂ) / (m : ℂ) * Complex.I) := by
    have hterm : ∀ ξ : Fin m,
        (finDFT m f ξ * conj (finDFT m f ξ)) * finDFT m g ξ =
        ∑ h : Fin m, (g h : ℂ) *
          ∑ x : Fin m, (f x : ℂ) *
            ∑ y : Fin m, (f y : ℂ) *
              Complex.exp
                (2 * Real.pi * (((y.val : ℤ) - (x.val : ℤ) - (h.val : ℤ) : ℤ) : ℂ) *
                  (ξ.val : ℂ) / (m : ℂ) * Complex.I) := by
      intro ξ
      unfold finDFT
      rw [map_sum]
      simp_rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro h _
      rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      have hconj_exp :
          conj (-(2 * Real.pi * ((y.val * ξ.val : ℕ) : ℂ) / (m : ℂ) * Complex.I)) =
          2 * Real.pi * ((y.val * ξ.val : ℕ) : ℂ) / (m : ℂ) * Complex.I := by
        simp only [map_neg, map_mul, map_div₀, Complex.conj_ofNat, Complex.conj_ofReal,
          Complex.conj_natCast, Complex.conj_I]
        ring
      rw [hconj_exp]
      have hexp_mul :
          Complex.exp (-(2 * Real.pi * ((x.val * ξ.val : ℕ) : ℂ) / (m : ℂ) * Complex.I)) *
          Complex.exp (2 * Real.pi * ((y.val * ξ.val : ℕ) : ℂ) / (m : ℂ) * Complex.I) *
          Complex.exp (-(2 * Real.pi * ((h.val * ξ.val : ℕ) : ℂ) / (m : ℂ) * Complex.I)) =
          Complex.exp
            (2 * Real.pi * (((y.val : ℤ) - (x.val : ℤ) - (h.val : ℤ) : ℤ) : ℂ) *
              (ξ.val : ℂ) / (m : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      calc (f x : ℂ) * Complex.exp (-(2 * Real.pi * ((x.val * ξ.val : ℕ) : ℂ) / (m : ℂ) * Complex.I)) *
            ((f y : ℂ) * Complex.exp (2 * Real.pi * ((y.val * ξ.val : ℕ) : ℂ) / (m : ℂ) * Complex.I)) *
            ((g h : ℂ) * Complex.exp (-(2 * Real.pi * ((h.val * ξ.val : ℕ) : ℂ) / (m : ℂ) * Complex.I)))
          = (g h : ℂ) * ((f x : ℂ) * ((f y : ℂ) *
              (Complex.exp (-(2 * Real.pi * ((x.val * ξ.val : ℕ) : ℂ) / (m : ℂ) * Complex.I)) *
               Complex.exp (2 * Real.pi * ((y.val * ξ.val : ℕ) : ℂ) / (m : ℂ) * Complex.I) *
               Complex.exp (-(2 * Real.pi * ((h.val * ξ.val : ℕ) : ℂ) / (m : ℂ) * Complex.I))))) := by ring
        _ = (g h : ℂ) * ((f x : ℂ) * ((f y : ℂ) *
              Complex.exp
                (2 * Real.pi * (((y.val : ℤ) - (x.val : ℤ) - (h.val : ℤ) : ℤ) : ℂ) *
                  (ξ.val : ℂ) / (m : ℂ) * Complex.I))) := by rw [hexp_mul]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro h _
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro x _
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y _
    rw [← Finset.mul_sum]
  have hinner : ∀ h x : Fin m,
      (∑ y : Fin m, (f y : ℂ) *
        ∑ ξ : Fin m, Complex.exp
          (2 * Real.pi * (((y.val : ℤ) - (x.val : ℤ) - (h.val : ℤ) : ℤ) : ℂ) *
            (ξ.val : ℂ) / (m : ℂ) * Complex.I)) =
      (f ⟨(x.val + h.val) % m, Nat.mod_lt _ hm⟩ : ℂ) * (m : ℂ) := by
    intro h x
    simp_rw [fin_char_orthogonality hm]
    let y0 : Fin m := ⟨(x.val + h.val) % m, Nat.mod_lt _ hm⟩
    rw [Finset.sum_eq_single y0]
    · have hdvd0 : (m : ℤ) ∣ ((y0.val : ℤ) - (x.val : ℤ) - (h.val : ℤ)) := by
        refine ⟨-(((x.val + h.val) / m : ℕ) : ℤ), ?_⟩
        have hdiv : ((m * ((x.val + h.val) / m) + (x.val + h.val) % m : ℕ) : ℤ) =
            ((x.val + h.val : ℕ) : ℤ) := by
          exact_mod_cast Nat.div_add_mod (x.val + h.val) m
        simp only [Nat.cast_add, Nat.cast_mul] at hdiv
        have hy0 : (y0.val : ℤ) = (((x.val + h.val) % m : ℕ) : ℤ) := rfl
        have hstep : (((x.val + h.val) % m : ℕ) : ℤ) - (x.val : ℤ) - (h.val : ℤ) =
            (((x.val + h.val) % m : ℕ) : ℤ) - ((x.val : ℤ) + (h.val : ℤ)) := by ring
        rw [hy0, hstep, ← hdiv]
        ring
      rw [if_pos hdvd0]
    · intro y _ hy_ne
      have hndvd : ¬ ((m : ℤ) ∣ ((y.val : ℤ) - (x.val : ℤ) - (h.val : ℤ))) := by
        intro ⟨q, hq⟩
        apply hy_ne
        ext
        dsimp [y0]
        have hy_lt := y.isLt
        have hmod : y.val % m = (x.val + h.val) % m := by
          have h1 : (y.val : ℤ) = (x.val + h.val : ℕ) + (m : ℤ) * q := by push_cast; linarith
          have h2 : ((y.val : ℤ) % (m : ℤ)) = (((x.val + h.val : ℕ) : ℤ) % (m : ℤ)) := by
            rw [h1, Int.add_mul_emod_self_left]
          exact_mod_cast h2
        rwa [Nat.mod_eq_of_lt hy_lt] at hmod
      rw [if_neg hndvd, mul_zero]
    · intro hnot; exact absurd (Finset.mem_univ y0) hnot
  have hC : ((∑ ξ : Fin m, ‖finDFT m f ξ‖ ^ 2 * (finDFT m g ξ).re : ℝ) : ℂ) =
      (((m : ℝ) * ∑ h : Fin m, g h * ∑ x : Fin m, f x * f ⟨(x.val + h.val) % m, Nat.mod_lt _ hm⟩ : ℝ) : ℂ) := by
    rw [hreal_sum, hexpand]
    simp_rw [hinner]
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro h _
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    ring
  have hR : ∑ ξ : Fin m, ‖finDFT m f ξ‖ ^ 2 * (finDFT m g ξ).re =
      (m : ℝ) * ∑ h : Fin m, g h * ∑ x : Fin m, f x * f ⟨(x.val + h.val) % m, Nat.mod_lt _ hm⟩ := by
    exact_mod_cast hC
  rw [hR, one_div, inv_mul_cancel_left₀ hmR.ne']

/-- **Dyadic Fejér / Parseval Signed-vs-Absolute Fourier Overlap Equivalence (Paper 4, Theorem 14(c)):**
On `Fin m` (`m ≥ 1`), for any nonnegative signal `f ≥ 0` and real-Fourier shift weights `W, W'`
satisfying `W' h ≤ C · W h` and `‖Ŵ(ξ)‖ ≤ Ŵ'(ξ)` pointwise:
`S ≤ A ≤ C · S` (instantiating `C = 100 J_T J_V` from `rational_shift_fejer_majorant`). -/
theorem fejer_overlap_domination {m : ℕ} (hm : 0 < m) {C : ℝ}
    (f W W' : Fin m → ℝ)
    (hf : ∀ x : Fin m, 0 ≤ f x)
    (hW' : ∀ h : Fin m, W' h ≤ C * W h)
    (hW_real : ∀ ξ : Fin m, (finDFT m W ξ).im = 0)
    (hW'_real : ∀ ξ : Fin m, (finDFT m W' ξ).im = 0)
    (hmaj : ∀ ξ : Fin m, ‖finDFT m W ξ‖ ≤ (finDFT m W' ξ).re) :
    let S : ℝ := (1 / (m : ℝ)) * ∑ ξ : Fin m, ‖finDFT m f ξ‖ ^ 2 * (finDFT m W ξ).re
    let A : ℝ := (1 / (m : ℝ)) * ∑ ξ : Fin m, ‖finDFT m f ξ‖ ^ 2 * ‖finDFT m W ξ‖
    S ≤ A ∧ A ≤ C * S := by
  intro S A
  have hm_nn : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
  have hSA : S ≤ A := by
    dsimp [S, A]
    apply mul_le_mul_of_nonneg_left _ hm_nn
    apply Finset.sum_le_sum
    intro ξ _
    exact mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (sq_nonneg _)
  have hAS' : A ≤ (1 / (m : ℝ)) * ∑ ξ : Fin m, ‖finDFT m f ξ‖ ^ 2 * (finDFT m W' ξ).re := by
    dsimp [A]
    apply mul_le_mul_of_nonneg_left _ hm_nn
    apply Finset.sum_le_sum
    intro ξ _
    exact mul_le_mul_of_nonneg_left (hmaj ξ) (sq_nonneg _)
  have hS_eq := fin_parseval_real hm f W hW_real
  have hS'_eq := fin_parseval_real hm f W' hW'_real
  have hS'_le : (1 / (m : ℝ)) * ∑ ξ : Fin m, ‖finDFT m f ξ‖ ^ 2 * (finDFT m W' ξ).re ≤ C * S := by
    rw [hS'_eq]
    dsimp [S]; rw [hS_eq, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro h _
    have hG_nn : 0 ≤ ∑ x : Fin m, f x * f ⟨(x.val + h.val) % m, Nat.mod_lt _ hm⟩ :=
      Finset.sum_nonneg (fun x _ => mul_nonneg (hf x) (hf _))
    calc W' h * ∑ x : Fin m, f x * f ⟨(x.val + h.val) % m, Nat.mod_lt _ hm⟩
        ≤ (C * W h) * ∑ x : Fin m, f x * f ⟨(x.val + h.val) % m, Nat.mod_lt _ hm⟩ :=
          mul_le_mul_of_nonneg_right (hW' h) hG_nn
      _ = C * (W h * ∑ x : Fin m, f x * f ⟨(x.val + h.val) % m, Nat.mod_lt _ hm⟩) := by ring
  exact ⟨hSA, hAS'.trans hS'_le⟩

/-! ### Item 5: dyadic Fejér coefficients and the rational-shift majorant (Paper 4, Thm 14(c)) -/

private theorem card_fiber_i5 (M : ℕ) (d : ℤ) :
    (Finset.filter (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = d)
      (Finset.range M ×ˢ Finset.range M)).card = ((M : ℤ) - |d|).toNat := by
  rcases le_or_gt 0 d with hd | hd
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hd
    rw [abs_of_nonneg hd]
    rw [show ((M : ℤ) - (n : ℤ)).toNat = M - n by
      omega]
    rw [← Finset.card_range (M - n)]
    symm
    apply Finset.card_nbij' (fun i => (i + n, i)) (fun p => p.2)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter,
        Finset.mem_product] at hi ⊢
      omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter,
        Finset.mem_product] at hp ⊢
      omega
    · intro i _
      rfl
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter,
        Finset.mem_product] at hp
      (refine Prod.ext ?_ ?_ <;> (try dsimp only) <;> omega)
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr hd.le)
    rw [abs_of_neg hd, hn]
    rw [show ((M : ℤ) - (n : ℤ)).toNat = M - n by
      omega]
    rw [← Finset.card_range (M - n)]
    symm
    apply Finset.card_nbij' (fun i => (i, i + n)) (fun p => p.1)
    · intro i hi
      simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter,
        Finset.mem_product] at hi ⊢
      omega
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter,
        Finset.mem_product] at hp ⊢
      omega
    · intro i _
      rfl
    · rintro ⟨a, b⟩ hp
      simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_filter,
        Finset.mem_product] at hp
      (refine Prod.ext ?_ ?_ <;> (try dsimp only) <;> omega)

private theorem double_sum_diff_i5 (M N : ℕ) (hMN : M ≤ N + 1) (g : ℤ → ℂ) :
    ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, g ((a : ℤ) - b) =
      ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((((M : ℤ) - |d|).toNat : ℕ) : ℂ) * g d := by
  have hmaps : ∀ p ∈ Finset.range M ×ˢ Finset.range M,
      (p.1 : ℤ) - p.2 ∈ Finset.Icc (-(N : ℤ)) (N : ℤ) := by
    intro p hp
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_Icc] at hp ⊢
    omega
  calc ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M, g ((a : ℤ) - b)
      = ∑ p ∈ Finset.range M ×ˢ Finset.range M, g ((p.1 : ℤ) - p.2) := by
        rw [Finset.sum_product]
    _ = ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          ∑ p ∈ Finset.filter (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = d)
            (Finset.range M ×ˢ Finset.range M), g ((p.1 : ℤ) - p.2) := by
        symm
        exact Finset.sum_fiberwise_of_maps_to hmaps _
    _ = ∑ d ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), ((((M : ℤ) - |d|).toNat : ℕ) : ℂ) * g d := by
        apply Finset.sum_congr rfl
        intro d _
        have h1 : ∀ p ∈ Finset.filter (fun p : ℕ × ℕ => (p.1 : ℤ) - p.2 = d)
            (Finset.range M ×ˢ Finset.range M), g ((p.1 : ℤ) - p.2) = g d :=
          fun p hp => by rw [(Finset.mem_filter.mp hp).2]
        rw [Finset.sum_congr rfl h1, Finset.sum_const, card_fiber_i5, nsmul_eq_mul]

private theorem hpair_i5 (a b : ℕ) (z : ℝ) :
    Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I) *
        conj (Complex.exp (2 * Real.pi * (b : ℂ) * (z : ℂ) * Complex.I)) =
      Complex.exp (2 * Real.pi * ((((a : ℤ) - (b : ℤ) : ℤ)) : ℂ) * (z : ℂ) * Complex.I) := by
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, map_natCast, Complex.conj_I]
  push_cast
  ring

private theorem ofReal_fejer_i5 (M : ℕ) (S : ℂ) :
    (((1 / (M : ℝ)) * ‖S‖ ^ 2 : ℝ) : ℂ) = (1 / (M : ℂ)) * (S * conj S) := by
  (rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring)

private theorem hcoef_i5 (M : ℕ) (hM : 0 < M) (d : ℤ) :
    max 0 (1 - ((|d| : ℤ) : ℝ) / (M : ℝ)) = ((((M : ℤ) - |d|).toNat : ℕ) : ℝ) / (M : ℝ) := by
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  rcases le_total |d| (M : ℤ) with h | h
  · have h2 : ((((M : ℤ) - |d|).toNat : ℕ) : ℤ) = (M : ℤ) - |d| :=
      Int.toNat_of_nonneg (sub_nonneg.mpr h)
    have e : ((((M : ℤ) - |d|).toNat : ℕ) : ℝ) = (M : ℝ) - ((|d| : ℤ) : ℝ) := by
      exact_mod_cast h2
    have hle : ((|d| : ℤ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h
    rw [e, sub_div, div_self hMr.ne', max_eq_right]
    rw [sub_nonneg]
    exact (div_le_one hMr).mpr hle
  · have e : ((M : ℤ) - |d|).toNat = 0 := Int.toNat_eq_zero.mpr (sub_nonpos.mpr h)
    have hle : (M : ℝ) ≤ ((|d| : ℤ) : ℝ) := by exact_mod_cast h
    rw [e, Nat.cast_zero, zero_div, max_eq_left]
    rw [sub_nonpos]
    exact (one_le_div hMr).mpr hle

private theorem fejer_expand_i5 (N M : ℕ) (hM : 0 < M) (hMN : M ≤ N + 1) (z : ℝ) :
    ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        ((max 0 (1 - ((|a| : ℤ) : ℝ) / (M : ℝ)) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I) =
      ((fejerKernel M z : ℝ) : ℂ) := by
  have hR : ((fejerKernel M z : ℝ) : ℂ) = (1 / (M : ℂ)) *
      ∑ a ∈ Finset.range M, ∑ b ∈ Finset.range M,
        Complex.exp (2 * Real.pi * ((((a : ℤ) - (b : ℤ) : ℤ)) : ℂ) * (z : ℂ) * Complex.I) := by
    unfold fejerKernel
    rw [ofReal_fejer_i5, map_sum, Finset.sum_mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact hpair_i5 a b z
  have hD := double_sum_diff_i5 M N hMN
    (fun d : ℤ => Complex.exp (2 * Real.pi * (d : ℂ) * (z : ℂ) * Complex.I))
  try beta_reduce at hD
  rw [hR, hD, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [hcoef_i5 M hM d]
  push_cast
  ring

/-- Dyadic triangular Fejér coefficients: nonnegative, supported in `[-N, N]`, bounded by
`10 J_N` with `J_N = 1 + ⌊log_2(N+1)⌋`, with Fourier series `10 ∑_j F_{2^j}`. -/
theorem dyadic_fejer_coefficients (N : ℕ) :
    (∀ a : ℤ, 0 ≤ dyadicFejerCoeff N a) ∧
    (∀ a : ℤ, (N : ℤ) < |a| → dyadicFejerCoeff N a = 0) ∧
    (∀ a : ℤ, dyadicFejerCoeff N a ≤ 10 * ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ)) ∧
    (∀ z : ℝ,
      ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (dyadicFejerCoeff N a : ℂ) *
            Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I) =
        ((10 * ∑ j ∈ Finset.range (Nat.log 2 (N + 1) + 1), fejerKernel (2 ^ j) z : ℝ) : ℂ)) := by
  have hpow : ∀ j ∈ Finset.range (Nat.log 2 (N + 1) + 1), 2 ^ j ≤ N + 1 := by
    intro j hj
    have hj' : j ≤ Nat.log 2 (N + 1) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    exact (Nat.pow_le_pow_right (by norm_num) hj').trans (Nat.pow_log_le_self 2 (by omega))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a
    unfold dyadicFejerCoeff
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => le_max_left _ _)
  · intro a ha
    unfold dyadicFejerCoeff
    rw [Finset.sum_eq_zero, mul_zero]
    intro j hj
    have hpos : (0 : ℝ) < (2 : ℝ) ^ j := by positivity
    have h1 : (2 : ℝ) ^ j ≤ (N : ℝ) + 1 := by exact_mod_cast hpow j hj
    have h2 : (N : ℝ) + 1 ≤ ((|a| : ℤ) : ℝ) := by
      have : (N : ℤ) + 1 ≤ |a| := Int.add_one_le_iff.mpr ha
      exact_mod_cast this
    have hle : (2 : ℝ) ^ j ≤ ((|a| : ℤ) : ℝ) := h1.trans h2
    apply max_eq_left
    rw [sub_nonpos]
    exact (one_le_div hpos).mpr hle
  · intro a
    unfold dyadicFejerCoeff
    have hs : ∑ j ∈ Finset.range (Nat.log 2 (N + 1) + 1),
        max 0 (1 - ((|a| : ℤ) : ℝ) / ((2 : ℝ) ^ j)) ≤
          ∑ j ∈ Finset.range (Nat.log 2 (N + 1) + 1), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro j _
      apply max_le (by norm_num)
      have : 0 ≤ ((|a| : ℤ) : ℝ) / ((2 : ℝ) ^ j) :=
        div_nonneg (by exact_mod_cast abs_nonneg a) (by positivity)
      linarith
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hs
    linarith
  · intro z
    have hc : ∀ a : ℤ, ((dyadicFejerCoeff N a : ℝ) : ℂ) =
        10 * ∑ j ∈ Finset.range (Nat.log 2 (N + 1) + 1),
          ((max 0 (1 - ((|a| : ℤ) : ℝ) / ((2 : ℝ) ^ j)) : ℝ) : ℂ) := by
      intro a
      unfold dyadicFejerCoeff
      rw [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ofNat]
    have key : ∀ j ∈ Finset.range (Nat.log 2 (N + 1) + 1),
        ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ((max 0 (1 - ((|a| : ℤ) : ℝ) / ((2 : ℝ) ^ j)) : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I) =
          ((fejerKernel (2 ^ j) z : ℝ) : ℂ) := by
      intro j hj
      have h := fejer_expand_i5 N (2 ^ j) (by positivity) (hpow j hj) z
      have e : ((2 ^ j : ℕ) : ℝ) = (2 : ℝ) ^ j := by norm_num
      rw [e] at h
      exact h
    calc ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          (dyadicFejerCoeff N a : ℂ) *
            Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I)
        = ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
            ∑ j ∈ Finset.range (Nat.log 2 (N + 1) + 1),
              10 * (((max 0 (1 - ((|a| : ℤ) : ℝ) / ((2 : ℝ) ^ j)) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I)) := by
          apply Finset.sum_congr rfl
          intro a _
          rw [hc a, Finset.mul_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = ∑ j ∈ Finset.range (Nat.log 2 (N + 1) + 1),
            10 * ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
              ((max 0 (1 - ((|a| : ℤ) : ℝ) / ((2 : ℝ) ^ j)) : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          rw [Finset.mul_sum]
      _ = ∑ j ∈ Finset.range (Nat.log 2 (N + 1) + 1),
            10 * ((fejerKernel (2 ^ j) z : ℝ) : ℂ) := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [key j hj]
      _ = ((10 * ∑ j ∈ Finset.range (Nat.log 2 (N + 1) + 1),
            fejerKernel (2 ^ j) z : ℝ) : ℂ) := by
          (rw [← Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_sum,
            Complex.ofReal_ofNat])

/-- Pair weight: the common shape of `W` (coefficients `1`) and `W'` (Fejér coefficients). -/
private noncomputable def pairW_i5 (k : ℕ) (P : ℤ) (D T V : ℕ) (c1 c2 : ℤ → ℝ) (h : Fin (2 ^ k)) : ℝ :=
  ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
    if (D : ℤ) ∣ v + P * t ∧ ((v + P * t) / (D : ℤ)) % (2 : ℤ) ^ k = (h.val : ℤ) then
      c1 t * c2 v else 0

/-- Phase `θ_r = (r - ξ / 2^k) / D`. -/
private noncomputable def shiftPhase_i5 (k D : ℕ) (ξ : Fin (2 ^ k)) (r : Fin D) : ℝ :=
  ((r.val : ℝ) - (ξ.val : ℝ) / (2 : ℝ) ^ k) / (D : ℝ)

private theorem weight_eq_pair_i5 (k : ℕ) (P : ℤ) (D T : ℕ) (hD : 0 < D) (R : ℝ) (hR : 0 ≤ R)
    (h : Fin (2 ^ k)) :
    rationalShiftWeight k P D T R h =
      pairW_i5 k P D T ⌊R * (D : ℝ)⌋₊ (fun _ => 1) (fun _ => 1) h := by
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hRD : 0 ≤ R * (D : ℝ) := mul_nonneg hR hDr.le
  have hD0 : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have hkey : ∀ y : ℤ, (y : ℝ) ≤ R * (D : ℝ) ↔ y ≤ ((⌊R * (D : ℝ)⌋₊ : ℕ) : ℤ) := by
    intro y
    constructor
    · intro hy
      by_contra hc
      push_neg at hc
      have h1 : ((⌊R * (D : ℝ)⌋₊ : ℕ) : ℤ) + 1 ≤ y := hc
      have h2 : R * (D : ℝ) < ((⌊R * (D : ℝ)⌋₊ : ℕ) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : ((⌊R * (D : ℝ)⌋₊ : ℕ) : ℝ) + 1 ≤ (y : ℝ) := by exact_mod_cast h1
      linarith
    · intro hy
      have h1 : (y : ℝ) ≤ ((⌊R * (D : ℝ)⌋₊ : ℕ) : ℝ) := by exact_mod_cast hy
      have h2 : ((⌊R * (D : ℝ)⌋₊ : ℕ) : ℝ) ≤ R * (D : ℝ) := Nat.floor_le hRD
      linarith
  unfold rationalShiftWeight pairW_i5
  apply Finset.sum_congr rfl
  intro t _
  have hmem : ∀ n : ℤ, n ∈ Finset.Icc ⌈((P * t : ℤ) : ℝ) / (D : ℝ) - R⌉
      ⌊((P * t : ℤ) : ℝ) / (D : ℝ) + R⌋ ↔
        (-(((⌊R * (D : ℝ)⌋₊ : ℕ) : ℤ)) ≤ (D : ℤ) * n - P * t ∧
          (D : ℤ) * n - P * t ≤ ((⌊R * (D : ℝ)⌋₊ : ℕ) : ℤ)) := by
    intro n
    have e1 : (((P * t : ℤ) : ℝ) / (D : ℝ) - R ≤ (n : ℝ)) ↔
        (((P * t - D * n : ℤ) : ℝ) ≤ R * (D : ℝ)) := by
      (rw [sub_le_iff_le_add, div_le_iff₀ hDr]; push_cast
       constructor <;> intro h <;> linarith)
    have e2 : ((n : ℝ) ≤ ((P * t : ℤ) : ℝ) / (D : ℝ) + R) ↔
        (((D * n - P * t : ℤ) : ℝ) ≤ R * (D : ℝ)) := by
      (rw [← sub_le_iff_le_add, le_div_iff₀ hDr]; push_cast
       constructor <;> intro h <;> linarith)
    rw [Finset.mem_Icc, Int.ceil_le, Int.le_floor, e1, e2, hkey, hkey]
    omega
  have hcard :
      (Finset.filter (fun n : ℤ => n % (2 : ℤ) ^ k = (h.val : ℤ))
        (Finset.Icc ⌈((P * t : ℤ) : ℝ) / (D : ℝ) - R⌉
          ⌊((P * t : ℤ) : ℝ) / (D : ℝ) + R⌋)).card =
      (Finset.filter (fun v : ℤ => (D : ℤ) ∣ v + P * t ∧
          ((v + P * t) / (D : ℤ)) % (2 : ℤ) ^ k = (h.val : ℤ))
        (Finset.Icc (-(((⌊R * (D : ℝ)⌋₊ : ℕ) : ℤ))) (((⌊R * (D : ℝ)⌋₊ : ℕ) : ℤ)))).card := by
    apply Finset.card_nbij' (fun n => (D : ℤ) * n - P * t) (fun v => (v + P * t) / (D : ℤ))
    · intro n hn
      simp only [Finset.mem_coe, Finset.mem_filter] at hn ⊢
      obtain ⟨hn1, hn2⟩ := hn
      rw [hmem] at hn1
      refine ⟨Finset.mem_Icc.mpr ⟨hn1.1, hn1.2⟩, ⟨n, by ring⟩, ?_⟩
      rw [show (D : ℤ) * n - P * t + P * t = (D : ℤ) * n by ring,
        Int.mul_ediv_cancel_left _ hD0]
      exact hn2
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter] at hv ⊢
      obtain ⟨hv1, ⟨c, hc⟩, hv3⟩ := hv
      refine ⟨?_, hv3⟩
      obtain ⟨a1, a2⟩ := Finset.mem_Icc.mp hv1
      rw [hmem, hc, Int.mul_ediv_cancel_left _ hD0]
      constructor <;> linarith
    · intro n _
      try dsimp only
      rw [show (D : ℤ) * n - P * t + P * t = (D : ℤ) * n by ring,
        Int.mul_ediv_cancel_left _ hD0]
    · intro v hv
      simp only [Finset.mem_coe, Finset.mem_filter] at hv
      obtain ⟨_, ⟨c, hc⟩, _⟩ := hv
      try dsimp only
      rw [hc, Int.mul_ediv_cancel_left _ hD0]
      linarith
  rw [hcard]
  simp only [mul_one]
  rw [Finset.sum_boole]

private theorem key_point_i5 (k D : ℕ) (hD : 0 < D) (ξ : Fin (2 ^ k)) (y : ℤ) :
    ∑ x : Fin (2 ^ k),
        (if (D : ℤ) ∣ y ∧ (y / (D : ℤ)) % (2 : ℤ) ^ k = (x.val : ℤ) then (1 : ℂ) else 0) *
          Complex.exp (-(2 * Real.pi * ((x.val * ξ.val : ℕ) : ℂ) / ((2 ^ k : ℕ) : ℂ) *
            Complex.I)) =
      (1 / (D : ℂ)) * ∑ r : Fin D,
        Complex.exp (2 * Real.pi * (y : ℂ) * ((shiftPhase_i5 k D ξ r : ℝ) : ℂ) * Complex.I) := by
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have hDz : (D : ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have h2k : (2 : ℂ) ^ k ≠ 0 := pow_ne_zero _ two_ne_zero
  have hsplit : ∀ r : Fin D,
      Complex.exp (2 * Real.pi * (y : ℂ) * ((shiftPhase_i5 k D ξ r : ℝ) : ℂ) * Complex.I) =
        Complex.exp (2 * Real.pi * (y : ℂ) * (r.val : ℂ) / (D : ℂ) * Complex.I) *
          Complex.exp (-(2 * Real.pi * (y : ℂ) * (ξ.val : ℂ) / ((2 : ℂ) ^ k * (D : ℂ)) *
            Complex.I)) := by
    intro r
    rw [← Complex.exp_add]
    congr 1
    unfold shiftPhase_i5
    push_cast
    ring
  rw [Finset.sum_congr rfl (fun r _ => hsplit r), ← Finset.sum_mul,
    fin_char_orthogonality hD y]
  by_cases hdvd : (D : ℤ) ∣ y
  · rw [if_pos hdvd, ← mul_assoc, one_div_mul_cancel hDc, one_mul]
    obtain ⟨q, rfl⟩ := hdvd
    have hq : (D : ℤ) * q / (D : ℤ) = q := Int.mul_ediv_cancel_left q hDz
    simp only [hq, dvd_mul_right, true_and]
    have hm : (0 : ℤ) < (2 : ℤ) ^ k := by positivity
    have hr0 : 0 ≤ q % (2 : ℤ) ^ k := Int.emod_nonneg q hm.ne'
    have hr1 : q % (2 : ℤ) ^ k < (2 : ℤ) ^ k := Int.emod_lt_of_pos q hm
    have hcast : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; ring
    have hlt : (q % (2 : ℤ) ^ k).toNat < 2 ^ k := by
      have : (((q % (2 : ℤ) ^ k).toNat : ℕ) : ℤ) < ((2 ^ k : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg hr0, hcast]
        exact hr1
      exact_mod_cast this
    obtain ⟨h0, hh0⟩ : ∃ h0 : Fin (2 ^ k), ((h0.val : ℕ) : ℤ) = q % (2 : ℤ) ^ k :=
      ⟨⟨_, hlt⟩, Int.toNat_of_nonneg hr0⟩
    rw [Finset.sum_eq_single_of_mem h0 (Finset.mem_univ _)]
    · rw [if_pos hh0.symm, one_mul]
      have hdecomp : (q : ℂ) = ((h0.val : ℕ) : ℂ) +
          (2 : ℂ) ^ k * (((q / (2 : ℤ) ^ k : ℤ)) : ℂ) := by
        have h1 : q % (2 : ℤ) ^ k + (2 : ℤ) ^ k * (q / (2 : ℤ) ^ k) = q := by
          linarith [Int.emod_add_mul_ediv q ((2 : ℤ) ^ k)]
        rw [← hh0] at h1
        have h2 := congrArg (fun z : ℤ => (z : ℂ)) h1
        push_cast at h2
        exact h2.symm
      rw [Complex.exp_eq_exp_iff_exists_int]
      refine ⟨(ξ.val : ℤ) * (q / (2 : ℤ) ^ k), ?_⟩
      push_cast
      rw [hdecomp]
      (field_simp; ring)
    · intro x _ hx
      rw [if_neg, zero_mul]
      intro hc
      exact hx (Fin.ext (by exact_mod_cast hc.symm.trans hh0.symm))
  · rw [if_neg hdvd, zero_mul, mul_zero]
    apply Finset.sum_eq_zero
    intro x _
    rw [if_neg (fun h => hdvd h.1), zero_mul]

private theorem pair_dft_i5 (k : ℕ) (P : ℤ) (D T V : ℕ) (hD : 0 < D) (c1 c2 : ℤ → ℝ)
    (ξ : Fin (2 ^ k)) :
    finDFT (2 ^ k) (pairW_i5 k P D T V c1 c2) ξ =
      (1 / (D : ℂ)) * ∑ r : Fin D,
        (∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), (c1 t : ℂ) *
            Complex.exp (2 * Real.pi * (t : ℂ) * (((P : ℝ) * shiftPhase_i5 k D ξ r : ℝ) : ℂ) *
              Complex.I)) *
        (∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), (c2 v : ℂ) *
            Complex.exp (2 * Real.pi * (v : ℂ) * ((shiftPhase_i5 k D ξ r : ℝ) : ℂ) *
              Complex.I)) := by
  have hL : finDFT (2 ^ k) (pairW_i5 k P D T V c1 c2) ξ =
      ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
        ((c1 t * c2 v : ℝ) : ℂ) * ∑ x : Fin (2 ^ k),
          (if (D : ℤ) ∣ v + P * t ∧ ((v + P * t) / (D : ℤ)) % (2 : ℤ) ^ k = (x.val : ℤ)
            then (1 : ℂ) else 0) *
          Complex.exp (-(2 * Real.pi * ((x.val * ξ.val : ℕ) : ℂ) / ((2 ^ k : ℕ) : ℂ) *
            Complex.I)) := by
    unfold finDFT pairW_i5
    simp only [Complex.ofReal_sum, Finset.sum_mul]
    calc _ = ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ∑ x : Fin (2 ^ k),
            ∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
              ((if (D : ℤ) ∣ v + P * t ∧ ((v + P * t) / (D : ℤ)) % (2 : ℤ) ^ k = (x.val : ℤ)
                then c1 t * c2 v else 0 : ℝ) : ℂ) *
              Complex.exp (-(2 * Real.pi * ((x.val * ξ.val : ℕ) : ℂ) / ((2 ^ k : ℕ) : ℂ) *
                Complex.I)) := Finset.sum_comm
      _ = ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
            ∑ x : Fin (2 ^ k),
              ((if (D : ℤ) ∣ v + P * t ∧ ((v + P * t) / (D : ℤ)) % (2 : ℤ) ^ k = (x.val : ℤ)
                then c1 t * c2 v else 0 : ℝ) : ℂ) *
              Complex.exp (-(2 * Real.pi * ((x.val * ξ.val : ℕ) : ℂ) / ((2 ^ k : ℕ) : ℂ) *
                Complex.I)) := Finset.sum_congr rfl (fun t _ => Finset.sum_comm)
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> simp
  have hsplit : ∀ (t v : ℤ) (r : Fin D),
      Complex.exp (2 * Real.pi * (((v + P * t : ℤ)) : ℂ) * ((shiftPhase_i5 k D ξ r : ℝ) : ℂ) *
          Complex.I) =
        Complex.exp (2 * Real.pi * (t : ℂ) * (((P : ℝ) * shiftPhase_i5 k D ξ r : ℝ) : ℂ) *
          Complex.I) *
        Complex.exp (2 * Real.pi * (v : ℂ) * ((shiftPhase_i5 k D ξ r : ℝ) : ℂ) * Complex.I) := by
    intro t v r
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hL]
  calc _ = ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
          ∑ r : Fin D, (1 / (D : ℂ)) *
            (((c1 t : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) *
                (((P : ℝ) * shiftPhase_i5 k D ξ r : ℝ) : ℂ) * Complex.I)) *
              ((c2 v : ℂ) * Complex.exp (2 * Real.pi * (v : ℂ) *
                ((shiftPhase_i5 k D ξ r : ℝ) : ℂ) * Complex.I))) := by
        apply Finset.sum_congr rfl
        intro t _
        apply Finset.sum_congr rfl
        intro v _
        rw [key_point_i5 k D hD ξ (v + P * t), Finset.mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [hsplit t v r, Complex.ofReal_mul]
        ring
    _ = ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ∑ r : Fin D,
          ∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), (1 / (D : ℂ)) *
            (((c1 t : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) *
                (((P : ℝ) * shiftPhase_i5 k D ξ r : ℝ) : ℂ) * Complex.I)) *
              ((c2 v : ℂ) * Complex.exp (2 * Real.pi * (v : ℂ) *
                ((shiftPhase_i5 k D ξ r : ℝ) : ℂ) * Complex.I))) :=
        Finset.sum_congr rfl (fun t _ => Finset.sum_comm)
    _ = ∑ r : Fin D, ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
          ∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ), (1 / (D : ℂ)) *
            (((c1 t : ℂ) * Complex.exp (2 * Real.pi * (t : ℂ) *
                (((P : ℝ) * shiftPhase_i5 k D ξ r : ℝ) : ℂ) * Complex.I)) *
              ((c2 v : ℂ) * Complex.exp (2 * Real.pi * (v : ℂ) *
                ((shiftPhase_i5 k D ξ r : ℝ) : ℂ) * Complex.I))) := Finset.sum_comm
    _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro r _
        rw [Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro t _
        rw [Finset.mul_sum]

private theorem dir_real_i5 (N : ℕ) (z : ℝ) : dirichletKernel N z = ((dirichletKernel N z).re : ℂ) := by
  symm
  rw [← Complex.conj_eq_iff_re]
  unfold dirichletKernel
  rw [map_sum]
  apply Finset.sum_nbij' (fun a => -a) (fun a => -a)
  · intro a ha
    simp only [Finset.mem_Icc] at ha ⊢
    omega
  · intro a ha
    simp only [Finset.mem_Icc] at ha ⊢
    omega
  · intro a _
    simp
  · intro a _
    simp
  · intro a _
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, map_intCast, Complex.conj_I]
    push_cast
    ring

private theorem re_abs_le_norm_i5 (w : ℂ) : |w.re| ≤ ‖w‖ := by
  exact Complex.abs_re_le_norm w

/-- Rational-shift Fejér majorant (Paper 4, Thm 14(c)): with `V = ⌊R D⌋` and
`J_N = 1 + ⌊log_2(N+1)⌋`, `0 ≤ W' ≤ 100 J_T J_V W`, both transforms are real, and `‖Ŵ‖ ≤ Re Ŵ'` pointwise. -/
theorem rational_shift_fejer_majorant (k : ℕ) (P : ℤ) (D T : ℕ) (hD : 0 < D)
    (R : ℝ) (hR : 0 ≤ R) :
    let W : Fin (2 ^ k) → ℝ := rationalShiftWeight k P D T R
    let V : ℕ := ⌊R * (D : ℝ)⌋₊
    let W' : Fin (2 ^ k) → ℝ := rationalShiftMajorant k P D T V
    let J : ℕ → ℝ := fun N => ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ)
    (∀ h : Fin (2 ^ k), 0 ≤ W' h) ∧
    (∀ h : Fin (2 ^ k), W' h ≤ 100 * J T * J V * W h) ∧
    (∀ ξ : Fin (2 ^ k), (finDFT (2 ^ k) W ξ).im = 0) ∧
    (∀ ξ : Fin (2 ^ k), (finDFT (2 ^ k) W' ξ).im = 0) ∧
    (∀ ξ : Fin (2 ^ k), ‖finDFT (2 ^ k) W ξ‖ ≤ (finDFT (2 ^ k) W' ξ).re) := by
  dsimp only
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hDinv : (0 : ℝ) < 1 / (D : ℝ) := one_div_pos.mpr hDr
  have cT := dyadic_fejer_coefficients T
  have cV := dyadic_fejer_coefficients ⌊R * (D : ℝ)⌋₊
  have hWfun : rationalShiftWeight k P D T R =
      pairW_i5 k P D T ⌊R * (D : ℝ)⌋₊ (fun _ => 1) (fun _ => 1) :=
    funext (weight_eq_pair_i5 k P D T hD R hR)
  have hW'fun : rationalShiftMajorant k P D T ⌊R * (D : ℝ)⌋₊ =
      pairW_i5 k P D T ⌊R * (D : ℝ)⌋₊ (dyadicFejerCoeff T) (dyadicFejerCoeff ⌊R * (D : ℝ)⌋₊) :=
    rfl
  have hΦ : ∀ (N : ℕ) (z : ℝ),
      0 ≤ 10 * ∑ j ∈ Finset.range (Nat.log 2 (N + 1) + 1), fejerKernel (2 ^ j) z :=
    fun N z => mul_nonneg (by norm_num)
      (Finset.sum_nonneg fun j _ => by unfold fejerKernel; positivity)
  have hDFT_W : ∀ ξ : Fin (2 ^ k), finDFT (2 ^ k) (rationalShiftWeight k P D T R) ξ =
      (((1 / (D : ℝ)) * ∑ r : Fin D,
        (dirichletKernel T ((P : ℝ) * shiftPhase_i5 k D ξ r)).re *
          (dirichletKernel ⌊R * (D : ℝ)⌋₊ (shiftPhase_i5 k D ξ r)).re : ℝ) : ℂ) := by
    intro ξ
    rw [hWfun, pair_dft_i5 k P D T _ hD]
    symm
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    · push_cast; ring
    · apply Finset.sum_congr rfl
      intro r _
      rw [Complex.ofReal_mul, ← dir_real_i5, ← dir_real_i5]
      unfold dirichletKernel
      simp only [Complex.ofReal_one, one_mul]
  have hDFT_W' : ∀ ξ : Fin (2 ^ k),
      finDFT (2 ^ k) (rationalShiftMajorant k P D T ⌊R * (D : ℝ)⌋₊) ξ =
      (((1 / (D : ℝ)) * ∑ r : Fin D,
        (10 * ∑ j ∈ Finset.range (Nat.log 2 (T + 1) + 1),
            fejerKernel (2 ^ j) ((P : ℝ) * shiftPhase_i5 k D ξ r)) *
          (10 * ∑ j ∈ Finset.range (Nat.log 2 (⌊R * (D : ℝ)⌋₊ + 1) + 1),
            fejerKernel (2 ^ j) (shiftPhase_i5 k D ξ r)) : ℝ) : ℂ) := by
    intro ξ
    rw [hW'fun, pair_dft_i5 k P D T _ hD]
    symm
    rw [Complex.ofReal_mul, Complex.ofReal_sum]
    congr 1
    · push_cast; ring
    · apply Finset.sum_congr rfl
      intro r _
      rw [cT.2.2.2, cV.2.2.2]
      exact Complex.ofReal_mul _ _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [hW'fun]
    unfold pairW_i5
    apply Finset.sum_nonneg
    intro t _
    apply Finset.sum_nonneg
    intro v _
    split_ifs
    · exact mul_nonneg (cT.1 t) (cV.1 v)
    · exact le_refl 0
  · intro h
    rw [hW'fun, hWfun]
    unfold pairW_i5
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v _
    split_ifs
    · calc dyadicFejerCoeff T t * dyadicFejerCoeff ⌊R * (D : ℝ)⌋₊ v
          ≤ (10 * ((Nat.log 2 (T + 1) + 1 : ℕ) : ℝ)) *
              (10 * ((Nat.log 2 (⌊R * (D : ℝ)⌋₊ + 1) + 1 : ℕ) : ℝ)) :=
            mul_le_mul (cT.2.2.1 t) (cV.2.2.1 v) (cV.1 v) (by positivity)
        _ = 100 * ((Nat.log 2 (T + 1) + 1 : ℕ) : ℝ) *
              ((Nat.log 2 (⌊R * (D : ℝ)⌋₊ + 1) + 1 : ℕ) : ℝ) * (1 * 1) := by ring
    · simp
  · intro ξ
    rw [hDFT_W ξ, Complex.ofReal_im]
  · intro ξ
    rw [hDFT_W' ξ, Complex.ofReal_im]
  · intro ξ
    rw [hDFT_W ξ, hDFT_W' ξ, Complex.ofReal_re]
    rw [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_mul, abs_of_pos hDinv]
    apply mul_le_mul_of_nonneg_left _ hDinv.le
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [abs_mul]
    exact mul_le_mul
      ((re_abs_le_norm_i5 _).trans (dyadic_fejer_dirichlet_majorant _ _))
      ((re_abs_le_norm_i5 _).trans (dyadic_fejer_dirichlet_majorant _ _))
      (abs_nonneg _) (hΦ _ _)

/-- Rational-shift signed-vs-absolute overlap equivalence (Paper 4, Thm 14(c)):
for nonnegative `f` on `ℤ / 2^k ℤ`, `S ≤ A ≤ 100 J_T J_V S` with `V = ⌊R D⌋` and `J_N = 1 + ⌊log_2(N+1)⌋`. -/
theorem rational_shift_overlap_domination (k : ℕ) (P : ℤ) (D T : ℕ) (hD : 0 < D)
    (R : ℝ) (hR : 0 ≤ R) (f : Fin (2 ^ k) → ℝ) (hf : ∀ x : Fin (2 ^ k), 0 ≤ f x) :
    let W : Fin (2 ^ k) → ℝ := rationalShiftWeight k P D T R
    let V : ℕ := ⌊R * (D : ℝ)⌋₊
    let J : ℕ → ℝ := fun N => ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ)
    let S : ℝ := (1 / ((2 ^ k : ℕ) : ℝ)) *
      ∑ ξ : Fin (2 ^ k), ‖finDFT (2 ^ k) f ξ‖ ^ 2 * (finDFT (2 ^ k) W ξ).re
    let A : ℝ := (1 / ((2 ^ k : ℕ) : ℝ)) *
      ∑ ξ : Fin (2 ^ k), ‖finDFT (2 ^ k) f ξ‖ ^ 2 * ‖finDFT (2 ^ k) W ξ‖
    S ≤ A ∧ A ≤ 100 * J T * J V * S := by
  have hmaj := rational_shift_fejer_majorant k P D T hD R hR
  dsimp only at hmaj ⊢
  obtain ⟨_, h2, h3, h4, h5⟩ := hmaj
  exact fejer_overlap_domination (by positivity) f _ _ hf h2 h3 h4 h5

private theorem afDecodeBody_append (v : ℕ) (u w : List AFSym) :
    afDecodeBody v (u ++ w) = afDecodeBody (afDecodeBody v u) w := by
  induction u generalizing v with
  | nil => rfl
  | cons s u ih => exact ih (afStepVal v s)

private theorem afCountTern_append (u w : List AFSym) :
    afCountTern (u ++ w) = afCountTern u + afCountTern w := by
  induction u with
  | nil => simp [afCountTern]
  | cons s u ih => simp [afCountTern, ih, Nat.add_assoc]

private theorem afBinTernInversions_append (u w : List AFSym) :
    afBinTernInversions (u ++ w) =
      afBinTernInversions u + afBinTernInversions w + afCountBin u * afCountTern w := by
  induction u with
  | nil => simp [afBinTernInversions, afCountBin]
  | cons s u ih =>
      simp only [List.cons_append, afBinTernInversions, afCountBin, afCountTern_append, ih]
      cases s <;> simp [afIsBin] <;> ring

/-- **Universal Faithfulness of Avoid-Five SRS `AF` and Termination of Side System `S1`
(Paper 4, Theorem 14(d)):**
1. Every carry rule 4–9 preserves `afDecodeBody` identically on all prefixes and suffixes;
2. Every leading normalization rule 10–12 preserves `afDecodeBody 1` identically on all suffixes;
3. All three dynamic rules 1–3 (`ad -> d`, `bbbd -> ggd`, `aabbd -> d`) apply `afMap` identically
   for EVERY natural number `k : ℕ`;
4. Every rewrite step using ANY rule of side system `S1` (rules 4–12) strictly decreases the
   well-founded lexicographic measure `(afCountTern w, afBinTernInversions w)`. -/
theorem af_srs_faithful_and_s1_terminates :
    (∀ r ∈ afCarryRules, ∀ (v : ℕ) (rest : List AFSym),
      afDecodeBody v (r.1 ++ rest) = afDecodeBody v (r.2 ++ rest)) ∧
    (∀ r ∈ afLeadRules, ∀ (rest : List AFSym),
      afDecodeBody 1 (r.1 ++ rest) = afDecodeBody 1 (r.2 ++ rest)) ∧
    (∀ k : ℕ,
      afMap (afDecodeBody k [.a, .d]) = some (afDecodeBody k [.d]) ∧
      afMap (afDecodeBody k [.b, .b, .b, .d]) = some (afDecodeBody k [.g, .g, .d]) ∧
      afMap (afDecodeBody k [.a, .a, .b, .b, .d]) = some (afDecodeBody k [.d])) ∧
    (∀ r ∈ afCarryRules ++ afLeadRules, ∀ pre suf : List AFSym,
      afCountTern (pre ++ r.2 ++ suf) < afCountTern (pre ++ r.1 ++ suf) ∨
      (afCountTern (pre ++ r.2 ++ suf) = afCountTern (pre ++ r.1 ++ suf) ∧
        afBinTernInversions (pre ++ r.2 ++ suf) < afBinTernInversions (pre ++ r.1 ++ suf))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r hr v rest
    simp only [afCarryRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [afDecodeBody_append, afDecodeBody, afStepVal] <;>
      congr 1 <;> ring
  · intro r hr rest
    simp only [afLeadRules, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;>
      simp only [afDecodeBody_append, afDecodeBody, afStepVal]
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · change afMap (2 * k) = some k
      unfold afMap
      split
      · congr 1; omega
      · split
        · congr 1; omega
        · omega
    · change afMap (2 * (2 * (2 * k + 1) + 1) + 1) = some (3 * (3 * k + 2) + 2)
      unfold afMap
      split
      · omega
      · split
        · omega
        · split
          · congr 1; omega
          · omega
    · change afMap (2 * (2 * (2 * (2 * k)) + 1) + 1) = some k
      unfold afMap
      split
      · omega
      · split
        · omega
        · split
          · omega
          · split
            · congr 1; omega
            · omega
  · intro r hr pre suf
    simp only [List.mem_append, afCarryRules, afLeadRules, List.mem_cons, List.not_mem_nil,
      or_false] at hr
    rcases hr with (rfl | rfl | rfl | rfl | rfl | rfl) | (rfl | rfl | rfl)
    · right
      simp [afCountTern_append, afBinTernInversions_append,
        afCountTern, afBinTernInversions, afIsBin, afIsTern]
    · right
      simp [afCountTern_append, afBinTernInversions_append,
        afCountTern, afBinTernInversions, afIsBin, afIsTern]
    · right
      simp [afCountTern_append, afBinTernInversions_append,
        afCountTern, afBinTernInversions, afIsBin, afIsTern]
    · right
      simp [afCountTern_append, afBinTernInversions_append,
        afCountTern, afBinTernInversions, afIsBin, afIsTern]
    · right
      simp [afCountTern_append, afBinTernInversions_append,
        afCountTern, afBinTernInversions, afIsBin, afIsTern]
    · right
      simp [afCountTern_append, afBinTernInversions_append,
        afCountTern, afBinTernInversions, afIsBin, afIsTern]
    · left
      simp [afCountTern_append, afCountTern, afIsTern]
    · left
      simp [afCountTern_append, afCountTern, afIsTern]
    · left
      simp [afCountTern_append, afCountTern, afIsTern]

/-! ## Theorem 14(a) Combinatorial Lower Bounds: Classical Rotation & 5-Chart Eulerian Walks -/

private def decEulerWalk : ℕ → Fin 5 → (Fin 5 → List Bool) → List Bool
  | 0, _, _ => []
  | fuel + 1, cur, stks =>
      match stks cur with
      | [] => []
      | b :: rest =>
          b :: decEulerWalk fuel (decStepChart cur b) (Function.update stks cur rest)

private theorem decEulerWalk_props (fuel : ℕ) :
    ∀ (cur : Fin 5) (stks : Fin 5 → List Bool),
      (∑ s : Fin 5, (stks s).length) = fuel →
      (∀ u : Fin 5,
        ((stks u).length : ℤ) + (if u = 0 then 1 else 0) =
          (∑ s : Fin 5,
            ((if decEvenChart s = u then ((stks s).count false : ℤ) else 0) +
             (if decOddChart s = u then ((stks s).count true : ℤ) else 0))) +
          (if u = cur then 1 else 0)) →
      (∀ s : Fin 5, s ≠ 0 → stks s ≠ [] → (stks s).getLast? = some (decTreeBit s)) →
      (decEulerWalk fuel cur stks).length = fuel ∧
      decWalkEnd cur (decEulerWalk fuel cur stks) = 0 ∧
      (∀ u : Fin 5, ∀ b : Bool,
        decWalkEdgeCount cur u b (decEulerWalk fuel cur stks) = (stks u).count b) := by
  induction fuel with
  | zero =>
    intro cur stks hlen hbal _
    have hall_nil : ∀ s : Fin 5, stks s = [] := by
      intro s
      have h0 : (stks s).length = 0 :=
        (Finset.sum_eq_zero_iff.mp hlen) s (Finset.mem_univ s)
      exact List.eq_nil_of_length_eq_zero h0
    have hcur0 : cur = 0 := by
      by_contra hne
      have hb := hbal cur
      simp [hall_nil, hne] at hb
    subst hcur0
    refine ⟨rfl, rfl, fun u b => ?_⟩
    simp [decEulerWalk, decWalkEdgeCount, hall_nil]
  | succ fuel ih =>
    intro cur stks hlen hbal htree
    have hcur_nonempty : stks cur ≠ [] := by
      intro hnil
      have hcur0 : cur = 0 := by
        by_contra hne
        have hb := hbal cur
        have hsum_nn : (0 : ℤ) ≤ ∑ s : Fin 5,
            ((if decEvenChart s = cur then ((stks s).count false : ℤ) else 0) +
             (if decOddChart s = cur then ((stks s).count true : ℤ) else 0)) :=
          Finset.sum_nonneg fun s _ => by positivity
        simp only [hnil, List.length_nil, Nat.cast_zero, zero_add, if_neg hne, if_true] at hb
        linarith
      have hbal0 : ∀ u : Fin 5,
          ((stks u).length : ℤ) =
            ∑ s : Fin 5,
              ((if decEvenChart s = u then ((stks s).count false : ℤ) else 0) +
               (if decOddChart s = u then ((stks s).count true : ℤ) else 0)) := by
        intro u
        have hb := hbal u
        rw [hcur0] at hb
        linarith
      have hnil_of_in0 : ∀ (s : Fin 5) (hs : s ≠ 0) (u : Fin 5),
          stks u = [] → decStepChart s (decTreeBit s) = u → stks s = [] := by
        intro s hs u hu hstep
        by_contra hsne
        have hlast := htree s hs hsne
        have hmem : decTreeBit s ∈ stks s := List.mem_of_getLast? hlast
        have hpos : 0 < (stks s).count (decTreeBit s) := List.count_pos_iff.mpr hmem
        have hbu := hbal0 u
        rw [hu, List.length_nil, Nat.cast_zero] at hbu
        have hle : ((stks s).count (decTreeBit s) : ℤ) ≤
            (if decEvenChart s = u then ((stks s).count false : ℤ) else 0) +
            (if decOddChart s = u then ((stks s).count true : ℤ) else 0) := by
          cases htb : decTreeBit s with
          | false =>
            rw [htb] at hstep
            have hev : decEvenChart s = u := by simpa [decStepChart] using hstep
            simp only [hev, ↓reduceIte]
            have hnn : (0 : ℤ) ≤ if decOddChart s = u then ((stks s).count true : ℤ) else 0 := by
              split_ifs <;> positivity
            linarith
          | true =>
            rw [htb] at hstep
            have hod : decOddChart s = u := by simpa [decStepChart] using hstep
            simp only [hod, ↓reduceIte]
            have hnn : (0 : ℤ) ≤ if decEvenChart s = u then ((stks s).count false : ℤ) else 0 := by
              split_ifs <;> positivity
            linarith
        have hterm_le :
            (if decEvenChart s = u then ((stks s).count false : ℤ) else 0) +
            (if decOddChart s = u then ((stks s).count true : ℤ) else 0) ≤
            ∑ s' : Fin 5,
              ((if decEvenChart s' = u then ((stks s').count false : ℤ) else 0) +
               (if decOddChart s' = u then ((stks s').count true : ℤ) else 0)) :=
          Finset.single_le_sum
            (f := fun s' : Fin 5 =>
              (if decEvenChart s' = u then ((stks s').count false : ℤ) else 0) +
              (if decOddChart s' = u then ((stks s').count true : ℤ) else 0))
            (fun s' _ => by split_ifs <;> positivity) (Finset.mem_univ s)
        have hposZ : (0 : ℤ) < ((stks s).count (decTreeBit s) : ℤ) := by exact_mod_cast hpos
        linarith
      have h0 : stks 0 = [] := hcur0 ▸ hnil
      have h3 : stks 3 = [] := hnil_of_in0 3 (by decide) 0 h0 (by decide)
      have h1 : stks 1 = [] := hnil_of_in0 1 (by decide) 3 h3 (by decide)
      have h2 : stks 2 = [] := hnil_of_in0 2 (by decide) 1 h1 (by decide)
      have h4 : stks 4 = [] := hnil_of_in0 4 (by decide) 2 h2 (by decide)
      have hall : ∀ s : Fin 5, stks s = [] := by
        intro s; fin_cases s <;> assumption
      have hzero : ∑ s : Fin 5, (stks s).length = 0 :=
        Finset.sum_eq_zero fun s _ => by rw [hall s]; rfl
      omega
    cases hst : stks cur with
    | nil => exact absurd hst hcur_nonempty
    | cons b rest =>
      let cur' : Fin 5 := decStepChart cur b
      let stks' : Fin 5 → List Bool := Function.update stks cur rest
      have hlen' : ∑ s : Fin 5, (stks' s).length = fuel := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun s : Fin 5 => (stks s).length)
          (Finset.mem_univ cur)
        have hsplit' := Finset.add_sum_erase Finset.univ (fun s : Fin 5 => (stks' s).length)
          (Finset.mem_univ cur)
        have herase : ∑ s ∈ Finset.univ.erase cur, (stks' s).length =
            ∑ s ∈ Finset.univ.erase cur, (stks s).length :=
          Finset.sum_congr rfl fun s hs => by
            dsimp only [stks']
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
        have hcur_eq : (stks' cur).length = rest.length := by
          dsimp only [stks']; rw [Function.update_self]
        rw [hst, List.length_cons] at hsplit
        rw [herase, hcur_eq] at hsplit'
        omega
      have hbal' : ∀ u : Fin 5,
          ((stks' u).length : ℤ) + (if u = 0 then 1 else 0) =
            (∑ s : Fin 5,
              ((if decEvenChart s = u then ((stks' s).count false : ℤ) else 0) +
               (if decOddChart s = u then ((stks' s).count true : ℤ) else 0))) +
            (if u = cur' then 1 else 0) := by
        intro u
        have hbu := hbal u
        have hdiff_len : ((stks' u).length : ℤ) =
            ((stks u).length : ℤ) - (if u = cur then 1 else 0) := by
          by_cases huc : u = cur
          · subst huc
            dsimp only [stks']
            rw [Function.update_self, hst, List.length_cons, if_pos rfl]
            push_cast; ring
          · dsimp only [stks']
            rw [Function.update_of_ne huc, if_neg huc, sub_zero]
        have hdiff_sum :
            (∑ s : Fin 5,
              ((if decEvenChart s = u then ((stks' s).count false : ℤ) else 0) +
               (if decOddChart s = u then ((stks' s).count true : ℤ) else 0))) =
            (∑ s : Fin 5,
              ((if decEvenChart s = u then ((stks s).count false : ℤ) else 0) +
               (if decOddChart s = u then ((stks s).count true : ℤ) else 0))) -
            (if u = cur' then 1 else 0) := by
          have hs1 := Finset.add_sum_erase Finset.univ
            (fun s : Fin 5 =>
              (if decEvenChart s = u then ((stks' s).count false : ℤ) else 0) +
              (if decOddChart s = u then ((stks' s).count true : ℤ) else 0))
            (Finset.mem_univ cur)
          have hs2 := Finset.add_sum_erase Finset.univ
            (fun s : Fin 5 =>
              (if decEvenChart s = u then ((stks s).count false : ℤ) else 0) +
              (if decOddChart s = u then ((stks s).count true : ℤ) else 0))
            (Finset.mem_univ cur)
          have her :
              ∑ s ∈ Finset.univ.erase cur,
                ((if decEvenChart s = u then ((stks' s).count false : ℤ) else 0) +
                 (if decOddChart s = u then ((stks' s).count true : ℤ) else 0)) =
              ∑ s ∈ Finset.univ.erase cur,
                ((if decEvenChart s = u then ((stks s).count false : ℤ) else 0) +
                 (if decOddChart s = u then ((stks s).count true : ℤ) else 0)) :=
            Finset.sum_congr rfl fun s hs => by
              dsimp only [stks']
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hs)]
          have hcur_term :
              ((if decEvenChart cur = u then ((stks' cur).count false : ℤ) else 0) +
               (if decOddChart cur = u then ((stks' cur).count true : ℤ) else 0)) =
              ((if decEvenChart cur = u then ((stks cur).count false : ℤ) else 0) +
               (if decOddChart cur = u then ((stks cur).count true : ℤ) else 0)) -
              (if u = cur' then 1 else 0) := by
            dsimp only [stks', cur', decStepChart]
            rw [Function.update_self, hst]
            cases b with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte, List.count_cons_self,
                List.count_cons_of_ne (by decide : false ≠ true)]
              by_cases he : decEvenChart cur = u
              · subst he
                simp only [show (decEvenChart cur = decEvenChart cur) ↔ True from iff_true_intro rfl,
                  ↓reduceIte]
                push_cast; ring
              · simp only [he, Ne.symm he, ↓reduceIte]; ring
            | true =>
              simp only [↓reduceIte, List.count_cons_self,
                List.count_cons_of_ne (by decide : true ≠ false)]
              by_cases ho : decOddChart cur = u
              · subst ho
                simp only [show (decOddChart cur = decOddChart cur) ↔ True from iff_true_intro rfl,
                  ↓reduceIte]
                push_cast; ring
              · simp only [ho, Ne.symm ho, ↓reduceIte]; ring
          linarith
        linarith
      have htree' : ∀ s : Fin 5, s ≠ 0 → stks' s ≠ [] →
          (stks' s).getLast? = some (decTreeBit s) := by
        intro s hs hne'
        by_cases hsc : s = cur
        · subst hsc
          dsimp only [stks'] at hne' ⊢
          rw [Function.update_self] at hne' ⊢
          have hlast := htree s hs (by rw [hst]; simp)
          cases hrest : rest with
          | nil => exact absurd hrest hne'
          | cons b2 rest2 =>
            rw [hst, hrest] at hlast
            simpa [List.getLast?_cons_cons] using hlast
        · dsimp only [stks'] at hne' ⊢
          rw [Function.update_of_ne hsc] at hne' ⊢
          exact htree s hs hne'
      obtain ⟨ih_len, ih_end, ih_cnt⟩ := ih cur' stks' hlen' hbal' htree'
      have hwalk : decEulerWalk (fuel + 1) cur stks =
          b :: decEulerWalk fuel cur' stks' := by
        simp [decEulerWalk, hst, cur', stks']
      rw [hwalk]
      refine ⟨by simp [ih_len], by simpa [decWalkEnd, cur'] using ih_end, fun u b' => ?_⟩
      change (if cur = u ∧ b = b' then 1 else 0) +
          decWalkEdgeCount cur' u b' (decEulerWalk fuel cur' stks') =
        List.count b' (stks u)
      rw [ih_cnt u b']
      by_cases huc : cur = u
      · subst huc
        dsimp only [stks']
        rw [Function.update_self, hst]
        by_cases hbb : b = b'
        · subst hbb
          simp [List.count_cons_self, Nat.add_comm]
        · simp [hbb, List.count_cons_of_ne (Ne.symm hbb)]
      · dsimp only [stks']
        simp only [huc, false_and, ↓reduceIte, zero_add,
          Function.update_of_ne (Ne.symm huc)]

private theorem decEulerWalk_inj (fuel : ℕ) :
    ∀ (cur : Fin 5) (s₁ s₂ : Fin 5 → List Bool),
      (∑ u : Fin 5, (s₁ u).length) = fuel →
      (∑ u : Fin 5, (s₂ u).length) = fuel →
      (decEulerWalk fuel cur s₁).length = fuel →
      (decEulerWalk fuel cur s₂).length = fuel →
      decEulerWalk fuel cur s₁ = decEulerWalk fuel cur s₂ →
      s₁ = s₂ := by
  induction fuel with
  | zero =>
    intro _ s₁ s₂ h1 h2 _ _ _
    funext u
    have e1 := List.eq_nil_of_length_eq_zero ((Finset.sum_eq_zero_iff.mp h1) u (Finset.mem_univ u))
    have e2 := List.eq_nil_of_length_eq_zero ((Finset.sum_eq_zero_iff.mp h2) u (Finset.mem_univ u))
    rw [e1, e2]
  | succ fuel ih =>
    intro cur s₁ s₂ h1 h2 hl1 hl2 heq
    cases hs1 : s₁ cur with
    | nil => simp [decEulerWalk, hs1] at hl1
    | cons b₁ r₁ =>
      cases hs2 : s₂ cur with
      | nil => simp [decEulerWalk, hs2] at hl2
      | cons b₂ r₂ =>
        simp only [decEulerWalk, hs1, hs2] at hl1 hl2 heq
        injection heq with hb htail
        subst hb
        have hlen1' : ∑ u : Fin 5, (Function.update s₁ cur r₁ u).length = fuel := by
          have ha := Finset.add_sum_erase Finset.univ (fun u => (s₁ u).length) (Finset.mem_univ cur)
          have hb := Finset.add_sum_erase Finset.univ
            (fun u => (Function.update s₁ cur r₁ u).length) (Finset.mem_univ cur)
          have her : ∑ u ∈ Finset.univ.erase cur, (Function.update s₁ cur r₁ u).length =
              ∑ u ∈ Finset.univ.erase cur, (s₁ u).length :=
            Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
          rw [hs1, List.length_cons] at ha
          rw [Function.update_self, her] at hb
          omega
        have hlen2' : ∑ u : Fin 5, (Function.update s₂ cur r₂ u).length = fuel := by
          have ha := Finset.add_sum_erase Finset.univ (fun u => (s₂ u).length) (Finset.mem_univ cur)
          have hb := Finset.add_sum_erase Finset.univ
            (fun u => (Function.update s₂ cur r₂ u).length) (Finset.mem_univ cur)
          have her : ∑ u ∈ Finset.univ.erase cur, (Function.update s₂ cur r₂ u).length =
              ∑ u ∈ Finset.univ.erase cur, (s₂ u).length :=
            Finset.sum_congr rfl fun u hu => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hu)]
          rw [hs2, List.length_cons] at ha
          rw [Function.update_self, her] at hb
          omega
        have hupd := ih (decStepChart cur b₁) (Function.update s₁ cur r₁) (Function.update s₂ cur r₂)
          hlen1' hlen2' (by simpa using hl1) (by simpa using hl2) htail
        funext u
        by_cases huc : u = cur
        · subst huc
          have hr : r₁ = r₂ := by
            have := congrFun hupd u
            simpa [Function.update_self] using this
          rw [hs1, hs2, hr]
        · have := congrFun hupd u
          simpa [Function.update_of_ne huc] using this

private theorem list_ofFn_count_true {len : ℕ} (S : Finset (Fin len)) :
    (List.ofFn (fun i : Fin len => decide (i ∈ S))).count true = S.card ∧
    (List.ofFn (fun i : Fin len => decide (i ∈ S))).count false = len - S.card := by
  have hlen : (List.ofFn (fun i : Fin len => decide (i ∈ S))).length = len := List.length_ofFn
  have hsum : (List.ofFn (fun i : Fin len => decide (i ∈ S))).count true +
      (List.ofFn (fun i : Fin len => decide (i ∈ S))).count false = len := by
    have hgen : ∀ l : List Bool, l.count true + l.count false = l.length := by
      intro l
      induction l with
      | nil => rfl
      | cons b bs ih => cases b <;> simp [ih] <;> omega
    rw [hgen, hlen]
  have htrue : (List.ofFn (fun i : Fin len => decide (i ∈ S))).count true = S.card := by
    rw [List.count_eq_countP]
    have hgen : ∀ (n : ℕ) (f : Fin n → Bool),
        (List.ofFn f).countP (· == true) = (Finset.univ.filter (fun i : Fin n => f i = true)).card := by
      intro n
      induction n with
      | zero => intro f; simp
      | succ n ih =>
        intro f
        rw [List.ofFn_succ, List.countP_cons, ih]
        have hsplit : Finset.univ.filter (fun i : Fin (n + 1) => f i = true) =
            (if f 0 = true then {(0 : Fin (n + 1))} else ∅) ∪
            (Finset.univ.filter (fun i : Fin n => f i.succ = true)).map
              ⟨Fin.succ, Fin.succ_injective n⟩ := by
          ext i
          cases i using Fin.cases with
          | zero =>
            by_cases h0 : f 0 = true <;> simp [h0]
          | succ j =>
            by_cases h0 : f 0 = true <;> simp [h0]
        have hdisj : Disjoint (if f 0 = true then {(0 : Fin (n + 1))} else ∅)
            ((Finset.univ.filter (fun i : Fin n => f i.succ = true)).map
              ⟨Fin.succ, Fin.succ_injective n⟩) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          by_cases h0 : f 0 = true
          · rw [if_pos h0, Finset.mem_singleton] at hx1
            subst hx1
            simp at hx2
          · rw [if_neg h0] at hx1; simp at hx1
        rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_map]
        cases h0 : f 0 <;> simp [Nat.add_comm]
    rw [hgen len (fun i => decide (i ∈ S))]
    congr 1
    ext i
    simp
  exact ⟨htrue, by omega⟩

private theorem list_ofFn_count_false_neg {len : ℕ} (S : Finset (Fin len)) :
    (List.ofFn (fun i : Fin len => !(decide (i ∈ S)))).count false = S.card ∧
    (List.ofFn (fun i : Fin len => !(decide (i ∈ S)))).count true = len - S.card := by
  have hc := list_ofFn_count_true (Finset.univ \ S)
  have hfun : (fun i : Fin len => !(decide (i ∈ S))) =
      (fun i : Fin len => decide (i ∈ Finset.univ \ S)) := by
    funext i
    by_cases hi : i ∈ S <;> simp [hi]
  rw [hfun]
  have hcard : (Finset.univ \ S).card = len - S.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  have hle : S.card ≤ len := by
    simpa [Fintype.card_fin] using Finset.card_le_univ S
  rw [hcard] at hc
  exact ⟨by omega, by omega⟩

/-- **Classical Rotation and 5-Chart Directed Last-Exit Eulerian Walk Lower Bounds
(Paper 4, Theorem 14(a)):**
1. *Classical rotation lower bound:* For every `n > 0`, `k : ℕ`, and step-weight function
   `u : Bool → ℝ` with nonnegative total surplus `k · u(true) + (n - k) · u(false) ≥ 0`, at least
   `C(n, k) / n` length-`n` Boolean words with `k` ones have nonnegative prefix sums throughout.
2. *Decimal 5-chart Eulerian walk lower bound:* For every balanced edge-multiplicity vector
   `(e0, e1)` on the 5-chart decimal chain putting at least one unit on each spanning in-tree edge
   `4 → 2 → 1 → 3 → 0`, the number of closed Eulerian walks from chart `0` of length
   `∑_s (e0 s + e1 s)` realizing exact edge counts `(e0, e1)` is at least
   `C(e0 0 + e1 0, e0 0) · ∏_{s ≠ 0} C(e0 s + e1 s - 1, non-tree count at s)`. -/
theorem decimal_eulerian_walk_count_lower_bound :
    (∀ (n k : ℕ) (hn : 0 < n) (u : Bool → ℝ),
      0 ≤ (k : ℝ) * u true + ((n - k : ℕ) : ℝ) * u false →
      Nat.choose n k ≤ n *
        {w : Fin n → Bool | (Finset.univ.filter (fun i => w i = true)).card = k ∧
          ∀ m ≤ n, 0 ≤ ∑ j ∈ Finset.range m,
            u (w ⟨j % n, Nat.mod_lt _ hn⟩)}.ncard) ∧
    (∀ (e0 e1 : Fin 5 → ℕ),
      (∀ u : Fin 5,
        e0 u + e1 u =
          ∑ s : Fin 5, ((if decEvenChart s = u then e0 s else 0) +
            (if decOddChart s = u then e1 s else 0))) →
      (∀ s : Fin 5, s ≠ 0 → if decTreeBit s then 1 ≤ e1 s else 1 ≤ e0 s) →
      Nat.choose (e0 0 + e1 0) (e0 0) *
        (∏ s ∈ Finset.univ.erase (0 : Fin 5),
          Nat.choose (e0 s + e1 s - 1) (if decTreeBit s then e0 s else e1 s)) ≤
        {w : List Bool | w.length = ∑ s : Fin 5, (e0 s + e1 s) ∧
          decWalkEnd 0 w = 0 ∧
          ∀ u : Fin 5, decWalkEdgeCount 0 u false w = e0 u ∧
            decWalkEdgeCount 0 u true w = e1 u}.ncard) := by
  classical
  constructor
  · intro n k hn u hsurp
    by_cases hkn : k ≤ n
    · let AllK : Finset (Fin n → Bool) :=
        Finset.univ.filter (fun w => (Finset.univ.filter (fun i => w i = true)).card = k)
      let Good : Finset (Fin n → Bool) :=
        Finset.univ.filter (fun w =>
          (Finset.univ.filter (fun i => w i = true)).card = k ∧
          ∀ m ≤ n, 0 ≤ ∑ j ∈ Finset.range m, u (w ⟨j % n, Nat.mod_lt _ hn⟩))
      let rot : Fin n → (Fin n → Bool) → (Fin n → Bool) := fun r w i =>
        w ⟨(r.val + i.val) % n, Nat.mod_lt _ hn⟩
      have hAllK_card : AllK.card = Nat.choose n k := by
        let φ : Finset (Fin n) → (Fin n → Bool) := fun S i => decide (i ∈ S)
        have himg : AllK = ((Finset.univ : Finset (Fin n)).powersetCard k).image φ := by
          ext w
          simp only [AllK, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_powersetCard, Finset.subset_univ, true_and]
          constructor
          · intro hw
            refine ⟨Finset.univ.filter (fun i => w i = true), hw, ?_⟩
            funext i; dsimp [φ]; cases hwi : w i <;> simp [hwi]
          · rintro ⟨S, hScard, rfl⟩
            have : Finset.univ.filter (fun i : Fin n => φ S i = true) = S := by
              ext i; simp [φ]
            rw [this]; exact hScard
        have hinj : Function.Injective φ := by
          intro S₁ S₂ h
          ext i
          have hi := congrFun h i
          simpa [φ] using hi
        rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_powersetCard,
          Finset.card_univ, Fintype.card_fin]
      have hrot_card : ∀ (r : Fin n) (w : Fin n → Bool),
          (Finset.univ.filter (fun i => rot r w i = true)).card =
          (Finset.univ.filter (fun i => w i = true)).card := by
        intro r w
        let e : Fin n ≃ Fin n :=
          { toFun := fun i => ⟨(r.val + i.val) % n, Nat.mod_lt _ hn⟩
            invFun := fun i => ⟨(n - r.val + i.val) % n, Nat.mod_lt _ hn⟩
            left_inv := fun i => Fin.ext (by
              dsimp only
              have hr : r.val < n := r.isLt
              have hi : i.val < n := i.isLt
              have hmod : (n - r.val + (r.val + i.val) % n) % n = (n - r.val + (r.val + i.val)) % n := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [hmod, show n - r.val + (r.val + i.val) = n + i.val by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt hi])
            right_inv := fun i => Fin.ext (by
              dsimp only
              have hr : r.val < n := r.isLt
              have hi : i.val < n := i.isLt
              have hmod : (r.val + (n - r.val + i.val) % n) % n = (r.val + (n - r.val + i.val)) % n := by
                rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
              rw [hmod, show r.val + (n - r.val + i.val) = n + i.val by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt hi]) }
        refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_filter] at hi ⊢
          exact ⟨Finset.mem_univ _, hi.2⟩
        · intro _ _ _ _ h; exact e.injective h
        · intro j hj
          rw [Finset.mem_filter] at hj
          refine ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply j⟩
          change w (e (e.symm j)) = true
          rw [e.apply_symm_apply]; exact hj.2
      have hsub : AllK ⊆ ((Finset.univ : Finset (Fin n)) ×ˢ Good).image (fun p => rot p.1 p.2) := by
        intro w hw
        have hwk : (Finset.univ.filter (fun i => w i = true)).card = k :=
          (Finset.mem_filter.mp hw).2
        have hsum_w : 0 ≤ ∑ i : Fin n, u (w i) := by
          have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
            (fun i => w i = true) (fun i => u (w i))).symm
          have ht : ∑ i ∈ Finset.univ.filter (fun i => w i = true), u (w i) =
              (k : ℝ) * u true := by
            have hc : ∀ i ∈ Finset.univ.filter (fun i => w i = true), u (w i) = u true :=
              fun i hi => by rw [(Finset.mem_filter.mp hi).2]
            rw [Finset.sum_congr rfl hc, Finset.sum_const, hwk, nsmul_eq_mul]
          have hf_card : (Finset.univ.filter (fun i => ¬ w i = true)).card = n - k := by
            have hadd := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
              (fun i => w i = true) (fun _ => (1 : ℕ))
            simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ,
              Fintype.card_fin, hwk] at hadd
            omega
          have hf : ∑ i ∈ Finset.univ.filter (fun i => ¬ w i = true), u (w i) =
              ((n - k : ℕ) : ℝ) * u false := by
            have hc : ∀ i ∈ Finset.univ.filter (fun i => ¬ w i = true), u (w i) = u false := by
              intro i hi
              have hne := (Finset.mem_filter.mp hi).2
              cases hwi : w i with
              | false => rfl
              | true => exact absurd hwi hne
            rw [Finset.sum_congr rfl hc, Finset.sum_const, hf_card, nsmul_eq_mul]
          rw [hsplit, ht, hf]
          exact hsurp
        obtain ⟨r, hr⟩ := cyclic_nonneg_prefix_rotation hn (fun i => u (w i)) hsum_w
        let g : Fin n → Bool := rot r w
        have hg : g ∈ Good := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, by rw [hrot_card r w, hwk], fun m hm => ?_⟩
          have hrm := hr m hm
          refine le_trans hrm (le_of_eq ?_)
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [g, rot]
          congr 2
          ext
          dsimp only
          simp [Nat.add_mod]
        let r' : Fin n := ⟨(n - r.val) % n, Nat.mod_lt _ hn⟩
        rw [Finset.mem_image]
        refine ⟨(r', g), Finset.mem_product.mpr ⟨Finset.mem_univ _, hg⟩, ?_⟩
        funext i
        dsimp only [rot, g, r']
        congr 1
        ext
        dsimp only
        have hrlt : r.val < n := r.isLt
        have hilt : i.val < n := i.isLt
        have h1 : (r.val + ((n - r.val) % n + i.val) % n) % n =
            (r.val + (n - r.val + i.val)) % n := by
          rw [Nat.add_mod r.val, Nat.mod_mod, ← Nat.add_mod,
            Nat.add_mod (r.val) ((n - r.val) % n + i.val)]
          have h2 : ((n - r.val) % n + i.val) % n = (n - r.val + i.val) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h2, ← Nat.add_mod]
        rw [h1, show r.val + (n - r.val + i.val) = n + i.val by omega,
          Nat.add_mod_left, Nat.mod_eq_of_lt hilt]
      have hcard_le : Nat.choose n k ≤ n * Good.card := by
        calc Nat.choose n k = AllK.card := hAllK_card.symm
          _ ≤ (((Finset.univ : Finset (Fin n)) ×ˢ Good).image (fun p => rot p.1 p.2)).card :=
              Finset.card_le_card hsub
          _ ≤ ((Finset.univ : Finset (Fin n)) ×ˢ Good).card := Finset.card_image_le
          _ = n * Good.card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      have hset_eq : (Good : Set (Fin n → Bool)) =
          {w : Fin n → Bool | (Finset.univ.filter (fun i => w i = true)).card = k ∧
            ∀ m ≤ n, 0 ≤ ∑ j ∈ Finset.range m, u (w ⟨j % n, Nat.mod_lt _ hn⟩)} := by
        ext w; simp [Good]
      rw [← hset_eq, Set.ncard_coe_finset]
      exact hcard_le
    · rw [Nat.choose_eq_zero_of_lt (by omega)]
      exact Nat.zero_le _
  · intro e0 e1 hbal htree_pos
    let total : ℕ := ∑ s : Fin 5, (e0 s + e1 s)
    let stackChoices : Fin 5 → Finset (List Bool) := fun s =>
      if s = 0 then
        ((Finset.univ : Finset (Fin (e0 0 + e1 0))).powersetCard (e1 0)).image
          (fun S => List.ofFn (fun i : Fin (e0 0 + e1 0) => decide (i ∈ S)))
      else if decTreeBit s then
        ((Finset.univ : Finset (Fin (e0 s + e1 s - 1))).powersetCard (e0 s)).image
          (fun S => List.ofFn (fun i : Fin (e0 s + e1 s - 1) => !(decide (i ∈ S))) ++ [true])
      else
        ((Finset.univ : Finset (Fin (e0 s + e1 s - 1))).powersetCard (e1 s)).image
          (fun S => List.ofFn (fun i : Fin (e0 s + e1 s - 1) => decide (i ∈ S)) ++ [false])
    have hcard_0 : (stackChoices 0).card = Nat.choose (e0 0 + e1 0) (e0 0) := by
      dsimp only [stackChoices]
      rw [if_pos rfl]
      have hinj : Function.Injective (fun S : Finset (Fin (e0 0 + e1 0)) =>
          List.ofFn (fun i : Fin (e0 0 + e1 0) => decide (i ∈ S))) := by
        intro S₁ S₂ h
        ext i
        have hi := congrArg (fun l => l[i.val]?) h
        simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq, decide_eq_decide] at hi
        exact hi
      rw [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard, Finset.card_univ,
        Fintype.card_fin]
      have hsym := Nat.choose_symm (Nat.le_add_right (e0 0) (e1 0))
      simpa [Nat.add_sub_cancel_left] using hsym
    have hcard_ne : ∀ s : Fin 5, s ≠ 0 →
        (stackChoices s).card =
          Nat.choose (e0 s + e1 s - 1) (if decTreeBit s then e0 s else e1 s) := by
      intro s hs
      dsimp only [stackChoices]
      simp only [hs, ↓reduceIte]
      cases htb : decTreeBit s with
      | true =>
        simp only [↓reduceIte]
        have hinj : Function.Injective (fun S : Finset (Fin (e0 s + e1 s - 1)) =>
            List.ofFn (fun i : Fin (e0 s + e1 s - 1) => !(decide (i ∈ S))) ++ [true]) := by
          intro S₁ S₂ h
          have h1 := List.append_cancel_right h
          ext i
          have hi := congrArg (fun l => l[i.val]?) h1
          simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
          by_cases h1i : i ∈ S₁ <;> by_cases h2i : i ∈ S₂ <;> simp_all
        simp [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hinj : Function.Injective (fun S : Finset (Fin (e0 s + e1 s - 1)) =>
            List.ofFn (fun i : Fin (e0 s + e1 s - 1) => decide (i ∈ S)) ++ [false]) := by
          intro S₁ S₂ h
          have h1 := List.append_cancel_right h
          ext i
          have hi := congrArg (fun l => l[i.val]?) h1
          simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq, decide_eq_decide] at hi
          exact hi
        simp [Finset.card_image_of_injective _ hinj, Finset.card_powersetCard]
    let GoodStacks : Finset (Fin 5 → List Bool) := Fintype.piFinset stackChoices
    have hGS_card : GoodStacks.card =
        Nat.choose (e0 0 + e1 0) (e0 0) *
          ∏ s ∈ Finset.univ.erase (0 : Fin 5),
            Nat.choose (e0 s + e1 s - 1) (if decTreeBit s then e0 s else e1 s) := by
      dsimp only [GoodStacks]
      rw [Fintype.piFinset, Finset.card_map, Finset.card_pi]
      rw [← Finset.mul_prod_erase Finset.univ (fun s => (stackChoices s).card) (Finset.mem_univ 0)]
      rw [hcard_0]
      congr 1
      exact Finset.prod_congr rfl fun s hs => hcard_ne s (Finset.ne_of_mem_erase hs)
    have hGS_mem : ∀ stks ∈ GoodStacks,
        (∀ s : Fin 5, (stks s).length = e0 s + e1 s ∧
          (stks s).count false = e0 s ∧ (stks s).count true = e1 s) ∧
        (∀ s : Fin 5, s ≠ 0 → stks s ≠ [] → (stks s).getLast? = some (decTreeBit s)) := by
      intro stks hst
      have hall := Fintype.mem_piFinset.mp hst
      constructor
      · intro s
        have hs := hall s
        dsimp only [stackChoices] at hs
        by_cases hs0 : s = 0
        · subst hs0
          rw [if_pos rfl, Finset.mem_image] at hs
          obtain ⟨S, hS, hSeq⟩ := hs
          have hScard := (Finset.mem_powersetCard.mp hS).2
          rw [← hSeq]
          have hc := list_ofFn_count_true S
          refine ⟨by simp, by omega, by omega⟩
        · rw [if_neg hs0] at hs
          have htp := htree_pos s hs0
          cases htb : decTreeBit s with
          | true =>
            rw [htb, if_pos rfl] at htp
            rw [htb, if_pos rfl, Finset.mem_image] at hs
            obtain ⟨S, hS, hSeq⟩ := hs
            have hScard := (Finset.mem_powersetCard.mp hS).2
            rw [← hSeq]
            have hc := list_ofFn_count_false_neg S
            refine ⟨by simp; omega, ?_, ?_⟩
            · have h0 : List.count false [true] = 0 := rfl
              rw [List.count_append, h0]; omega
            · have h1 : List.count true [true] = 1 := rfl
              rw [List.count_append, h1]; omega
          | false =>
            rw [htb, if_neg (by decide)] at htp
            rw [htb, if_neg (by decide), Finset.mem_image] at hs
            obtain ⟨S, hS, hSeq⟩ := hs
            have hScard := (Finset.mem_powersetCard.mp hS).2
            rw [← hSeq]
            have hc := list_ofFn_count_true S
            refine ⟨by simp; omega, ?_, ?_⟩
            · have h1 : List.count false [false] = 1 := rfl
              rw [List.count_append, h1]; omega
            · have h0 : List.count true [false] = 0 := rfl
              rw [List.count_append, h0]; omega
      · intro s hs _
        have hsm := hall s
        dsimp only [stackChoices] at hsm
        rw [if_neg hs] at hsm
        cases htb : decTreeBit s with
        | true =>
          rw [htb, if_pos rfl, Finset.mem_image] at hsm
          obtain ⟨S, _, hSeq⟩ := hsm
          rw [← hSeq, List.getLast?_append_of_ne_nil _ (by simp)]
          rfl
        | false =>
          rw [htb, if_neg (by decide), Finset.mem_image] at hsm
          obtain ⟨S, _, hSeq⟩ := hsm
          rw [← hSeq, List.getLast?_append_of_ne_nil _ (by simp)]
          rfl
    let Target : Set (List Bool) :=
      {w : List Bool | w.length = total ∧ decWalkEnd 0 w = 0 ∧
        ∀ u : Fin 5, decWalkEdgeCount 0 u false w = e0 u ∧ decWalkEdgeCount 0 u true w = e1 u}
    have hTarget_fin : Target.Finite := by
      let Box : Finset (List Bool) :=
        (Finset.univ : Finset (Fin total → Bool)).image List.ofFn
      refine Box.finite_toSet.subset ?_
      intro w hw
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨fun i : Fin total => w.get (i.cast hw.1.symm), Finset.mem_univ _, ?_⟩
      refine List.ext_getElem (by simp [hw.1]) fun i hi1 hi2 => by simp
    have hmap_mem : ∀ stks ∈ GoodStacks, decEulerWalk total 0 stks ∈ Target := by
      intro stks hst
      obtain ⟨hcnts, htr⟩ := hGS_mem stks hst
      have hlen_eq : ∑ s : Fin 5, (stks s).length = total :=
        Finset.sum_congr rfl fun s _ => (hcnts s).1
      have hbalZ : ∀ u : Fin 5,
          ((stks u).length : ℤ) + (if u = 0 then 1 else 0) =
            (∑ s : Fin 5,
              ((if decEvenChart s = u then ((stks s).count false : ℤ) else 0) +
               (if decOddChart s = u then ((stks s).count true : ℤ) else 0))) +
            (if u = 0 then 1 else 0) := by
        intro u
        have hbu : ((e0 u + e1 u : ℕ) : ℤ) =
            ((∑ s : Fin 5, ((if decEvenChart s = u then e0 s else 0) +
              (if decOddChart s = u then e1 s else 0)) : ℕ) : ℤ) := by exact_mod_cast hbal u
        rw [Nat.cast_sum] at hbu
        have hsum_eq :
            (∑ s : Fin 5,
              ((if decEvenChart s = u then ((stks s).count false : ℤ) else 0) +
               (if decOddChart s = u then ((stks s).count true : ℤ) else 0))) =
            ∑ s : Fin 5, (((if decEvenChart s = u then e0 s else 0) +
              (if decOddChart s = u then e1 s else 0) : ℕ) : ℤ) := by
          refine Finset.sum_congr rfl fun s _ => ?_
          rw [(hcnts s).2.1, (hcnts s).2.2]
          split_ifs <;> push_cast <;> ring
        rw [(hcnts u).1, hsum_eq, ← hbu]
      obtain ⟨hl, hend, hedg⟩ := decEulerWalk_props total 0 stks hlen_eq hbalZ htr
      exact ⟨hl, hend, fun u => ⟨by rw [hedg u false, (hcnts u).2.1], by rw [hedg u true, (hcnts u).2.2]⟩⟩
    have hmap_inj : Set.InjOn (decEulerWalk total 0) (GoodStacks : Set (Fin 5 → List Bool)) := by
      intro s₁ hs₁ s₂ hs₂ heq
      have hm1 := hmap_mem s₁ hs₁
      have hm2 := hmap_mem s₂ hs₂
      have hl1 : ∑ u : Fin 5, (s₁ u).length = total :=
        Finset.sum_congr rfl fun u _ => ((hGS_mem s₁ hs₁).1 u).1
      have hl2 : ∑ u : Fin 5, (s₂ u).length = total :=
        Finset.sum_congr rfl fun u _ => ((hGS_mem s₂ hs₂).1 u).1
      exact decEulerWalk_inj total 0 s₁ s₂ hl1 hl2 hm1.1 hm2.1 heq
    have hsub : (GoodStacks.image (decEulerWalk total 0) : Set (List Bool)) ⊆ Target := by
      intro w hw
      rw [Finset.mem_coe, Finset.mem_image] at hw
      obtain ⟨stks, hst, rfl⟩ := hw
      exact hmap_mem stks hst
    calc Nat.choose (e0 0 + e1 0) (e0 0) *
            ∏ s ∈ Finset.univ.erase (0 : Fin 5),
              Nat.choose (e0 s + e1 s - 1) (if decTreeBit s then e0 s else e1 s)
        = GoodStacks.card := hGS_card.symm
      _ = (GoodStacks.image (decEulerWalk total 0)).card :=
          (Finset.card_image_of_injOn hmap_inj).symm
      _ = (GoodStacks.image (decEulerWalk total 0) : Set (List Bool)).ncard :=
          (Set.ncard_coe_finset _).symm
      _ ≤ Target.ncard := Set.ncard_le_ncard hsub hTarget_fin

/-! ## Theorem 14(d) Complete `AF` Rewriting Semantics, Normalization, and Termination (Bounded SAT Reports Remain Outside Lean in `U5`) -/

private theorem afDecodeBody_ge_one (v : ℕ) (hv : 1 ≤ v) (body : List AFSym) :
    1 ≤ afDecodeBody v body := by
  induction body generalizing v with
  | nil => exact hv
  | cons s rest ih =>
    apply ih
    cases s <;> simp [afStepVal] <;> omega

private theorem afBinDigitsAux_eq_of_le (fuel : ℕ) :
    ∀ z : ℕ, z ≤ fuel → afBinDigitsAux fuel z = afBinDigitsAux z z := by
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
    intro z hz
    cases fuel with
    | zero =>
      have : z = 0 := by omega
      subst this; rfl
    | succ fuel' =>
      by_cases h1 : z ≤ 1
      · cases z with
        | zero => simp [afBinDigitsAux]
        | succ z =>
          have : z = 0 := by omega
          subst this; simp [afBinDigitsAux]
      · cases z with
        | zero => omega
        | succ z' =>
          simp only [afBinDigitsAux, h1, ↓reduceIte]
          congr 1
          rw [ih fuel' (by omega) ((z' + 1) / 2) (by omega)]
          exact (ih z' (by omega) ((z' + 1) / 2) (by omega)).symm

private theorem afBinDigits_unfold {z : ℕ} (hz : 2 ≤ z) :
    afBinDigits z = afBinDigits (z / 2) ++ [if z % 2 = 0 then .a else .b] := by
  obtain ⟨z', rfl⟩ : ∃ z', z = z' + 1 := ⟨z - 1, by omega⟩
  unfold afBinDigits
  simp only [afBinDigitsAux, show ¬ (z' + 1 ≤ 1) by omega, ↓reduceIte]
  rw [afBinDigitsAux_eq_of_le z' ((z' + 1) / 2) (by omega)]

private theorem afBinDigits_isBin (z : ℕ) : ∀ s ∈ afBinDigits z, afIsBin s = true := by
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    by_cases h1 : z ≤ 1
    · cases z with
      | zero => simp [afBinDigits, afBinDigitsAux]
      | succ z' =>
        have : z' = 0 := by omega
        subst this; simp [afBinDigits, afBinDigitsAux]
    · rw [afBinDigits_unfold (by omega)]
      intro s hs
      rw [List.mem_append, List.mem_singleton] at hs
      rcases hs with h | rfl
      · exact ih (z / 2) (by omega) s h
      · split_ifs <;> rfl

private theorem afDecodeBody_afBinDigits (z : ℕ) (hz : 1 ≤ z) :
    afDecodeBody 1 (afBinDigits z) = z := by
  induction z using Nat.strong_induction_on with
  | _ z ih =>
    by_cases h1 : z = 1
    · subst h1; rfl
    · rw [afBinDigits_unfold (by omega), afDecodeBody_append, ih (z / 2) (by omega) (by omega)]
      by_cases hev : z % 2 = 0
      · simp [hev, afDecodeBody, afStepVal]; omega
      · simp [hev, afDecodeBody, afStepVal]; omega

private theorem afBinDigits_unique (body : List AFSym) (hbin : ∀ s ∈ body, afIsBin s = true) :
    body = afBinDigits (afDecodeBody 1 body) := by
  induction body using List.reverseRecOn with
  | nil => rfl
  | append_singleton init s ih =>
    have hinit : ∀ x ∈ init, afIsBin x = true := fun x hx => hbin x (List.mem_append_left _ hx)
    have hs : afIsBin s = true := hbin s (List.mem_append_right _ (List.mem_singleton_self s))
    have hk : 1 ≤ afDecodeBody 1 init := afDecodeBody_ge_one 1 le_rfl init
    rw [afDecodeBody_append]
    cases s <;> simp [afIsBin] at hs
    · have hval : afDecodeBody (afDecodeBody 1 init) [.a] = 2 * afDecodeBody 1 init := rfl
      rw [hval, afBinDigits_unfold (by omega)]
      have hdiv : 2 * afDecodeBody 1 init / 2 = afDecodeBody 1 init := by omega
      have hmod : 2 * afDecodeBody 1 init % 2 = 0 := by omega
      rw [hdiv, if_pos hmod, ← ih hinit]
    · have hval : afDecodeBody (afDecodeBody 1 init) [.b] = 2 * afDecodeBody 1 init + 1 := rfl
      rw [hval, afBinDigits_unfold (by omega)]
      have hdiv : (2 * afDecodeBody 1 init + 1) / 2 = afDecodeBody 1 init := by omega
      have hmod : ¬ (2 * afDecodeBody 1 init + 1) % 2 = 0 := by omega
      rw [hdiv, if_neg hmod, ← ih hinit]

private theorem afIsBin_imp_isDigit {s : AFSym} (h : afIsBin s = true) : afIsDigit s = true := by
  cases s <;> simp [afIsBin, afIsDigit] at h ⊢

private theorem af_exists_first_tern (body : List AFSym)
    (hdig : ∀ s ∈ body, afIsDigit s = true) (htern : 0 < afCountTern body) :
    ∃ (pre : List AFSym) (t : AFSym) (suf : List AFSym),
      body = pre ++ t :: suf ∧ (∀ x ∈ pre, afIsBin x = true) ∧ afIsTern t = true := by
  induction body with
  | nil => simp [afCountTern] at htern
  | cons s rest ih =>
    have hs := hdig s (List.mem_cons_self)
    cases hst : afIsTern s with
    | true =>
      exact ⟨[], s, rest, rfl, fun _ hx => by simp at hx, hst⟩
    | false =>
      have hsb : afIsBin s = true := by cases s <;> simp [afIsDigit, afIsTern, afIsBin] at hs hst ⊢
      have hrest_tern : 0 < afCountTern rest := by simpa [afCountTern, hst] using htern
      obtain ⟨pre, t, suf, rfl, hpre, ht⟩ := ih (fun x hx => hdig x (List.mem_cons_of_mem _ hx)) hrest_tern
      refine ⟨s :: pre, t, suf, rfl, fun x hx => ?_, ht⟩
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hsb
      · exact hpre x hx

private theorem afCountBin_append (l₁ l₂ : List AFSym) :
    afCountBin (l₁ ++ l₂) = afCountBin l₁ + afCountBin l₂ := by
  induction l₁ with
  | nil => simp [afCountBin]
  | cons x xs ih => simp [afCountBin, ih]; omega

private theorem af_s1_normalizes_aux :
    ∀ (nt inv : ℕ) (body : List AFSym),
      (∀ s ∈ body, afIsDigit s = true) →
      afCountTern body = nt →
      afBinTernInversions body = inv →
      Relation.ReflTransGen (afStepBy (afCarryRules ++ afLeadRules))
        (.c :: body ++ [.d]) (afBinWord (afDecodeBody 1 body)) := by
  intro nt
  induction nt using Nat.strong_induction_on with
  | _ nt ih_nt =>
    intro inv
    induction inv using Nat.strong_induction_on with
    | _ inv ih_inv =>
      intro body hdig hnt hinv
      by_cases h0 : nt = 0
      · have hbin : ∀ s ∈ body, afIsBin s = true := by
          intro s hs
          have hds := hdig s hs
          have hnottern : afIsTern s = false := by
            by_contra h
            have ht : afIsTern s = true := by cases h1 : afIsTern s <;> simp_all
            have hpos : 0 < afCountTern body := by
              clear hdig hnt hinv h0 hds h
              induction body with
              | nil => simp at hs
              | cons a l ih =>
                rw [List.mem_cons] at hs
                rcases hs with rfl | hs
                · simp [afCountTern, ht]
                · have := ih hs; simp [afCountTern]; omega
            omega
          cases s <;> simp [afIsDigit, afIsTern, afIsBin] at hds hnottern ⊢
        have huniq := afBinDigits_unique body hbin
        simpa [afBinWord, ← huniq] using Relation.ReflTransGen.refl
      · obtain ⟨pre, t, suf, rfl, hpre_bin, ht⟩ := af_exists_first_tern body hdig (by omega)
        cases pre using List.reverseRecOn with
        | nil =>
          -- Leading normalization rule (rules 10–12)
          have hlead : ∃ rhs : List AFSym,
              ([.c, t], .c :: rhs) ∈ afLeadRules ∧
              (∀ x ∈ rhs, afIsBin x = true) ∧
              afDecodeBody 1 (rhs ++ suf) = afDecodeBody 1 (t :: suf) ∧
              afCountTern (rhs ++ suf) < afCountTern (t :: suf) := by
            cases t <;> simp [afIsTern] at ht
            · exact ⟨[.b], by simp [afLeadRules], fun x hx => by simp at hx; subst hx; rfl,
                rfl, by simp [afCountTern, afIsTern]⟩
            · exact ⟨[.a, .a], by simp [afLeadRules],
                fun x hx => by simp at hx; subst hx; rfl,
                rfl, by simp [afCountTern, afIsTern]⟩
            · exact ⟨[.a, .b], by simp [afLeadRules],
                fun x hx => by simp at hx; rcases hx with rfl | rfl <;> rfl,
                rfl, by simp [afCountTern, afIsTern]⟩
          obtain ⟨rhs, hmem, hrhs_bin, hdec, hlt_nt⟩ := hlead
          have hstep : afStepBy (afCarryRules ++ afLeadRules)
              (.c :: ([] ++ t :: suf) ++ [.d]) (.c :: (rhs ++ suf) ++ [.d]) :=
            ⟨([.c, t], .c :: rhs), List.mem_append_right _ hmem, [], suf ++ [.d],
              by simp, by simp⟩
          have hdig' : ∀ x ∈ rhs ++ suf, afIsDigit x = true := by
            intro x hx
            rw [List.mem_append] at hx
            rcases hx with h | h
            · exact afIsBin_imp_isDigit (hrhs_bin x h)
            · exact hdig x (by simp [h])
          have hrest := ih_nt (afCountTern (rhs ++ suf)) (by simpa [← hnt] using hlt_nt)
            (afBinTernInversions (rhs ++ suf)) (rhs ++ suf) hdig' rfl rfl
          simpa [hdec] using Relation.ReflTransGen.head hstep hrest
        | append_singleton init b =>
          -- Carry rule (rules 4–9) on `[b, t]`
          have hb : afIsBin b = true := hpre_bin b (List.mem_append_right _ (List.mem_singleton_self b))
          have hcarry : ∃ t' b' : AFSym,
              ([b, t], [t', b']) ∈ afCarryRules ∧
              afIsTern t' = true ∧ afIsBin b' = true ∧
              ∀ v : ℕ, afDecodeBody v ([b, t] ++ suf) = afDecodeBody v ([t', b'] ++ suf) := by
            cases b <;> simp [afIsBin] at hb <;> cases t <;> simp [afIsTern] at ht
            · exact ⟨.e, .a, by simp [afCarryRules], rfl, rfl, fun v => by simp [afDecodeBody, afStepVal]; congr 1; ring⟩
            · exact ⟨.e, .b, by simp [afCarryRules], rfl, rfl, fun v => by simp [afDecodeBody, afStepVal]; congr 1; ring⟩
            · exact ⟨.f, .a, by simp [afCarryRules], rfl, rfl, fun v => by simp [afDecodeBody, afStepVal]; congr 1; ring⟩
            · exact ⟨.f, .b, by simp [afCarryRules], rfl, rfl, fun v => by simp [afDecodeBody, afStepVal]; congr 1; ring⟩
            · exact ⟨.g, .a, by simp [afCarryRules], rfl, rfl, fun v => by simp [afDecodeBody, afStepVal]; congr 1; ring⟩
            · exact ⟨.g, .b, by simp [afCarryRules], rfl, rfl, fun v => by simp [afDecodeBody, afStepVal]; congr 1; ring⟩
          obtain ⟨t', b', hmem, ht', hb', hdec_v⟩ := hcarry
          let body' : List AFSym := init ++ [t', b'] ++ suf
          have hstep : afStepBy (afCarryRules ++ afLeadRules)
              (.c :: ((init ++ [b]) ++ t :: suf) ++ [.d]) (.c :: body' ++ [.d]) :=
            ⟨([b, t], [t', b']), List.mem_append_left _ hmem, .c :: init, suf ++ [.d],
              by simp [List.append_assoc], by simp [body', List.append_assoc]⟩
          have hdig' : ∀ x ∈ body', afIsDigit x = true := by
            intro x hx
            simp only [body', List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with (h | rfl | rfl) | h
            · exact hdig x (by simp [h])
            · cases x <;> simp [afIsTern, afIsDigit] at ht' ⊢
            · exact afIsBin_imp_isDigit hb'
            · exact hdig x (by simp [h])
          have hdec : afDecodeBody 1 body' = afDecodeBody 1 ((init ++ [b]) ++ t :: suf) := by
            have h1 : (init ++ [b]) ++ t :: suf = init ++ ([b, t] ++ suf) := by simp [List.append_assoc]
            have h2 : body' = init ++ ([t', b'] ++ suf) := by simp [body', List.append_assoc]
            rw [h1, h2, afDecodeBody_append 1 init ([t', b'] ++ suf),
              afDecodeBody_append 1 init ([b, t] ++ suf), hdec_v]
          have hnt' : afCountTern body' = nt := by
            have h1 : (init ++ [b]) ++ t :: suf = init ++ [b, t] ++ suf := by simp [List.append_assoc]
            rw [← hnt, h1]
            simp only [body', afCountTern_append, afCountTern, ht, ht']
            have hnb : afIsTern b = false := by cases b <;> simp [afIsBin, afIsTern] at hb ⊢
            have hnb' : afIsTern b' = false := by cases b' <;> simp [afIsBin, afIsTern] at hb' ⊢
            simp [hnb, hnb']
          have hinv' : afBinTernInversions body' < inv := by
            have h1 : (init ++ [b]) ++ t :: suf = init ++ [b, t] ++ suf := by simp [List.append_assoc]
            rw [← hinv, h1]
            simp only [body', afBinTernInversions_append, afCountBin_append, afCountBin,
              afBinTernInversions, afCountTern, hb, ht, ht', hb']
            have hnb : afIsTern b = false := by cases b <;> simp [afIsBin, afIsTern] at hb ⊢
            have hnb' : afIsTern b' = false := by cases b' <;> simp [afIsBin, afIsTern] at hb' ⊢
            have hnt_b : afIsBin t = false := by cases t <;> simp [afIsTern, afIsBin] at ht ⊢
            have hnt'_b : afIsBin t' = false := by cases t' <;> simp [afIsTern, afIsBin] at ht' ⊢
            simp [hnb, hnb', hnt_b, hnt'_b]
          have hrest := ih_inv (afBinTernInversions body') hinv' body' hdig' hnt' rfl
          simpa [hdec] using Relation.ReflTransGen.head hstep hrest

private theorem af_no_d_suffix_nil :
    ∀ (pre l suf : List AFSym), (∀ s ∈ l, afIsDigit s = true) →
      l ++ [.d] = pre ++ (.d :: suf) → suf = [] := by
  intro pre
  induction pre with
  | nil =>
    intro l suf hdig heq
    cases l with
    | nil =>
      simp only [List.nil_append] at heq
      injection heq with _ htail
      exact htail.symm
    | cons a l' =>
      simp only [List.cons_append, List.nil_append] at heq
      injection heq with ha _
      have := hdig a List.mem_cons_self
      rw [ha] at this
      simp [afIsDigit] at this
  | cons x pre' ih =>
    intro l suf hdig heq
    cases l with
    | nil =>
      simp only [List.nil_append, List.cons_append] at heq
      injection heq with _ hnil
      have hlen := congrArg List.length hnil
      simp at hlen
    | cons a l' =>
      simp only [List.cons_append] at heq
      injection heq with _ htl
      exact ih l' suf (fun s hs => hdig s (List.mem_cons_of_mem _ hs)) htl

private theorem af_c_only_head {body pre rhs : List AFSym}
    (hdig : ∀ s ∈ body, afIsDigit s = true)
    (heq : .c :: body ++ [.d] = pre ++ (.c :: rhs)) : pre = [] := by
  cases pre with
  | nil => rfl
  | cons x pre' =>
    simp only [List.cons_append] at heq
    injection heq with _ htl
    have hmem : AFSym.c ∈ body ++ [.d] := by
      rw [htl]; exact List.mem_append_right _ List.mem_cons_self
    rw [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h | h
    · have := hdig .c h; simp [afIsDigit] at this
    · cases h

private theorem af_step_wellFormed {body₁ : List AFSym} (hdig₁ : ∀ s ∈ body₁, afIsDigit s = true)
    {w₂ : List AFSym} (hstep : afStepBy afAllRules (.c :: body₁ ++ [.d]) w₂) :
    ∃ body₂ : List AFSym, (∀ s ∈ body₂, afIsDigit s = true) ∧ w₂ = .c :: body₂ ++ [.d] ∧
      ((afDecodeBody 1 body₂ = afDecodeBody 1 body₁ ∧
        (afCountTern body₂ < afCountTern body₁ ∨
          (afCountTern body₂ = afCountTern body₁ ∧
            afBinTernInversions body₂ < afBinTernInversions body₁))) ∨
       afMap (afDecodeBody 1 body₁) = some (afDecodeBody 1 body₂)) := by
  obtain ⟨r, hr, pre, suf, h1, h2⟩ := hstep
  have hdec_body : ∀ (l : List AFSym),
      (∀ s ∈ l, afIsDigit s = true) →
      (∀ s ∈ l, s ≠ .c ∧ s ≠ .d) := by
    intro l hl s hs
    have hd := hl s hs
    cases s <;> simp [afIsDigit] at hd ⊢
  simp only [afAllRules, List.mem_append] at hr
  rcases hr with (hdyn | hcar) | hlead
  · -- Dynamic rules 1–3: `lhs ++ [.d] → rhs ++ [.d]`
    have hd_all : ∃ lhs rhs : List AFSym, r = (lhs ++ [.d], rhs ++ [.d]) ∧
        (∀ x ∈ lhs, afIsDigit x = true) ∧ (∀ x ∈ rhs, afIsDigit x = true) ∧
        (∀ k : ℕ, afMap (afDecodeBody k (lhs ++ [.d])) = some (afDecodeBody k (rhs ++ [.d]))) := by
      simp only [afDynRules, List.mem_cons, List.not_mem_nil, or_false] at hdyn
      rcases hdyn with rfl | rfl | rfl
      · exact ⟨[.a], [], rfl, fun x hx => by simp at hx; subst hx; rfl,
          fun _ hx => by simp at hx, fun k => (af_srs_faithful_and_s1_terminates.2.2.1 k).1⟩
      · exact ⟨[.b, .b, .b], [.g, .g], rfl,
          fun x hx => by simp at hx; subst hx; rfl,
          fun x hx => by simp at hx; subst hx; rfl,
          fun k => (af_srs_faithful_and_s1_terminates.2.2.1 k).2.1⟩
      · exact ⟨[.a, .a, .b, .b], [], rfl,
          fun x hx => by simp at hx; rcases hx with rfl | rfl <;> rfl,
          fun _ hx => by simp at hx,
          fun k => (af_srs_faithful_and_s1_terminates.2.2.1 k).2.2⟩
    obtain ⟨lhs, rhs, rfl, hlhs_dig, hrhs_dig, hmap⟩ := hd_all
    have hsuf_nil : suf = [] := by
      have h1' : (.c :: body₁) ++ [.d] = (pre ++ lhs) ++ (.d :: suf) := by
        simpa [List.append_assoc] using h1
      cases pre with
      | nil =>
        have hlen := congrArg List.head? h1
        cases lhs with
        | nil => simp at hlen
        | cons a la =>
          simp only [List.nil_append, List.cons_append, List.head?_cons, Option.some.injEq] at hlen
          have := hlhs_dig a List.mem_cons_self
          rw [← hlen] at this; simp [afIsDigit] at this
      | cons p pre' =>
        simp only [List.cons_append] at h1
        injection h1 with _ htl
        exact af_no_d_suffix_nil (pre' ++ lhs) body₁ suf hdig₁ (by simpa [List.append_assoc] using htl)
    subst hsuf_nil
    cases pre with
    | nil =>
      cases lhs with
      | nil => simp at h1
      | cons a la =>
        simp only [List.nil_append, List.cons_append] at h1
        injection h1 with ha _
        have := hlhs_dig a List.mem_cons_self
        rw [← ha] at this; simp [afIsDigit] at this
    | cons p pre' =>
      simp only [List.cons_append, List.append_nil] at h1 h2
      injection h1 with hp htl
      subst hp
      have hbody_eq : body₁ = pre' ++ lhs := by
        have htl' : body₁ ++ [.d] = (pre' ++ lhs) ++ [.d] := by simpa [List.append_assoc] using htl
        exact List.append_cancel_right htl'
      refine ⟨pre' ++ rhs, ?_, by simpa [List.append_assoc] using h2, Or.inr ?_⟩
      · intro x hx
        rw [List.mem_append] at hx
        rcases hx with h | h
        · exact hdig₁ x (by rw [hbody_eq]; exact List.mem_append_left _ h)
        · exact hrhs_dig x h
      · have hmk := hmap (afDecodeBody 1 pre')
        have h1d : afDecodeBody (afDecodeBody 1 pre') (lhs ++ [.d]) = afDecodeBody 1 body₁ := by
          rw [hbody_eq, afDecodeBody_append, afDecodeBody_append]; rfl
        have h2d : afDecodeBody (afDecodeBody 1 pre') (rhs ++ [.d]) = afDecodeBody 1 (pre' ++ rhs) := by
          rw [afDecodeBody_append, afDecodeBody_append]; rfl
        rwa [h1d, h2d] at hmk
  · -- Carry rules 4–9
    have hcar_dig : (∀ x ∈ r.1, afIsDigit x = true) ∧ (∀ x ∈ r.2, afIsDigit x = true) ∧
        r.1 ≠ [] := by
      simp only [afCarryRules, List.mem_cons, List.not_mem_nil, or_false] at hcar
      rcases hcar with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact ⟨fun x hx => by simp at hx; rcases hx with rfl | rfl <;> rfl,
          fun x hx => by simp at hx; rcases hx with rfl | rfl <;> rfl, by simp⟩
    cases pre with
    | nil =>
      cases hr1 : r.1 with
      | nil => exact absurd hr1 hcar_dig.2.2
      | cons a la =>
        rw [hr1] at h1
        simp only [List.nil_append, List.cons_append] at h1
        injection h1 with ha _
        have := hcar_dig.1 a (by rw [hr1]; exact List.mem_cons_self)
        rw [← ha] at this; simp [afIsDigit] at this
    | cons p pre' =>
      simp only [List.cons_append] at h1 h2
      injection h1 with hp htl
      subst hp
      cases suf using List.reverseRecOn with
      | nil =>
        have hlast := congrArg List.getLast? htl
        rw [List.getLast?_append_of_ne_nil _ (by simp)] at hlast
        simp only [List.append_nil, List.getLast?_singleton] at hlast
        have hd_mem : AFSym.d ∈ pre' ++ r.1 := List.mem_of_getLast? hlast.symm
        rw [List.mem_append] at hd_mem
        rcases hd_mem with h | h
        · have hpre_sub : ∀ x ∈ pre', x ∈ body₁ := by
            intro x hx
            have hmem2 : x ∈ body₁ ++ [.d] := by rw [htl]; simp [hx]
            rw [List.mem_append, List.mem_singleton] at hmem2
            rcases hmem2 with hb | rfl
            · exact hb
            · -- Check last element of `r.1` is `.d` directly!
              exfalso
              have hlast2 : (pre' ++ r.1).getLast? = r.1.getLast? :=
                List.getLast?_append_of_ne_nil _ hcar_dig.2.2
              rw [hlast2] at hlast
              have hdm := List.mem_of_getLast? hlast.symm
              have := hcar_dig.1 .d hdm; simp [afIsDigit] at this
          have := hdig₁ .d (hpre_sub .d h); simp [afIsDigit] at this
        · have := hcar_dig.1 .d h; simp [afIsDigit] at this
      | append_singleton suf' y =>
        have hlast := congrArg List.getLast? htl
        rw [List.getLast?_append_of_ne_nil _ (by simp)] at hlast
        have hlast_rhs : (pre' ++ r.1 ++ (suf' ++ [y])).getLast? = some y := by
          rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_append_of_ne_nil _ (by simp)]
          rfl
        rw [hlast_rhs] at hlast
        injection hlast with hy
        subst hy
        have hbody1 : body₁ = pre' ++ r.1 ++ suf' := by
          have htl' : body₁ ++ [.d] = (pre' ++ r.1 ++ suf') ++ [.d] := by
            simpa [List.append_assoc] using htl
          exact List.append_cancel_right htl'
        let body₂ : List AFSym := pre' ++ r.2 ++ suf'
        have hdig₂ : ∀ x ∈ body₂, afIsDigit x = true := by
          intro x hx
          simp only [body₂, List.mem_append] at hx
          rcases hx with (h | h) | h
          · exact hdig₁ x (by rw [hbody1]; simp [h])
          · exact hcar_dig.2.1 x h
          · exact hdig₁ x (by rw [hbody1]; simp [h])
        have hdec : afDecodeBody 1 body₂ = afDecodeBody 1 body₁ := by
          rw [hbody1]
          dsimp only [body₂]
          rw [List.append_assoc, List.append_assoc,
            afDecodeBody_append 1 pre' (r.2 ++ suf'),
            afDecodeBody_append 1 pre' (r.1 ++ suf')]
          exact (af_srs_faithful_and_s1_terminates.1 r hcar (afDecodeBody 1 pre') suf').symm
        have hmeas := af_srs_faithful_and_s1_terminates.2.2.2 r (List.mem_append_left _ hcar) pre' suf'
        rw [← hbody1] at hmeas
        refine ⟨body₂, hdig₂, by simpa [body₂, List.append_assoc] using h2, Or.inl ⟨hdec, hmeas⟩⟩
  · -- Leading rules 10–12: `([.c, t], .c :: rhs)`
    have hlead_shape : ∃ (t : AFSym) (rhs : List AFSym),
        r = ([.c, t], .c :: rhs) ∧ (∀ x ∈ rhs, afIsDigit x = true) := by
      simp only [afLeadRules, List.mem_cons, List.not_mem_nil, or_false] at hlead
      rcases hlead with rfl | rfl | rfl
      · exact ⟨.e, [.b], rfl, fun x hx => by simp at hx; subst hx; rfl⟩
      · exact ⟨.f, [.a, .a], rfl, fun x hx => by simp at hx; subst hx; rfl⟩
      · exact ⟨.g, [.a, .b], rfl, fun x hx => by simp at hx; rcases hx with rfl | rfl <;> rfl⟩
    obtain ⟨t, rhs, rfl, hrhs_dig⟩ := hlead_shape
    have hpre_nil : pre = [] := af_c_only_head hdig₁ (by simpa [List.append_assoc] using h1)
    subst hpre_nil
    simp only [List.nil_append, List.cons_append] at h1 h2
    injection h1 with _ htl
    cases suf using List.reverseRecOn with
    | nil =>
      have hlast := congrArg List.getLast? htl
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hlast
      simp only [List.append_nil, List.getLast?_singleton, Option.some.injEq] at hlast
      have hnt : t ≠ .d := by
        simp only [afLeadRules, List.mem_cons, List.not_mem_nil, or_false] at hlead
        rcases hlead with h | h | h <;> cases h <;> intro hc <;> cases hc
      exact absurd hlast.symm hnt
    | append_singleton suf' y =>
      have hlast := congrArg List.getLast? htl
      rw [List.getLast?_append_of_ne_nil _ (by simp)] at hlast
      have hlast_r : (t :: (suf' ++ [y])).getLast? = some y := by
        change ([t] ++ suf' ++ [y]).getLast? = some y
        rw [List.getLast?_append_of_ne_nil _ (by simp)]
        rfl
      rw [hlast_r] at hlast
      injection hlast with hy
      subst hy
      have hbody1 : body₁ = t :: suf' := by
        have htl' : body₁ ++ [.d] = (t :: suf') ++ [.d] := by simpa using htl
        exact List.append_cancel_right htl'
      let body₂ : List AFSym := rhs ++ suf'
      have hdig₂ : ∀ x ∈ body₂, afIsDigit x = true := by
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with h | h
        · exact hrhs_dig x h
        · exact hdig₁ x (by rw [hbody1]; exact List.mem_cons_of_mem _ h)
      have hdec : afDecodeBody 1 body₂ = afDecodeBody 1 body₁ := by
        have hf := af_srs_faithful_and_s1_terminates.2.1 ([.c, t], .c :: rhs) hlead suf'
        simp only [List.cons_append, List.nil_append, afDecodeBody, afStepVal] at hf
        rw [hbody1]
        exact hf.symm
      have hmeas := af_srs_faithful_and_s1_terminates.2.2.2 ([.c, t], .c :: rhs)
        (List.mem_append_right _ hlead) [] suf'
      have hct1 : afCountTern (.c :: body₁) = afCountTern body₁ := by simp [afCountTern, afIsTern]
      have hct2 : afCountTern (.c :: body₂) = afCountTern body₂ := by simp [afCountTern, afIsTern]
      have hinv1 : afBinTernInversions (.c :: body₁) = afBinTernInversions body₁ := by
        simp [afBinTernInversions, afIsBin, afIsTern]
      have hinv2 : afBinTernInversions (.c :: body₂) = afBinTernInversions body₂ := by
        simp [afBinTernInversions, afIsBin, afIsTern]
      have hmeas' : afCountTern body₂ < afCountTern body₁ ∨
          (afCountTern body₂ = afCountTern body₁ ∧
            afBinTernInversions body₂ < afBinTernInversions body₁) := by
        simp only [List.nil_append, List.cons_append] at hmeas
        rw [← hbody1] at hmeas
        change afCountTern (.c :: body₂) < afCountTern (.c :: body₁) ∨
          (afCountTern (.c :: body₂) = afCountTern (.c :: body₁) ∧
            afBinTernInversions (.c :: body₂) < afBinTernInversions (.c :: body₁)) at hmeas
        rw [hct1, hct2, hinv1, hinv2] at hmeas
        exact hmeas
      refine ⟨body₂, hdig₂, by simpa [body₂, List.append_assoc] using h2, Or.inl ⟨hdec, hmeas'⟩⟩

private theorem af_no_infinite_s1_tail
    (hb : ∀ _i : ℕ, List AFSym)
    (hstep : ∀ i : ℕ,
      afCountTern (hb (i + 1)) < afCountTern (hb i) ∨
      (afCountTern (hb (i + 1)) = afCountTern (hb i) ∧
        afBinTernInversions (hb (i + 1)) < afBinTernInversions (hb i))) :
    False := by
  have hgen : ∀ (nt inv : ℕ) (i : ℕ),
      afCountTern (hb i) = nt → afBinTernInversions (hb i) = inv → False := by
    intro nt
    induction nt using Nat.strong_induction_on with
    | _ nt ih_nt =>
      intro inv
      induction inv using Nat.strong_induction_on with
      | _ inv ih_inv =>
        intro i hnt hinv
        rcases hstep i with hlt | ⟨heq, hlt_inv⟩
        · exact ih_nt (afCountTern (hb (i + 1))) (by omega)
            (afBinTernInversions (hb (i + 1))) (i + 1) rfl rfl
        · exact ih_inv (afBinTernInversions (hb (i + 1))) (by omega)
            (i + 1) (by omega) rfl
  exact hgen (afCountTern (hb 0)) (afBinTernInversions (hb 0)) 0 rfl rfl

private theorem af_reflTransGen_mono_rel {α : Type*} {r s : α → α → Prop}
    (hrs : ∀ x y, r x y → s x y) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s a b := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (hrs _ _ hstep)

private theorem af_transGen_exists_first_step {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) : ∃ c, r a c := by
  induction h using Relation.TransGen.head_induction_on with
  | single hstep => exact ⟨_, hstep⟩
  | head hstep _ _ => exact ⟨_, hstep⟩

private theorem af_transGen_to_chain {α : Type*} {R : α → α → Prop} {x y : α}
    (h : Relation.TransGen R x y) :
    ∃ (len : ℕ) (f : ℕ → α), 1 ≤ len ∧ f 0 = x ∧ f len = y ∧ ∀ i < len, R (f i) (f (i + 1)) := by
  induction h with
  | @single b hxy =>
    exact ⟨1, fun i => if i = 0 then x else b, le_rfl, rfl, rfl, fun i hi => by
      have : i = 0 := by omega
      subst this; simpa using hxy⟩
  | @tail b c _ hbc ih =>
    obtain ⟨len, f, hlen, hf0, hflen, hstep⟩ := ih
    refine ⟨len + 1, fun i => if i ≤ len then f i else c, by omega,
      by simp [hf0], by simp, fun i hi => ?_⟩
    by_cases hilt : i < len
    · simp only [show i ≤ len by omega, show i + 1 ≤ len by omega, ↓reduceIte]
      exact hstep i hilt
    · have hieq : i = len := by omega
      subst hieq
      simp only [le_rfl, show ¬ (i + 1 ≤ i) by omega, ↓reduceIte, hflen]
      exact hbc

/-- **Theorem 14(d) Complete `AF` Rewriting Semantics, Successor Uniqueness on Canonical Binary Words, `S1` Normalization,
Exact `T_10` Return Simulation, and Well-Formed Termination Equivalence (Hitting `1` or an Odd Multiple of `5` under `T_10`; Bounded SAT Matrix-Interpretation Reports Remain Outside Lean in `U5`):**
1. *`S1` normalization:* Every digit body `body` denotes `afDecodeBody 1 body ≥ 1` and normalizes
   under `S1 = afCarryRules ++ afLeadRules` to `afBinWord (afDecodeBody 1 body)`.
2. *Exact enabledness and unique successor on canonical binary words (exact `AF` domain):* For `z ≥ 1`, an
   `AF` rule is enabled on `afBinWord z` iff `z` is even, `z ≡ 7 (mod 8)` with `z ≥ 15`, or
   `z ≡ 3 (mod 16)` with `z ≥ 19` (so `1, 3, 5, 7` are all terminal); the resulting one-step
   rewrite `w'` is unique; and whenever enabled, `afMap z = some z'` with `z' ≥ 1` and
   `afBinWord z →⁺_{AF} afBinWord z'`.
3. *Exact `T_10` avoid-five return simulation:* For `z ≥ 1` and `n = 5z + 1`, `T_10` returns to
   `5 f_AF(z) + 1` in `1`, `3`, `4` steps (avoiding `5ℤ`) for `z` even, `z ≡ 7 (mod 8)`, `z ≡ 3 (mod 16)` respectively
   (terminal words `z = 7` and `z = 3` included), and hits `5ℤ` in `2` or `4` steps on every other odd class.
4. *Global well-formed / `afMap` / `T_10` non-termination equivalence:* `AF` admits an infinite
   derivation from a well-formed word iff `afMap` admits an infinite orbit in `ℤ_{≥ 1}` iff some
   `n ≥ 1` avoids `1` and all odd multiples of `5` under `T_10`.
5. *Global universal termination equivalence:* `AF` terminates on all well-formed words iff every
   positive integer `n ≥ 1` reaches `1` or an odd multiple of `5` under `T_10`. -/
theorem af_simulation_normalization_and_termination :
    (∀ body : List AFSym, (∀ s ∈ body, afIsDigit s = true) →
      1 ≤ afDecodeBody 1 body ∧
      Relation.ReflTransGen (afStepBy (afCarryRules ++ afLeadRules))
        (.c :: body ++ [.d]) (afBinWord (afDecodeBody 1 body))) ∧
    (∀ z : ℕ, 1 ≤ z →
      ((∃ w' : List AFSym, afStepBy afAllRules (afBinWord z) w') ↔
        (z % 2 = 0 ∨ (z % 8 = 7 ∧ 15 ≤ z) ∨ (z % 16 = 3 ∧ 19 ≤ z))) ∧
      (∀ w1 w2 : List AFSym,
        afStepBy afAllRules (afBinWord z) w1 → afStepBy afAllRules (afBinWord z) w2 → w1 = w2) ∧
      ((z % 2 = 0 ∨ (z % 8 = 7 ∧ 15 ≤ z) ∨ (z % 16 = 3 ∧ 19 ≤ z)) →
        ∃ z' : ℕ, 1 ≤ z' ∧ afMap z = some z' ∧
          Relation.TransGen (afStepBy afAllRules) (afBinWord z) (afBinWord z'))) ∧
    (∀ z : ℕ, 1 ≤ z →
      let n := 5 * z + 1
      (z % 2 = 0 → T10 n = 5 * (z / 2) + 1) ∧
      (z % 8 = 7 → T10 n % 5 ≠ 0 ∧ T10^[2] n % 5 ≠ 0 ∧ T10^[3] n = 5 * ((9 * z + 1) / 8) + 1) ∧
      (z % 16 = 3 → T10 n % 5 ≠ 0 ∧ T10^[2] n % 5 ≠ 0 ∧ T10^[3] n % 5 ≠ 0 ∧
        T10^[4] n = 5 * ((z - 3) / 16) + 1) ∧
      (z % 2 = 1 ∧ z % 8 ≠ 7 ∧ z % 16 ≠ 3 → ∃ k ∈ ({2, 4} : Finset ℕ), T10^[k] n % 5 = 0)) ∧
    (((∃ W : ℕ → List AFSym, afWellFormed (W 0) ∧
          ∀ i : ℕ, afStepBy afAllRules (W i) (W (i + 1))) ↔
        (∃ z : ℕ → ℕ, (∀ i : ℕ, 1 ≤ z i) ∧ ∀ i : ℕ, afMap (z i) = some (z (i + 1)))) ∧
     ((∃ z : ℕ → ℕ, (∀ i : ℕ, 1 ≤ z i) ∧ ∀ i : ℕ, afMap (z i) = some (z (i + 1))) ↔
        (∃ n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, T10^[k] n ≠ 1 ∧ ¬ (T10^[k] n % 5 = 0 ∧ T10^[k] n % 2 = 1)))) ∧
    ((¬ ∃ W : ℕ → List AFSym, afWellFormed (W 0) ∧
        ∀ i : ℕ, afStepBy afAllRules (W i) (W (i + 1))) ↔
      (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, T10^[k] n = 1 ∨ (T10^[k] n % 5 = 0 ∧ T10^[k] n % 2 = 1))) := by
  have hnorm : ∀ body : List AFSym, (∀ s ∈ body, afIsDigit s = true) →
      1 ≤ afDecodeBody 1 body ∧
      Relation.ReflTransGen (afStepBy (afCarryRules ++ afLeadRules))
        (.c :: body ++ [.d]) (afBinWord (afDecodeBody 1 body)) :=
    fun body hdig =>
      ⟨afDecodeBody_ge_one 1 le_rfl body,
       af_s1_normalizes_aux (afCountTern body) (afBinTernInversions body) body hdig rfl rfl⟩
  have hs1_sub : ∀ {w₁ w₂}, afStepBy (afCarryRules ++ afLeadRules) w₁ w₂ →
      afStepBy afAllRules w₁ w₂ := by
    rintro w₁ w₂ ⟨r, hr, pre, suf, h1, h2⟩
    refine ⟨r, ?_, pre, suf, h1, h2⟩
    simp only [afAllRules, List.mem_append] at hr ⊢
    rcases hr with h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hactive_step : ∀ z : ℕ, 1 ≤ z →
      (z % 2 = 0 ∨ (z % 8 = 7 ∧ 15 ≤ z) ∨ (z % 16 = 3 ∧ 19 ≤ z)) →
      ∃ z' : ℕ, 1 ≤ z' ∧ afMap z = some z' ∧
        Relation.TransGen (afStepBy afAllRules) (afBinWord z) (afBinWord z') := by
    intro z hz hact
    have hbin_dig : ∀ x ∈ afBinDigits z, afIsDigit x = true :=
      fun x hx => afIsBin_imp_isDigit (afBinDigits_isBin z x hx)
    rcases hact with hev | ⟨h8, h15⟩ | ⟨h16, h19⟩
    · let k := z / 2
      have hk : 1 ≤ k := by omega
      have hbody : afBinDigits z = afBinDigits k ++ [.a] := by
        rw [afBinDigits_unfold (by omega), if_pos hev]
      have hstep1 : afStepBy afAllRules (afBinWord z) (afBinWord k) := by
        refine ⟨([.a, .d], [.d]), by simp [afAllRules, afDynRules],
          .c :: afBinDigits k, [], ?_, ?_⟩
        · simp [afBinWord, hbody, List.append_assoc]
        · simp [afBinWord]
      have hmap : afMap z = some k := by
        unfold afMap; rw [if_neg (by omega), if_pos hev]
      exact ⟨k, hk, hmap, Relation.TransGen.single hstep1⟩
    · let k := (z - 7) / 8
      have hk : 1 ≤ k := by omega
      have hdec_eq : afDecodeBody 1 (afBinDigits k ++ [.b, .b, .b]) = z := by
        rw [afDecodeBody_append, afDecodeBody_afBinDigits k hk]
        simp [afDecodeBody, afStepVal]; omega
      have hbody : afBinDigits z = afBinDigits k ++ [.b, .b, .b] := by
        have hbin : ∀ x ∈ afBinDigits k ++ [.b, .b, .b], afIsBin x = true := by
          intro x hx
          rw [List.mem_append] at hx
          rcases hx with h | h
          · exact afBinDigits_isBin k x h
          · simp at h; subst h; rfl
        rw [← hdec_eq]
        exact (afBinDigits_unique _ hbin).symm
      let body' := afBinDigits k ++ [.g, .g]
      have hdig' : ∀ x ∈ body', afIsDigit x = true := by
        intro x hx
        rw [List.mem_append] at hx
        rcases hx with h | h
        · exact afIsBin_imp_isDigit (afBinDigits_isBin k x h)
        · simp at h; subst h; rfl
      have hstep1 : afStepBy afAllRules (afBinWord z) (.c :: body' ++ [.d]) := by
        refine ⟨([.b, .b, .b, .d], [.g, .g, .d]), by simp [afAllRules, afDynRules],
          .c :: afBinDigits k, [], ?_, ?_⟩
        · simp [afBinWord, hbody, List.append_assoc]
        · simp [body', List.append_assoc]
      have hdec' : afDecodeBody 1 body' = (9 * z + 1) / 8 := by
        dsimp only [body']
        rw [afDecodeBody_append, afDecodeBody_afBinDigits k hk]
        simp [afDecodeBody, afStepVal]; omega
      have hmap : afMap z = some ((9 * z + 1) / 8) := by
        unfold afMap
        rw [if_neg (by omega), if_neg (by omega), if_pos h8]
      have hnorm' : Relation.ReflTransGen (afStepBy afAllRules) (.c :: body' ++ [.d])
          (afBinWord (afDecodeBody 1 body')) :=
        af_reflTransGen_mono_rel (fun _ _ h => hs1_sub h) (hnorm body' hdig').2
      rw [hdec'] at hnorm'
      exact ⟨(9 * z + 1) / 8, by omega, hmap, Relation.TransGen.head' hstep1 hnorm'⟩
    · let k := (z - 3) / 16
      have hk : 1 ≤ k := by omega
      have hdec_eq : afDecodeBody 1 (afBinDigits k ++ [.a, .a, .b, .b]) = z := by
        rw [afDecodeBody_append, afDecodeBody_afBinDigits k hk]
        simp [afDecodeBody, afStepVal]; omega
      have hbody : afBinDigits z = afBinDigits k ++ [.a, .a, .b, .b] := by
        have hbin : ∀ x ∈ afBinDigits k ++ [.a, .a, .b, .b], afIsBin x = true := by
          intro x hx
          rw [List.mem_append] at hx
          rcases hx with h | h
          · exact afBinDigits_isBin k x h
          · simp at h; rcases h with rfl | rfl <;> rfl
        rw [← hdec_eq]
        exact (afBinDigits_unique _ hbin).symm
      have hstep1 : afStepBy afAllRules (afBinWord z) (afBinWord k) := by
        refine ⟨([.a, .a, .b, .b, .d], [.d]), by simp [afAllRules, afDynRules],
          .c :: afBinDigits k, [], ?_, ?_⟩
        · simp [afBinWord, hbody, List.append_assoc]
        · simp [afBinWord]
      have hmap : afMap z = some k := by
        unfold afMap
        rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos h16]
      exact ⟨k, hk, hmap, Relation.TransGen.single hstep1⟩
  have henabled : ∀ z : ℕ, 1 ≤ z →
      ((∃ w' : List AFSym, afStepBy afAllRules (afBinWord z) w') ↔
        (z % 2 = 0 ∨ (z % 8 = 7 ∧ 15 ≤ z) ∨ (z % 16 = 3 ∧ 19 ≤ z))) := by
    intro z hz
    constructor
    · rintro ⟨w', r, hr, pre, suf, h1, _⟩
      have hbin_all : ∀ s ∈ afBinDigits z, afIsBin s = true := afBinDigits_isBin z
      have hdig_all : ∀ s ∈ afBinDigits z, afIsDigit s = true :=
        fun s hs => afIsBin_imp_isDigit (hbin_all s hs)
      have hno_tern : ∀ s ∈ afBinWord z, afIsTern s = false := by
        intro s hs
        simp only [afBinWord, List.mem_cons, List.mem_append] at hs
        rcases hs with (rfl | h) | (rfl | h)
        · rfl
        · have hb := hbin_all s h; cases s <;> simp [afIsBin, afIsTern] at hb ⊢
        · rfl
        · cases h
      simp only [afAllRules, List.mem_append] at hr
      rcases hr with (hdyn | hcar) | hlead
      · -- Only dynamic rules can fire on binary words
        have hsuf_nil : ∀ lhs : List AFSym, (∀ x ∈ lhs, afIsDigit x = true) →
            r.1 = lhs ++ [.d] → ∃ pre' : List AFSym, afBinDigits z = pre' ++ lhs := by
          intro lhs hlhs hr1
          rw [hr1] at h1
          cases pre with
          | nil =>
            cases lhs with
            | nil => simp [afBinWord] at h1
            | cons a0 la =>
              simp only [afBinWord, List.nil_append, List.cons_append] at h1
              injection h1 with ha _
              have := hlhs a0 List.mem_cons_self
              rw [← ha] at this; simp [afIsDigit] at this
          | cons p pre' =>
            simp only [afBinWord, List.cons_append] at h1
            injection h1 with hp htl
            have hsn : suf = [] :=
              af_no_d_suffix_nil (pre' ++ lhs) (afBinDigits z) suf hdig_all
                (by simpa [List.append_assoc] using htl)
            subst hsn
            have htl' : afBinDigits z ++ [.d] = (pre' ++ lhs) ++ [.d] := by
              simpa [List.append_assoc] using htl
            exact ⟨pre', List.append_cancel_right htl'⟩
        simp only [afDynRules, List.mem_cons, List.not_mem_nil, or_false] at hdyn
        rcases hdyn with rfl | rfl | rfl
        · obtain ⟨pre', hpre'⟩ := hsuf_nil [.a] (fun x hx => by simp at hx; subst hx; rfl) rfl
          have hzeq : z = 2 * afDecodeBody 1 pre' := by
            rw [← afDecodeBody_afBinDigits z hz, hpre', afDecodeBody_append]; rfl
          left; omega
        · obtain ⟨pre', hpre'⟩ := hsuf_nil [.b, .b, .b]
            (fun x hx => by simp at hx; subst hx; rfl) rfl
          have hk : 1 ≤ afDecodeBody 1 pre' := afDecodeBody_ge_one 1 le_rfl pre'
          have hzeq : z = 8 * afDecodeBody 1 pre' + 7 := by
            rw [← afDecodeBody_afBinDigits z hz, hpre', afDecodeBody_append]
            simp [afDecodeBody, afStepVal]; ring
          right; left; omega
        · obtain ⟨pre', hpre'⟩ := hsuf_nil [.a, .a, .b, .b]
            (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> rfl) rfl
          have hk : 1 ≤ afDecodeBody 1 pre' := afDecodeBody_ge_one 1 le_rfl pre'
          have hzeq : z = 16 * afDecodeBody 1 pre' + 3 := by
            rw [← afDecodeBody_afBinDigits z hz, hpre', afDecodeBody_append]
            simp [afDecodeBody, afStepVal]; ring
          right; right; omega
      · -- Carry rules contain a ternary digit, impossible in `afBinWord z`
        exfalso
        have htern_in : ∃ t ∈ r.1, afIsTern t = true := by
          simp only [afCarryRules, List.mem_cons, List.not_mem_nil, or_false] at hcar
          rcases hcar with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨.e, by simp, rfl⟩
          · exact ⟨.f, by simp, rfl⟩
          · exact ⟨.g, by simp, rfl⟩
          · exact ⟨.e, by simp, rfl⟩
          · exact ⟨.f, by simp, rfl⟩
          · exact ⟨.g, by simp, rfl⟩
        obtain ⟨t, ht_mem, ht⟩ := htern_in
        have hmem : t ∈ afBinWord z := by rw [h1]; simp [ht_mem]
        have := hno_tern t hmem
        rw [ht] at this; cases this
      · -- Leading rules contain a ternary digit, impossible in `afBinWord z`
        exfalso
        have htern_in : ∃ t ∈ r.1, afIsTern t = true := by
          simp only [afLeadRules, List.mem_cons, List.not_mem_nil, or_false] at hlead
          rcases hlead with rfl | rfl | rfl
          · exact ⟨.e, by simp, rfl⟩
          · exact ⟨.f, by simp, rfl⟩
          · exact ⟨.g, by simp, rfl⟩
        obtain ⟨t, ht_mem, ht⟩ := htern_in
        have hmem : t ∈ afBinWord z := by rw [h1]; simp [ht_mem]
        have := hno_tern t hmem
        rw [ht] at this; cases this
    · intro hact
      obtain ⟨_, _, _, htr⟩ := hactive_step z hz hact
      exact af_transGen_exists_first_step htr
  have huniq : ∀ z : ℕ, 1 ≤ z → ∀ w1 w2 : List AFSym,
      afStepBy afAllRules (afBinWord z) w1 → afStepBy afAllRules (afBinWord z) w2 → w1 = w2 := by
    intro z hz w1 w2 hstep1 hstep2
    have hbin_all : ∀ s ∈ afBinDigits z, afIsBin s = true := afBinDigits_isBin z
    have hdig_all : ∀ s ∈ afBinDigits z, afIsDigit s = true :=
      fun s hs => afIsBin_imp_isDigit (hbin_all s hs)
    have hno_tern : ∀ s ∈ afBinWord z, afIsTern s = false := by
      intro s hs
      simp only [afBinWord, List.mem_cons, List.mem_append] at hs
      rcases hs with (rfl | h) | (rfl | h)
      · rfl
      · have hb := hbin_all s h; cases s <;> simp [afIsBin, afIsTern] at hb ⊢
      · rfl
      · cases h
    have hclassify : ∀ w, afStepBy afAllRules (afBinWord z) w →
        (z % 2 = 0 ∧ ∃ pre', afBinDigits z = pre' ++ [.a] ∧ w = .c :: pre' ++ [.d]) ∨
        (z % 8 = 7 ∧ ∃ pre', afBinDigits z = pre' ++ [.b, .b, .b] ∧ w = .c :: pre' ++ [.g, .g, .d]) ∨
        (z % 16 = 3 ∧ ∃ pre', afBinDigits z = pre' ++ [.a, .a, .b, .b] ∧ w = .c :: pre' ++ [.d]) := by
      rintro w ⟨r, hr, pre, suf, h1, h2⟩
      simp only [afAllRules, List.mem_append] at hr
      rcases hr with (hdyn | hcar) | hlead
      · have hsuf_nil : ∀ lhs : List AFSym, (∀ x ∈ lhs, afIsDigit x = true) →
            r.1 = lhs ++ [.d] → ∃ pre' : List AFSym, pre = .c :: pre' ∧ suf = [] ∧
              afBinDigits z = pre' ++ lhs := by
          intro lhs hlhs hr1
          rw [hr1] at h1
          cases pre with
          | nil =>
            cases lhs with
            | nil => simp [afBinWord] at h1
            | cons a0 la =>
              simp only [afBinWord, List.nil_append, List.cons_append] at h1
              injection h1 with ha _
              have := hlhs a0 List.mem_cons_self
              rw [← ha] at this; simp [afIsDigit] at this
          | cons p pre' =>
            simp only [afBinWord, List.cons_append] at h1
            injection h1 with hp htl
            have hsn : suf = [] :=
              af_no_d_suffix_nil (pre' ++ lhs) (afBinDigits z) suf hdig_all
                (by simpa [List.append_assoc] using htl)
            subst hsn
            have htl' : afBinDigits z ++ [.d] = (pre' ++ lhs) ++ [.d] := by
              simpa [List.append_assoc] using htl
            exact ⟨pre', by rw [← hp], rfl, List.append_cancel_right htl'⟩
        simp only [afDynRules, List.mem_cons, List.not_mem_nil, or_false] at hdyn
        rcases hdyn with rfl | rfl | rfl
        · obtain ⟨pre', rfl, rfl, hpre'⟩ := hsuf_nil [.a] (fun x hx => by simp at hx; subst hx; rfl) rfl
          have hzeq : z = 2 * afDecodeBody 1 pre' := by
            rw [← afDecodeBody_afBinDigits z hz, hpre', afDecodeBody_append]; rfl
          exact Or.inl ⟨by omega, pre', hpre', by simpa using h2⟩
        · obtain ⟨pre', rfl, rfl, hpre'⟩ := hsuf_nil [.b, .b, .b]
            (fun x hx => by simp at hx; subst hx; rfl) rfl
          have hzeq : z = 8 * afDecodeBody 1 pre' + 7 := by
            rw [← afDecodeBody_afBinDigits z hz, hpre', afDecodeBody_append]
            simp [afDecodeBody, afStepVal]; ring
          exact Or.inr (Or.inl ⟨by omega, pre', hpre', by simpa [List.append_assoc] using h2⟩)
        · obtain ⟨pre', rfl, rfl, hpre'⟩ := hsuf_nil [.a, .a, .b, .b]
            (fun x hx => by simp at hx; rcases hx with rfl | rfl <;> rfl) rfl
          have hzeq : z = 16 * afDecodeBody 1 pre' + 3 := by
            rw [← afDecodeBody_afBinDigits z hz, hpre', afDecodeBody_append]
            simp [afDecodeBody, afStepVal]; ring
          exact Or.inr (Or.inr ⟨by omega, pre', hpre', by simpa using h2⟩)
      · exfalso
        have htern_in : ∃ t ∈ r.1, afIsTern t = true := by
          simp only [afCarryRules, List.mem_cons, List.not_mem_nil, or_false] at hcar
          rcases hcar with rfl | rfl | rfl | rfl | rfl | rfl
          · exact ⟨.e, by simp, rfl⟩
          · exact ⟨.f, by simp, rfl⟩
          · exact ⟨.g, by simp, rfl⟩
          · exact ⟨.e, by simp, rfl⟩
          · exact ⟨.f, by simp, rfl⟩
          · exact ⟨.g, by simp, rfl⟩
        obtain ⟨t, ht_mem, ht⟩ := htern_in
        have hmem : t ∈ afBinWord z := by rw [h1]; simp [ht_mem]
        have := hno_tern t hmem; rw [ht] at this; cases this
      · exfalso
        have htern_in : ∃ t ∈ r.1, afIsTern t = true := by
          simp only [afLeadRules, List.mem_cons, List.not_mem_nil, or_false] at hlead
          rcases hlead with rfl | rfl | rfl
          · exact ⟨.e, by simp, rfl⟩
          · exact ⟨.f, by simp, rfl⟩
          · exact ⟨.g, by simp, rfl⟩
        obtain ⟨t, ht_mem, ht⟩ := htern_in
        have hmem : t ∈ afBinWord z := by rw [h1]; simp [ht_mem]
        have := hno_tern t hmem; rw [ht] at this; cases this
    rcases hclassify w1 hstep1 with ⟨h1, p1, hp1, hw1⟩ | ⟨h1, p1, hp1, hw1⟩ | ⟨h1, p1, hp1, hw1⟩ <;>
      rcases hclassify w2 hstep2 with ⟨h2, p2, hp2, hw2⟩ | ⟨h2, p2, hp2, hw2⟩ | ⟨h2, p2, hp2, hw2⟩
    · have : p1 = p2 := List.append_cancel_right (hp1.symm.trans hp2); rw [hw1, hw2, this]
    · omega
    · omega
    · omega
    · have : p1 = p2 := List.append_cancel_right (hp1.symm.trans hp2); rw [hw1, hw2, this]
    · omega
    · omega
    · omega
    · have : p1 = p2 := List.append_cancel_right (hp1.symm.trans hp2); rw [hw1, hw2, this]
  have hT10_ret : ∀ z : ℕ, 1 ≤ z →
      let n := 5 * z + 1
      (z % 2 = 0 → T10 n = 5 * (z / 2) + 1) ∧
      (z % 8 = 7 → T10 n % 5 ≠ 0 ∧ T10^[2] n % 5 ≠ 0 ∧ T10^[3] n = 5 * ((9 * z + 1) / 8) + 1) ∧
      (z % 16 = 3 → T10 n % 5 ≠ 0 ∧ T10^[2] n % 5 ≠ 0 ∧ T10^[3] n % 5 ≠ 0 ∧
        T10^[4] n = 5 * ((z - 3) / 16) + 1) ∧
      (z % 2 = 1 ∧ z % 8 ≠ 7 ∧ z % 16 ≠ 3 → ∃ k ∈ ({2, 4} : Finset ℕ), T10^[k] n % 5 = 0) := by
    intro z hz
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro hev
      unfold T10
      rw [if_neg (by omega), show (5 * z + 1) % 10 = 1 by omega]
      omega
    · intro h8
      have h1 : T10 (5 * z + 1) = (5 * z + 1) / 2 := by
        unfold T10; rw [if_pos (by omega)]
      have h2 : T10^[2] (5 * z + 1) = (5 * z + 1) / 4 := by
        change T10 (T10 (5 * z + 1)) = _; rw [h1]; unfold T10; rw [if_pos (by omega)]; omega
      have h3 : T10^[3] (5 * z + 1) = 5 * ((9 * z + 1) / 8) + 1 := by
        change T10 (T10^[2] (5 * z + 1)) = _; rw [h2]; unfold T10
        rw [if_neg (by omega), show ((5 * z + 1) / 4) % 10 = 9 by omega]; omega
      exact ⟨by rw [h1]; omega, by rw [h2]; omega, h3⟩
    · intro h16
      have h1 : T10 (5 * z + 1) = (5 * z + 1) / 2 := by
        unfold T10; rw [if_pos (by omega)]
      have h2 : T10^[2] (5 * z + 1) = (5 * z + 1) / 4 := by
        change T10 (T10 (5 * z + 1)) = _; rw [h1]; unfold T10; rw [if_pos (by omega)]; omega
      have h3 : T10^[3] (5 * z + 1) = (5 * z + 1) / 8 := by
        change T10 (T10^[2] (5 * z + 1)) = _; rw [h2]; unfold T10; rw [if_pos (by omega)]; omega
      have h4 : T10^[4] (5 * z + 1) = 5 * ((z - 3) / 16) + 1 := by
        change T10 (T10^[3] (5 * z + 1)) = _; rw [h3]; unfold T10; rw [if_pos (by omega)]; omega
      exact ⟨by rw [h1]; omega, by rw [h2]; omega, by rw [h3]; omega, h4⟩
    · rintro ⟨hodd, h8, h16⟩
      by_cases h4 : z % 4 = 1
      · refine ⟨2, by simp, ?_⟩
        have h1 : T10 (5 * z + 1) = (5 * z + 1) / 2 := by
          unfold T10; rw [if_pos (by omega)]
        have h2 : T10^[2] (5 * z + 1) = (3 * ((5 * z + 1) / 2) + 1) / 2 := by
          change T10 (T10 (5 * z + 1)) = _; rw [h1]; unfold T10
          rw [if_neg (by omega), show ((5 * z + 1) / 2) % 10 = 3 by omega]
        rw [h2]; omega
      · have h11 : z % 16 = 11 := by omega
        refine ⟨4, by simp, ?_⟩
        have h1 : T10 (5 * z + 1) = (5 * z + 1) / 2 := by
          unfold T10; rw [if_pos (by omega)]
        have h2 : T10^[2] (5 * z + 1) = (5 * z + 1) / 4 := by
          change T10 (T10 (5 * z + 1)) = _; rw [h1]; unfold T10; rw [if_pos (by omega)]; omega
        have h3 : T10^[3] (5 * z + 1) = (5 * z + 1) / 8 := by
          change T10 (T10^[2] (5 * z + 1)) = _; rw [h2]; unfold T10; rw [if_pos (by omega)]; omega
        have h4' : T10^[4] (5 * z + 1) = (7 * ((5 * z + 1) / 8) + 1) / 2 := by
          change T10 (T10^[3] (5 * z + 1)) = _; rw [h3]; unfold T10
          rw [if_neg (by omega), show ((5 * z + 1) / 8) % 10 = 7 by omega]
        rw [h4']; omega
  have hwf_iff_af : (∃ W : ℕ → List AFSym, afWellFormed (W 0) ∧
        ∀ i : ℕ, afStepBy afAllRules (W i) (W (i + 1))) ↔
      (∃ z : ℕ → ℕ, (∀ i : ℕ, 1 ≤ z i) ∧ ∀ i : ℕ, afMap (z i) = some (z (i + 1))) := by
    classical
    constructor
    · rintro ⟨W, hwf0, hWstep⟩
      have hwf_all : ∀ i : ℕ, afWellFormed (W i) := by
        intro i
        induction i with
        | zero => exact hwf0
        | succ i ih =>
          obtain ⟨b, hd, heq⟩ := ih
          obtain ⟨b', hd', heq', _⟩ := af_step_wellFormed hd (heq ▸ hWstep i)
          exact ⟨b', hd', heq'⟩
      let bodyOf : ℕ → List AFSym := fun i => Classical.choose (hwf_all i)
      have hbody_spec : ∀ i : ℕ, (∀ s ∈ bodyOf i, afIsDigit s = true) ∧
          W i = .c :: bodyOf i ++ [.d] := fun i => Classical.choose_spec (hwf_all i)
      have hbody_step : ∀ i : ℕ,
          (afDecodeBody 1 (bodyOf (i + 1)) = afDecodeBody 1 (bodyOf i) ∧
            (afCountTern (bodyOf (i + 1)) < afCountTern (bodyOf i) ∨
              (afCountTern (bodyOf (i + 1)) = afCountTern (bodyOf i) ∧
                afBinTernInversions (bodyOf (i + 1)) < afBinTernInversions (bodyOf i)))) ∨
          afMap (afDecodeBody 1 (bodyOf i)) = some (afDecodeBody 1 (bodyOf (i + 1))) := by
        intro i
        have h1 := (hbody_spec i).2
        have h2 := (hbody_spec (i + 1)).2
        obtain ⟨b', _, heq', hcase⟩ := af_step_wellFormed (hbody_spec i).1 (h1 ▸ hWstep i)
        have hb' : b' = bodyOf (i + 1) := by
          rw [h2] at heq'
          injection heq' with _ htl
          exact (List.append_cancel_right htl).symm
        rwa [← hb']
      have hex_dyn : ∀ k : ℕ, ∃ j : ℕ, k ≤ j ∧
          afMap (afDecodeBody 1 (bodyOf j)) = some (afDecodeBody 1 (bodyOf (j + 1))) := by
        intro k
        by_contra hno
        push Not at hno
        apply af_no_infinite_s1_tail (fun i => bodyOf (k + i))
        intro i
        rcases hbody_step (k + i) with ⟨_, hlt⟩ | hd
        · simpa [Nat.add_assoc] using hlt
        · exact absurd hd (hno (k + i) (Nat.le_add_right k i))
      let nextDyn : ℕ → ℕ := fun k => Nat.find (hex_dyn k)
      have hnextDyn_ge : ∀ k : ℕ, k ≤ nextDyn k := fun k => (Nat.find_spec (hex_dyn k)).1
      have hnextDyn_map : ∀ k : ℕ,
          afMap (afDecodeBody 1 (bodyOf (nextDyn k))) =
            some (afDecodeBody 1 (bodyOf (nextDyn k + 1))) :=
        fun k => (Nat.find_spec (hex_dyn k)).2
      have hconst_upto : ∀ k j : ℕ, k ≤ j → j ≤ nextDyn k →
          afDecodeBody 1 (bodyOf j) = afDecodeBody 1 (bodyOf k) := by
        intro k j hkj hjle
        induction j with
        | zero =>
          have : k = 0 := by omega
          subst this; rfl
        | succ j ih =>
          by_cases hkj' : k ≤ j
          · have hnotdyn : afMap (afDecodeBody 1 (bodyOf j)) ≠
                some (afDecodeBody 1 (bodyOf (j + 1))) := by
              intro hmap
              have hle := Nat.find_min' (hex_dyn k) ⟨hkj', hmap⟩
              change nextDyn k ≤ j at hle
              omega
            rcases hbody_step j with ⟨heq, _⟩ | hmap
            · rw [heq, ih hkj' (by omega)]
            · exact absurd hmap hnotdyn
          · have : j + 1 = k := by omega
            rw [this]
      let idx : ℕ → ℕ := fun m => Nat.rec 0 (fun _ prev => nextDyn prev + 1) m
      refine ⟨fun m => afDecodeBody 1 (bodyOf (idx m)),
        fun m => afDecodeBody_ge_one 1 le_rfl _, fun m => ?_⟩
      change afMap (afDecodeBody 1 (bodyOf (idx m))) =
        some (afDecodeBody 1 (bodyOf (nextDyn (idx m) + 1)))
      rw [← hconst_upto (idx m) (nextDyn (idx m)) (hnextDyn_ge (idx m)) le_rfl]
      exact hnextDyn_map (idx m)
    · rintro ⟨z, hz1, hzstep⟩
      have hactive_all : ∀ i : ℕ,
          z i % 2 = 0 ∨ (z i % 8 = 7 ∧ 15 ≤ z i) ∨ (z i % 16 = 3 ∧ 19 ≤ z i) := by
        intro i
        have hzi := hz1 i
        have hstep := hzstep i
        unfold afMap at hstep
        rw [if_neg (by omega)] at hstep
        by_cases hev : z i % 2 = 0
        · exact Or.inl hev
        · rw [if_neg hev] at hstep
          by_cases h8 : z i % 8 = 7
          · by_cases h15 : 15 ≤ z i
            · exact Or.inr (Or.inl ⟨h8, h15⟩)
            · exfalso
              have h7 : z i = 7 := by omega
              have hz1' : z (i + 1) = 8 := by
                have := hzstep i; rw [h7] at this; unfold afMap at this; norm_num at this; exact this.symm
              have hz2' : z (i + 2) = 4 := by
                have := hzstep (i + 1); rw [hz1'] at this; unfold afMap at this; norm_num at this; exact this.symm
              have hz3' : z (i + 3) = 2 := by
                have := hzstep (i + 2); rw [hz2'] at this; unfold afMap at this; norm_num at this; exact this.symm
              have hz4' : z (i + 4) = 1 := by
                have := hzstep (i + 3); rw [hz3'] at this; unfold afMap at this; norm_num at this; exact this.symm
              have hz5' := hzstep (i + 4)
              rw [hz4'] at hz5'; unfold afMap at hz5'; norm_num at hz5'
          · rw [if_neg h8] at hstep
            by_cases h16 : z i % 16 = 3
            · rw [if_pos h16] at hstep
              injection hstep with hval
              have hnext1 := hz1 (i + 1)
              have h19 : 19 ≤ z i := by omega
              exact Or.inr (Or.inr ⟨h16, h19⟩)
            · rw [if_neg h16] at hstep
              cases hstep
      have hchain : ∀ i : ℕ, ∃ (len : ℕ) (f : ℕ → List AFSym),
          1 ≤ len ∧ f 0 = afBinWord (z i) ∧ f len = afBinWord (z (i + 1)) ∧
          ∀ j < len, afStepBy afAllRules (f j) (f (j + 1)) := by
        intro i
        obtain ⟨z', _, hmap, htr⟩ := hactive_step (z i) (hz1 i) (hactive_all i)
        have hzeq : z' = z (i + 1) := by
          have := hzstep i; rw [hmap] at this; exact Option.some.inj this
        subst hzeq
        exact af_transGen_to_chain htr
      let segLen : ℕ → ℕ := fun i => Classical.choose (hchain i)
      let segFn : ℕ → ℕ → List AFSym := fun i => Classical.choose (Classical.choose_spec (hchain i))
      have hseg : ∀ i : ℕ, 1 ≤ segLen i ∧ segFn i 0 = afBinWord (z i) ∧
          segFn i (segLen i) = afBinWord (z (i + 1)) ∧
          ∀ j < segLen i, afStepBy afAllRules (segFn i j) (segFn i (j + 1)) :=
        fun i => Classical.choose_spec (Classical.choose_spec (hchain i))
      let cumLen : ℕ → ℕ := fun m => ∑ i ∈ Finset.range m, segLen i
      have hcum_strict : StrictMono cumLen :=
        strictMono_nat_of_lt_succ fun m => by
          dsimp only [cumLen]
          rw [Finset.sum_range_succ]
          have := (hseg m).1
          omega
      have hcum_ge : ∀ m : ℕ, m ≤ cumLen m := hcum_strict.id_le
      have hex_seg : ∀ n : ℕ, ∃ m : ℕ, n < cumLen (m + 1) :=
        fun n => ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hcum_ge (n + 1))⟩
      let segOf : ℕ → ℕ := fun n => Nat.find (hex_seg n)
      have hsegOf_hi : ∀ n : ℕ, n < cumLen (segOf n + 1) := fun n => Nat.find_spec (hex_seg n)
      have hsegOf_lo : ∀ n : ℕ, cumLen (segOf n) ≤ n := by
        intro n
        cases h : segOf n with
        | zero => simp [cumLen]
        | succ m =>
          by_contra hlt
          have hle := Nat.find_min' (hex_seg n) (by omega : n < cumLen (m + 1))
          change segOf n ≤ m at hle
          omega
      let W : ℕ → List AFSym := fun n => segFn (segOf n) (n - cumLen (segOf n))
      have hsegOf_zero : segOf 0 = 0 := by
        have hle := Nat.find_min' (hex_seg 0) (by
          dsimp only [cumLen]; rw [Finset.sum_range_one]; exact (hseg 0).1)
        change segOf 0 ≤ 0 at hle
        omega
      refine ⟨W, ?_, fun n => ?_⟩
      · refine ⟨afBinDigits (z 0), fun s hs => afIsBin_imp_isDigit (afBinDigits_isBin (z 0) s hs), ?_⟩
        dsimp only [W]
        rw [hsegOf_zero]
        simp [cumLen, (hseg 0).2.1, afBinWord]
      · set m := segOf n
        have hlo : cumLen m ≤ n := hsegOf_lo n
        have hhi : n < cumLen (m + 1) := hsegOf_hi n
        have hcm1 : cumLen (m + 1) = cumLen m + segLen m := Finset.sum_range_succ segLen m
        have hjlt : n - cumLen m < segLen m := by omega
        have hstep_m := (hseg m).2.2.2 (n - cumLen m) hjlt
        have hWn : W n = segFn m (n - cumLen m) := rfl
        rw [hWn]
        by_cases hlt1 : n + 1 < cumLen (m + 1)
        · have hseg_next : segOf (n + 1) = m := by
            apply le_antisymm
            · exact Nat.find_min' (hex_seg (n + 1)) hlt1
            · by_contra hlt
              have hhi' := hsegOf_hi (n + 1)
              have hmono := hcum_strict.monotone (show segOf (n + 1) + 1 ≤ m by omega)
              omega
          have hWn1 : W (n + 1) = segFn m (n - cumLen m + 1) := by
            dsimp only [W]
            rw [hseg_next, show n + 1 - cumLen m = n - cumLen m + 1 by omega]
          rw [hWn1]
          exact hstep_m
        · have heq1 : n + 1 = cumLen (m + 1) := by omega
          have hseg_next : segOf (n + 1) = m + 1 := by
            apply le_antisymm
            · apply Nat.find_min' (hex_seg (n + 1))
              rw [heq1]; exact hcum_strict (Nat.lt_succ_self (m + 1))
            · by_contra hlt
              have hhi' := hsegOf_hi (n + 1)
              have hmono := hcum_strict.monotone (show segOf (n + 1) + 1 ≤ m + 1 by omega)
              omega
          have hWn1 : W (n + 1) = segFn m (n - cumLen m + 1) := by
            dsimp only [W]
            rw [hseg_next, heq1, Nat.sub_self, (hseg (m + 1)).2.1,
              show n - cumLen m + 1 = segLen m by omega, (hseg m).2.2.1]
          rw [hWn1]
          exact hstep_m
  -- Global equivalence between infinite positive `afMap` orbits and `T_10` trajectories avoiding `1` and odd `5ℤ`
  have haf_iff_T10 : (∃ z : ℕ → ℕ, (∀ i : ℕ, 1 ≤ z i) ∧ ∀ i : ℕ, afMap (z i) = some (z (i + 1))) ↔
      (∃ n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, T10^[k] n ≠ 1 ∧ ¬ (T10^[k] n % 5 = 0 ∧ T10^[k] n % 2 = 1)) := by
    have hT10_one : ∀ k : ℕ, T10^[k] 1 = 1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => rw [Function.iterate_succ_apply', ih]; decide
    have hT10_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ T10 n := by
      intro n hn; unfold T10; split_ifs
      · omega
      · have : 1 ≤ n % 10 := by omega
        have : 1 * 1 ≤ (n % 10) * n := Nat.mul_le_mul this hn
        omega
    have hT10_iter_pos : ∀ n k : ℕ, 1 ≤ n → 1 ≤ T10^[k] n := by
      intro n k hn; induction k with
      | zero => exact hn
      | succ k ih => rw [Function.iterate_succ_apply']; exact hT10_pos _ ih
    have hmult5_hits_odd5 : ∀ n : ℕ, 1 ≤ n → n % 5 = 0 →
        ∃ k : ℕ, T10^[k] n % 5 = 0 ∧ T10^[k] n % 2 = 1 := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro hn1 h5
        by_cases hodd : n % 2 = 1
        · exact ⟨0, by simpa using h5, by simpa using hodd⟩
        · have hev : n % 2 = 0 := by omega
          have hstep : T10 n = n / 2 := by unfold T10; rw [if_pos hev]
          obtain ⟨k, hk5, hk2⟩ := ih (n / 2) (by omega) (by omega) (by omega)
          exact ⟨k + 1, by rw [Function.iterate_succ_apply, hstep]; exact hk5,
            by rw [Function.iterate_succ_apply, hstep]; exact hk2⟩
    constructor
    · -- Forward: infinite positive `afMap` sequence `z` gives avoiding `T_10` start `5 * z 0 + 1`
      rintro ⟨z, hz1, hzstep⟩
      have hseg_avoid : ∀ z0 w : ℕ, 1 ≤ z0 → 1 ≤ w → afMap z0 = some w →
          ∃ L : ℕ, 1 ≤ L ∧ T10^[L] (5 * z0 + 1) = 5 * w + 1 ∧
            ∀ j < L, T10^[j] (5 * z0 + 1) ≠ 1 ∧ T10^[j] (5 * z0 + 1) % 5 ≠ 0 := by
        intro z0 w hz0 hw hmap
        have hret := hT10_ret z0 hz0
        dsimp only at hret
        unfold afMap at hmap
        rw [if_neg (by omega)] at hmap
        by_cases hev : z0 % 2 = 0
        · rw [if_pos hev] at hmap
          have hw_eq : w = z0 / 2 := (Option.some.inj hmap).symm
          refine ⟨1, le_rfl, ?_, fun j hj => ?_⟩
          · rw [Function.iterate_one, hw_eq]; exact hret.1 hev
          · have : j = 0 := by omega
            subst this; simp; omega
        · rw [if_neg hev] at hmap
          by_cases h8 : z0 % 8 = 7
          · rw [if_pos h8] at hmap
            have hw_eq : w = (9 * z0 + 1) / 8 := (Option.some.inj hmap).symm
            obtain ⟨h5_1, h5_2, h3⟩ := hret.2.1 h8
            refine ⟨3, by decide, by rw [hw_eq]; exact h3, fun j hj => ?_⟩
            have hne1 : T10^[j] (5 * z0 + 1) ≠ 1 := by
              intro h1
              have h3_1 : T10^[3] (5 * z0 + 1) = 1 := by
                rw [show (3 : ℕ) = (3 - j) + j by omega, Function.iterate_add_apply, h1, hT10_one]
              rw [h3] at h3_1; omega
            refine ⟨hne1, ?_⟩
            have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
            rcases hj_cases with rfl | rfl | rfl
            · simp
            · simpa using h5_1
            · exact h5_2
          · rw [if_neg h8] at hmap
            by_cases h16 : z0 % 16 = 3
            · rw [if_pos h16] at hmap
              have hw_eq : w = (z0 - 3) / 16 := (Option.some.inj hmap).symm
              obtain ⟨h5_1, h5_2, h5_3, h4⟩ := hret.2.2.1 h16
              refine ⟨4, by decide, by rw [hw_eq]; exact h4, fun j hj => ?_⟩
              have hne1 : T10^[j] (5 * z0 + 1) ≠ 1 := by
                intro h1
                have h4_1 : T10^[4] (5 * z0 + 1) = 1 := by
                  rw [show (4 : ℕ) = (4 - j) + j by omega, Function.iterate_add_apply, h1, hT10_one]
                rw [h4, ← hw_eq] at h4_1; omega
              refine ⟨hne1, ?_⟩
              have hj_cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
              rcases hj_cases with rfl | rfl | rfl | rfl
              · simp
              · simpa using h5_1
              · exact h5_2
              · exact h5_3
            · rw [if_neg h16] at hmap; cases hmap
      have havoid_all : ∀ t : ℕ, ∀ i : ℕ,
          T10^[t] (5 * z i + 1) ≠ 1 ∧ ¬ (T10^[t] (5 * z i + 1) % 5 = 0 ∧ T10^[t] (5 * z i + 1) % 2 = 1) := by
        intro t
        induction t using Nat.strong_induction_on with
        | h t ih =>
          intro i
          obtain ⟨L, hL1, hLret, hLavoid⟩ := hseg_avoid (z i) (z (i + 1)) (hz1 i) (hz1 (i + 1)) (hzstep i)
          by_cases hlt : t < L
          · obtain ⟨hne1, hne5⟩ := hLavoid t hlt
            exact ⟨hne1, fun h => hne5 h.1⟩
          · have hsub : t = (t - L) + L := by omega
            rw [hsub, Function.iterate_add_apply, hLret]
            exact ih (t - L) (by omega) (i + 1)
      exact ⟨5 * z 0 + 1, by have := hz1 0; omega, fun k => havoid_all k 0⟩
    · -- Backward: avoiding `T_10` start reaches chart 1 in ≤ 3 steps and generates infinite `afMap` orbit
      rintro ⟨n, hn1, hbad⟩
      let Bad : ℕ → Prop := fun m =>
        1 ≤ m ∧ ∀ k : ℕ, T10^[k] m ≠ 1 ∧ ¬ (T10^[k] m % 5 = 0 ∧ T10^[k] m % 2 = 1)
      have hbad_iter : ∀ m k : ℕ, Bad m → Bad (T10^[k] m) := by
        intro m k ⟨hm1, hbm⟩
        refine ⟨hT10_iter_pos m k hm1, fun j => ?_⟩
        rw [← Function.iterate_add_apply]; exact hbm (j + k)
      have hbad_ne5 : ∀ m : ℕ, Bad m → m % 5 ≠ 0 := by
        intro m ⟨hm1, hbm⟩ h5
        obtain ⟨k, hk5, hk2⟩ := hmult5_hits_odd5 m hm1 h5
        exact (hbm k).2 ⟨hk5, hk2⟩
      have hbad_chart1 : ∀ m : ℕ, Bad m → ∃ k : ℕ, Bad (T10^[k] m) ∧ T10^[k] m % 5 = 1 := by
        intro m hm
        have hstep_bad : ∀ a : ℕ, Bad a → Bad (T10 a) := fun a ha => by
          simpa using hbad_iter a 1 ha
        have hchart2 : ∀ a : ℕ, Bad a → a % 5 = 2 → ∃ k : ℕ, Bad (T10^[k] a) ∧ T10^[k] a % 5 = 1 := by
          intro a ha h2
          have hba1 := hstep_bad a ha
          have ha1 := ha.1
          by_cases hev : a % 2 = 0
          · have hT : T10 a = a / 2 := by unfold T10; rw [if_pos hev]
            exact ⟨1, by simpa using hba1, by rw [Function.iterate_one, hT]; omega⟩
          · have h10 : a % 10 = 7 := by omega
            have hT : T10 a = (7 * a + 1) / 2 := by unfold T10; rw [if_neg hev, h10]
            exact absurd (by rw [hT]; omega : T10 a % 5 = 0) (hbad_ne5 (T10 a) hba1)
        have hchart4 : ∀ a : ℕ, Bad a → a % 5 = 4 → ∃ k : ℕ, Bad (T10^[k] a) ∧ T10^[k] a % 5 = 1 := by
          intro a ha h4
          have hba1 := hstep_bad a ha
          have ha1 := ha.1
          by_cases hev : a % 2 = 0
          · have hT : T10 a = a / 2 := by unfold T10; rw [if_pos hev]
            obtain ⟨k, hkb, hk1⟩ := hchart2 (T10 a) hba1 (by rw [hT]; omega)
            exact ⟨k + 1, by rwa [Function.iterate_succ_apply], by rwa [Function.iterate_succ_apply]⟩
          · have h10 : a % 10 = 9 := by omega
            have hT : T10 a = (9 * a + 1) / 2 := by unfold T10; rw [if_neg hev, h10]
            exact ⟨1, by simpa using hba1, by rw [Function.iterate_one, hT]; omega⟩
        have hmod := hbad_ne5 m hm
        have hm5 : m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
        rcases hm5 with h1 | h2 | h3 | h4
        · exact ⟨0, hm, h1⟩
        · exact hchart2 m hm h2
        · have hbm1 := hstep_bad m hm
          have hm1 := hm.1
          by_cases hev : m % 2 = 0
          · have hT : T10 m = m / 2 := by unfold T10; rw [if_pos hev]
            obtain ⟨k, hkb, hk1⟩ := hchart4 (T10 m) hbm1 (by rw [hT]; omega)
            exact ⟨k + 1, by rwa [Function.iterate_succ_apply], by rwa [Function.iterate_succ_apply]⟩
          · have h10 : m % 10 = 3 := by omega
            have hT : T10 m = (3 * m + 1) / 2 := by unfold T10; rw [if_neg hev, h10]
            exact absurd (by rw [hT]; omega : T10 m % 5 = 0) (hbad_ne5 (T10 m) hbm1)
        · exact hchart4 m hm h4
      obtain ⟨k0, hbad0, hmod0⟩ := hbad_chart1 n ⟨hn1, hbad⟩
      let z0 : ℕ := T10^[k0] n / 5
      have hz0_eq : T10^[k0] n = 5 * z0 + 1 := by dsimp only [z0]; omega
      have hbad_z0 : Bad (5 * z0 + 1) := hz0_eq ▸ hbad0
      let F : ℕ → ℕ := fun z => (afMap z).getD 0
      have hF_step : ∀ z : ℕ, Bad (5 * z + 1) →
          1 ≤ z ∧ afMap z = some (F z) ∧ Bad (5 * F z + 1) := by
        intro z hbz
        have hz_ne0 : z ≠ 0 := by
          intro h0; subst h0; exact (hbz.2 0).1 rfl
        have hz1 : 1 ≤ z := by omega
        have hret := hT10_ret z hz1
        dsimp only at hret
        by_cases hev : z % 2 = 0
        · have hmap : afMap z = some (z / 2) := by unfold afMap; rw [if_neg (by omega), if_pos hev]
          have hFz : F z = z / 2 := by dsimp only [F]; rw [hmap]; rfl
          have hbad1 := hbad_iter (5 * z + 1) 1 hbz
          rw [Function.iterate_one, hret.1 hev, ← hFz] at hbad1
          exact ⟨hz1, by rw [hFz]; exact hmap, hbad1⟩
        · by_cases h8 : z % 8 = 7
          · have hmap : afMap z = some ((9 * z + 1) / 8) := by
              unfold afMap; rw [if_neg (by omega), if_neg hev, if_pos h8]
            have hFz : F z = (9 * z + 1) / 8 := by dsimp only [F]; rw [hmap]; rfl
            have hbad3 := hbad_iter (5 * z + 1) 3 hbz
            rw [(hret.2.1 h8).2.2, ← hFz] at hbad3
            exact ⟨hz1, by rw [hFz]; exact hmap, hbad3⟩
          · by_cases h16 : z % 16 = 3
            · have hmap : afMap z = some ((z - 3) / 16) := by
                unfold afMap; rw [if_neg (by omega), if_neg hev, if_neg h8, if_pos h16]
              have hFz : F z = (z - 3) / 16 := by dsimp only [F]; rw [hmap]; rfl
              have hbad4 := hbad_iter (5 * z + 1) 4 hbz
              rw [(hret.2.2.1 h16).2.2.2, ← hFz] at hbad4
              exact ⟨hz1, by rw [hFz]; exact hmap, hbad4⟩
            · exfalso
              obtain ⟨k, _, hk5⟩ := hret.2.2.2 ⟨by omega, h8, h16⟩
              exact hbad_ne5 (T10^[k] (5 * z + 1)) (hbad_iter (5 * z + 1) k hbz) hk5
      have hbad_Fi : ∀ i : ℕ, Bad (5 * F^[i] z0 + 1) := by
        intro i; induction i with
        | zero => exact hbad_z0
        | succ i ih => rw [Function.iterate_succ_apply']; exact (hF_step _ ih).2.2
      refine ⟨fun i => F^[i] z0, fun i => (hF_step _ (hbad_Fi i)).1, fun i => ?_⟩
      dsimp only
      rw [Function.iterate_succ_apply']
      exact (hF_step _ (hbad_Fi i)).2.1
  refine ⟨hnorm, fun z hz => ⟨henabled z hz, huniq z hz, hactive_step z hz⟩,
    hT10_ret, ⟨hwf_iff_af, haf_iff_T10⟩, ?_⟩
  -- Conjunct 5: well-formed termination equivalence (hitting 1 or an odd multiple of 5 under T_10)
  rw [hwf_iff_af, haf_iff_T10]
  constructor
  · intro h n hn1
    by_contra hno
    apply h
    refine ⟨n, hn1, fun k => ?_⟩
    exact ⟨fun h1 => hno ⟨k, Or.inl h1⟩, fun h52 => hno ⟨k, Or.inr h52⟩⟩
  · rintro h ⟨n, hn1, havoid⟩
    obtain ⟨k, h1 | h52⟩ := h n hn1
    · exact (havoid k).1 h1
    · exact (havoid k).2 h52

/-- **Theorem 14(b) Asymptotic Affine Division-Budget Obstruction (Uniform-Prefactor Quantifiers):**
1. *Unconditioned effective dimension ceiling (`d ≤ 1`):* For fixed `δ > 0`, fixed `d : ℝ`, and
   fixed uniform polynomial prefactor `C * k^A` (`C > 0`), if for arbitrarily large ranks `k`
   there exists a probability partition on `Fin (2 ^ ⌊δ k⌋₊)` with every cell `≤ C k^A 2^{-d ⌊δ k⌋₊}`,
   then necessarily `d ≤ 1`.
2. *Conditioned division bound (`d - η / δ ≤ 1`):* If conditioning on an event of mass `2^{-η k}`
   via the division bound `w_E i ≤ w i / 2^{-η k}` yields a probability partition `w_E` for
   arbitrarily large `k`, then the degraded exponent obeys `d - η / δ ≤ 1`.
3. *Affine saving budget & `q`-copy precision ceiling:* Replacing `d` by `d - η / δ` lowers
   `1 - H + (d - H) δ` by exactly `η`; a gain over `1 - H` requires `d > H + η / δ`, a second
   saving `h` after loss `η = h` requires `d ≥ H + (2h - (1 - H)) / δ`, and at `d ≤ 1`,
   `0 < δ < 1 / (q + log_2 3)` (`H < 1`, `q > 0`), the extra saving obeys
   `(d - H) δ < (1 - H) / (q + log_2 3)`. -/
theorem failed_stage_division_budget :
    (∀ {δ d C : ℝ} {A : ℕ}, 0 < δ → 0 < C →
      (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∃ w : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊) → ℝ,
          (∑ i : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊), w i = 1) ∧
          ∀ i : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊),
            w i ≤ C * (k : ℝ) ^ A * (2 : ℝ) ^ (-d * (⌊δ * (k : ℝ)⌋₊ : ℝ))) →
      d ≤ 1) ∧
    (∀ {δ η d C : ℝ} {A : ℕ}, 0 < δ → 0 ≤ η → 0 < C →
      (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∃ w wE : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊) → ℝ,
          (∑ i : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊), wE i = 1) ∧
          (∀ i : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊),
            w i ≤ C * (k : ℝ) ^ A * (2 : ℝ) ^ (-d * (⌊δ * (k : ℝ)⌋₊ : ℝ))) ∧
          (∀ i : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊),
            wE i ≤ w i / (2 : ℝ) ^ (-η * (k : ℝ)))) →
      d - η / δ ≤ 1) ∧
    (∀ (H d δ η h q : ℝ), 0 < δ →
      (1 - H + ((d - η / δ) - H) * δ = (1 - H + (d - H) * δ) - η) ∧
      (1 - H < 1 - H + ((d - η / δ) - H) * δ ↔ H + η / δ < d) ∧
      (h ≤ 1 - H + ((d - h / δ) - H) * δ ↔ H + (2 * h - (1 - H)) / δ ≤ d) ∧
      (H < 1 → 0 < q → d ≤ 1 → δ < 1 / (q + Real.logb 2 3) →
        (d - H) * δ < (1 - H) / (q + Real.logb 2 3))) := by
  have hpart1 : ∀ {δ d C : ℝ} {A : ℕ}, 0 < δ → 0 < C →
      (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧
        ∃ w : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊) → ℝ,
          (∑ i : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊), w i = 1) ∧
          ∀ i : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊),
            w i ≤ C * (k : ℝ) ^ A * (2 : ℝ) ^ (-d * (⌊δ * (k : ℝ)⌋₊ : ℝ))) →
      d ≤ 1 := by
    intro δ d C A hδ hC hpart
    by_contra hgt
    push Not at hgt
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let a : ℝ := (d - 1) * δ * Real.log 2 / (2 * ((A + 1 : ℕ) : ℝ))
    have ha_pos : 0 < a := by positivity
    let K : ℕ := max (⌈2 / δ⌉₊) (⌈C / a ^ (A + 1)⌉₊ + 1)
    obtain ⟨k, hkK, w, hsum, hcell⟩ := hpart K
    have hk_ge1 : 2 / δ ≤ (k : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_left _ _) hkK)
    have hk_ge2 : C / a ^ (A + 1) < (k : ℝ) := by
      have h1 : C / a ^ (A + 1) ≤ (⌈C / a ^ (A + 1)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈C / a ^ (A + 1)⌉₊ < k :=
        lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_right _ _) hkK)
      have h3 : (⌈C / a ^ (A + 1)⌉₊ : ℝ) < (k : ℝ) := by exact_mod_cast h2
      linarith
    have hk_pos : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le (div_pos (by norm_num) hδ) hk_ge1
    let p : ℕ := ⌊δ * (k : ℝ)⌋₊
    have hp_ge : δ * (k : ℝ) / 2 ≤ (p : ℝ) := by
      have hδk_ge2 : 2 ≤ δ * (k : ℝ) := by
        have := (div_le_iff₀ hδ).mp hk_ge1; linarith
      have hfl : δ * (k : ℝ) - 1 < (p : ℝ) := by
        have := Nat.lt_floor_add_one (δ * (k : ℝ)); linarith
      linarith
    obtain ⟨i0, hi0⟩ := prob_dist_max_cell_ge_inv p w hsum
    have hbound : ((2 : ℝ) ^ p)⁻¹ ≤ C * (k : ℝ) ^ A * (2 : ℝ) ^ (-d * (p : ℝ)) :=
      hi0.trans (hcell i0)
    have h2pow_le : (2 : ℝ) ^ ((d - 1) * (p : ℝ)) ≤ C * (k : ℝ) ^ A := by
      have hpos_d : 0 < (2 : ℝ) ^ (d * (p : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      have hmul := mul_le_mul_of_nonneg_right hbound hpos_d.le
      have hl : ((2 : ℝ) ^ p)⁻¹ * (2 : ℝ) ^ (d * (p : ℝ)) = (2 : ℝ) ^ ((d - 1) * (p : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) p, ← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; ring
      have hr : C * (k : ℝ) ^ A * (2 : ℝ) ^ (-d * (p : ℝ)) * (2 : ℝ) ^ (d * (p : ℝ)) =
          C * (k : ℝ) ^ A := by
        rw [mul_assoc, ← Real.rpow_add (by norm_num), show -d * (p : ℝ) + d * (p : ℝ) = 0 by ring,
          Real.rpow_zero, mul_one]
      linarith
    have hexp_ge : (a * (k : ℝ)) ^ (A + 1) ≤ (2 : ℝ) ^ ((d - 1) * (p : ℝ)) := by
      have h1 : a * (k : ℝ) ≤ Real.exp (a * (k : ℝ)) := by
        have := Real.add_one_le_exp (a * (k : ℝ)); linarith
      have hpow_exp : (a * (k : ℝ)) ^ (A + 1) ≤ Real.exp (((A + 1 : ℕ) : ℝ) * (a * (k : ℝ))) := by
        rw [Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) h1 (A + 1)
      have hexp_le : ((A + 1 : ℕ) : ℝ) * (a * (k : ℝ)) ≤ (d - 1) * (p : ℝ) * Real.log 2 := by
        have ha_eq : ((A + 1 : ℕ) : ℝ) * (a * (k : ℝ)) = (d - 1) * (δ * (k : ℝ) / 2) * Real.log 2 := by
          dsimp only [a]; field_simp
        rw [ha_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hp_ge (by linarith)) hln2_pos.le
      have h2eq : (2 : ℝ) ^ ((d - 1) * (p : ℝ)) = Real.exp ((d - 1) * (p : ℝ) * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
      rw [h2eq]
      exact hpow_exp.trans (Real.exp_le_exp.mpr hexp_le)
    have hcontra : (a * (k : ℝ)) ^ (A + 1) ≤ C * (k : ℝ) ^ A := hexp_ge.trans h2pow_le
    have hkA_pos : 0 < (k : ℝ) ^ A := pow_pos hk_pos A
    have hcancel : a ^ (A + 1) * (k : ℝ) ≤ C := by
      have : (a ^ (A + 1) * (k : ℝ)) * (k : ℝ) ^ A ≤ C * (k : ℝ) ^ A := by
        calc (a ^ (A + 1) * (k : ℝ)) * (k : ℝ) ^ A
            = (a * (k : ℝ)) ^ (A + 1) := by rw [mul_pow, pow_succ (k : ℝ) A]; ring
          _ ≤ C * (k : ℝ) ^ A := hcontra
      exact le_of_mul_le_mul_right this hkA_pos
    have hlt_C : C < a ^ (A + 1) * (k : ℝ) := by
      have := (div_lt_iff₀ (pow_pos ha_pos (A + 1))).mp hk_ge2; linarith
    linarith
  refine ⟨hpart1, ?_, ?_⟩
  · -- Part 2: conditioned division bound
    intro δ η d C A hδ hη hC hpart
    apply hpart1 (δ := δ) (d := d - η / δ) (C := C * (2 : ℝ) ^ (η / δ)) (A := A) hδ (by positivity)
    intro K
    obtain ⟨k, hkK, w, wE, hsumE, hcell, hdiv⟩ := hpart K
    refine ⟨k, hkK, wE, hsumE, fun i => ?_⟩
    let p : ℕ := ⌊δ * (k : ℝ)⌋₊
    have hp_diff : δ * (k : ℝ) - (p : ℝ) ≤ 1 := by
      have := Nat.lt_floor_add_one (δ * (k : ℝ)); linarith
    have hexp_le : -d * (p : ℝ) + η * (k : ℝ) ≤ -(d - η / δ) * (p : ℝ) + η / δ := by
      have hid : -d * (p : ℝ) + η * (k : ℝ) = -(d - η / δ) * (p : ℝ) + (η / δ) * (δ * (k : ℝ) - (p : ℝ)) := by
        field_simp [hδ.ne']; ring
      rw [hid]
      have := mul_le_mul_of_nonneg_left hp_diff (div_nonneg hη hδ.le)
      linarith
    have hpow_le : (2 : ℝ) ^ (-d * (p : ℝ)) / (2 : ℝ) ^ (-η * (k : ℝ)) ≤
        (2 : ℝ) ^ (η / δ) * (2 : ℝ) ^ (-(d - η / δ) * (p : ℝ)) := by
      rw [← Real.rpow_sub (by norm_num), ← Real.rpow_add (by norm_num)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    calc wE i
        ≤ w i / (2 : ℝ) ^ (-η * (k : ℝ)) := hdiv i
      _ ≤ (C * (k : ℝ) ^ A * (2 : ℝ) ^ (-d * (p : ℝ))) / (2 : ℝ) ^ (-η * (k : ℝ)) :=
          div_le_div_of_nonneg_right (hcell i) (Real.rpow_pos_of_pos (by norm_num) _).le
      _ = C * (k : ℝ) ^ A * ((2 : ℝ) ^ (-d * (p : ℝ)) / (2 : ℝ) ^ (-η * (k : ℝ))) := by ring
      _ ≤ C * (k : ℝ) ^ A * ((2 : ℝ) ^ (η / δ) * (2 : ℝ) ^ (-(d - η / δ) * (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = (C * (2 : ℝ) ^ (η / δ)) * (k : ℝ) ^ A * (2 : ℝ) ^ (-(d - η / δ) * (p : ℝ)) := by ring
  · -- Part 3: exact affine saving budget & copy ceilings
    intro H d δ η h q hδ
    have hid : ∀ x : ℝ, 1 - H + ((d - x / δ) - H) * δ = (1 - H + (d - H) * δ) - x := by
      intro x; field_simp [hδ.ne']; ring
    refine ⟨hid η, ?_, ?_, ?_⟩
    · rw [hid η]
      constructor
      · intro hlt
        have h1 : η < (d - H) * δ := by linarith
        have h2 : η / δ < d - H := (div_lt_iff₀ hδ).mpr h1
        linarith
      · intro hlt
        have h1 : η / δ < d - H := by linarith
        have h2 : η < (d - H) * δ := (div_lt_iff₀ hδ).mp h1
        linarith
    · rw [hid h]
      constructor
      · intro hle
        have h1 : 2 * h - (1 - H) ≤ (d - H) * δ := by linarith
        have h2 : (2 * h - (1 - H)) / δ ≤ d - H := (div_le_iff₀ hδ).mpr h1
        linarith
      · intro hle
        have h1 : (2 * h - (1 - H)) / δ ≤ d - H := by linarith
        have h2 : 2 * h - (1 - H) ≤ (d - H) * δ := (div_le_iff₀ hδ).mp h1
        linarith
    · intro hH1 hq hd1 hδ_lt
      have hlog3_pos : 0 < Real.logb 2 3 := Real.logb_pos (by norm_num) (by norm_num)
      have hstep1 : (d - H) * δ ≤ (1 - H) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      have hstep2 : (1 - H) * δ < (1 - H) * (1 / (q + Real.logb 2 3)) :=
        mul_lt_mul_of_pos_left hδ_lt (by linarith)
      linarith [show (1 - H) * (1 / (q + Real.logb 2 3)) = (1 - H) / (q + Real.logb 2 3) by ring]

/-! ## Theorem 14(a): Binomial Entropy, Classical & Decimal Words, Multi-Block, and Deadline Walls -/

private theorem binomial_sum_one (n : ℕ) (q : ℝ) :
    ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : (q + (1 - q)) *
        ∑ j ∈ Finset.range (n + 1), (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j) = 1 := by
      rw [ih]; ring
    rw [add_mul, Finset.mul_sum, Finset.mul_sum] at h1
    have hleft : ∑ j ∈ Finset.range (n + 1),
          q * ((Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j)) =
        ∑ j ∈ Finset.Ico 1 (n + 2),
          (Nat.choose n (j - 1) : ℝ) * q ^ j * (1 - q) ^ (n + 1 - j) := by
      have hshift : Finset.Ico 1 (n + 2) = (Finset.range (n + 1)).map (addLeftEmbedding 1) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_map, Finset.mem_range, addLeftEmbedding_apply]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨j - 1, by omega, by omega⟩
        · rintro ⟨i, hi, rfl⟩; omega
      rw [hshift, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [addLeftEmbedding_apply, Nat.add_sub_cancel_left]
      rw [show n + 1 - (1 + j) = n - j by omega, show 1 + j = j + 1 by omega, pow_succ]
      ring
    have hsplit_goal : ∑ j ∈ Finset.range (n + 2),
          (Nat.choose (n + 1) j : ℝ) * q ^ j * (1 - q) ^ (n + 1 - j) =
        (1 - q) ^ (n + 1) +
        (∑ j ∈ Finset.Ico 1 (n + 1),
          (Nat.choose (n + 1) j : ℝ) * q ^ j * (1 - q) ^ (n + 1 - j)) +
        q ^ (n + 1) := by
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_one]
      have h0 : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h0, Finset.sum_insert (by simp)]
      simp
    have hsplit_L : ∑ j ∈ Finset.Ico 1 (n + 2),
          (Nat.choose n (j - 1) : ℝ) * q ^ j * (1 - q) ^ (n + 1 - j) =
        (∑ j ∈ Finset.Ico 1 (n + 1),
          (Nat.choose n (j - 1) : ℝ) * q ^ j * (1 - q) ^ (n + 1 - j)) + q ^ (n + 1) := by
      have htop : Finset.Ico 1 (n + 2) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [htop, Finset.sum_insert (by simp)]
      simp [add_comm]
    have hsplit_R : ∑ j ∈ Finset.range (n + 1),
          (1 - q) * ((Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n - j)) =
        (1 - q) ^ (n + 1) +
        ∑ j ∈ Finset.Ico 1 (n + 1),
          (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n + 1 - j) := by
      have h0 : Finset.range (n + 1) = insert 0 (Finset.Ico 1 (n + 1)) := by
        ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [h0, Finset.sum_insert (by simp)]
      congr 1
      · simp [pow_succ]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
        rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]; ring
    have hmid : ∑ j ∈ Finset.Ico 1 (n + 1),
          (Nat.choose (n + 1) j : ℝ) * q ^ j * (1 - q) ^ (n + 1 - j) =
        (∑ j ∈ Finset.Ico 1 (n + 1),
          (Nat.choose n (j - 1) : ℝ) * q ^ j * (1 - q) ^ (n + 1 - j)) +
        (∑ j ∈ Finset.Ico 1 (n + 1),
          (Nat.choose n j : ℝ) * q ^ j * (1 - q) ^ (n + 1 - j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]; ring
    rw [hsplit_goal, hmid]
    rw [hleft, hsplit_L, hsplit_R] at h1
    linarith

private theorem choose_ge_two_pow_binaryEntropy {N k : ℕ} (hk1 : 1 ≤ k) (hkN : k < N) :
    (2 : ℝ) ^ ((N : ℝ) * binaryEntropy ((k : ℝ) / (N : ℝ))) / ((N + 1 : ℕ) : ℝ) ≤
      (Nat.choose N k : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hNmk_pos : (0 : ℝ) < ((N - k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - k)
  let q : ℝ := (k : ℝ) / (N : ℝ)
  have h1mq : 1 - q = ((N - k : ℕ) : ℝ) / (N : ℝ) := by
    dsimp only [q]; rw [Nat.cast_sub hkN.le]; field_simp [hN_pos.ne']
  have hq_pos : 0 < q := div_pos hk_pos hN_pos
  have h1mq_pos : 0 < 1 - q := by rw [h1mq]; exact div_pos hNmk_pos hN_pos
  let P : ℕ → ℝ := fun j => (Nat.choose N j : ℝ) * q ^ j * (1 - q) ^ (N - j)
  have hP_step_up : ∀ j : ℕ, j < k → P j ≤ P (j + 1) := by
    intro j hj
    have hjN : j < N := lt_trans hj hkN
    have hch : (Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (Nat.choose N j : ℝ) * ((N - j : ℕ) : ℝ) := by
      have hnat : Nat.choose N (j + 1) * (j + 1) = Nat.choose N j * (N - j) := by
        have := Nat.choose_succ_right_eq N j
        linarith
      exact_mod_cast hnat
    have hrat : ((j + 1 : ℕ) : ℝ) * (1 - q) ≤ ((N - j : ℕ) : ℝ) * q := by
      rw [h1mq]; dsimp only [q]
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hN_pos]
      have hnat : (j + 1) * (N - k) ≤ (N - j) * k := by
        have h1 : j + 1 ≤ k := hj
        have h2 : N - k ≤ N - j := by omega
        calc (j + 1) * (N - k) ≤ k * (N - j) := Nat.mul_le_mul h1 h2
          _ = (N - j) * k := mul_comm _ _
      exact_mod_cast hnat
    have hmul : P j * ((j + 1 : ℕ) : ℝ) ≤ P (j + 1) * ((j + 1 : ℕ) : ℝ) := by
      dsimp only [P]
      have hpow1 : (1 - q) ^ (N - j) = (1 - q) ^ (N - (j + 1)) * (1 - q) := by
        rw [show N - j = (N - (j + 1)) + 1 by omega, pow_succ]
      have hpow2 : q ^ (j + 1) = q ^ j * q := pow_succ q j
      rw [hpow1, hpow2]
      have hl : (Nat.choose N j : ℝ) * q ^ j * ((1 - q) ^ (N - (j + 1)) * (1 - q)) * ((j + 1 : ℕ) : ℝ) =
          ((Nat.choose N j : ℝ) * q ^ j * (1 - q) ^ (N - (j + 1))) * (((j + 1 : ℕ) : ℝ) * (1 - q)) := by ring
      have hr : (Nat.choose N (j + 1) : ℝ) * (q ^ j * q) * (1 - q) ^ (N - (j + 1)) * ((j + 1 : ℕ) : ℝ) =
          ((Nat.choose N j : ℝ) * q ^ j * (1 - q) ^ (N - (j + 1))) * (((N - j : ℕ) : ℝ) * q) := by
        calc (Nat.choose N (j + 1) : ℝ) * (q ^ j * q) * (1 - q) ^ (N - (j + 1)) * ((j + 1 : ℕ) : ℝ)
            = ((Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * (q ^ j * q * (1 - q) ^ (N - (j + 1))) := by ring
          _ = ((Nat.choose N j : ℝ) * ((N - j : ℕ) : ℝ)) * (q ^ j * q * (1 - q) ^ (N - (j + 1))) := by rw [hch]
          _ = ((Nat.choose N j : ℝ) * q ^ j * (1 - q) ^ (N - (j + 1))) * (((N - j : ℕ) : ℝ) * q) := by ring
      rw [hl, hr]
      exact mul_le_mul_of_nonneg_left hrat (by positivity)
    exact le_of_mul_le_mul_right hmul (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))
  have hP_step_dn : ∀ j : ℕ, k ≤ j → j < N → P (j + 1) ≤ P j := by
    intro j hkj hjN
    have hch : (Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ) =
        (Nat.choose N j : ℝ) * ((N - j : ℕ) : ℝ) := by
      have hnat : Nat.choose N (j + 1) * (j + 1) = Nat.choose N j * (N - j) := by
        have := Nat.choose_succ_right_eq N j; linarith
      exact_mod_cast hnat
    have hrat : ((N - j : ℕ) : ℝ) * q ≤ ((j + 1 : ℕ) : ℝ) * (1 - q) := by
      rw [h1mq]; dsimp only [q]
      rw [mul_div_assoc', mul_div_assoc', div_le_div_iff_of_pos_right hN_pos]
      have hnat : (N - j) * k ≤ (j + 1) * (N - k) := by
        have h1 : N - j ≤ N - k := by omega
        have h2 : k ≤ j + 1 := by omega
        calc (N - j) * k ≤ (N - k) * (j + 1) := Nat.mul_le_mul h1 h2
          _ = (j + 1) * (N - k) := mul_comm _ _
      exact_mod_cast hnat
    have hmul : P (j + 1) * ((j + 1 : ℕ) : ℝ) ≤ P j * ((j + 1 : ℕ) : ℝ) := by
      dsimp only [P]
      have hpow1 : (1 - q) ^ (N - j) = (1 - q) ^ (N - (j + 1)) * (1 - q) := by
        rw [show N - j = (N - (j + 1)) + 1 by omega, pow_succ]
      have hpow2 : q ^ (j + 1) = q ^ j * q := pow_succ q j
      rw [hpow1, hpow2]
      have hl : (Nat.choose N (j + 1) : ℝ) * (q ^ j * q) * (1 - q) ^ (N - (j + 1)) * ((j + 1 : ℕ) : ℝ) =
          ((Nat.choose N j : ℝ) * q ^ j * (1 - q) ^ (N - (j + 1))) * (((N - j : ℕ) : ℝ) * q) := by
        calc (Nat.choose N (j + 1) : ℝ) * (q ^ j * q) * (1 - q) ^ (N - (j + 1)) * ((j + 1 : ℕ) : ℝ)
            = ((Nat.choose N (j + 1) : ℝ) * ((j + 1 : ℕ) : ℝ)) * (q ^ j * q * (1 - q) ^ (N - (j + 1))) := by ring
          _ = ((Nat.choose N j : ℝ) * ((N - j : ℕ) : ℝ)) * (q ^ j * q * (1 - q) ^ (N - (j + 1))) := by rw [hch]
          _ = ((Nat.choose N j : ℝ) * q ^ j * (1 - q) ^ (N - (j + 1))) * (((N - j : ℕ) : ℝ) * q) := by ring
      have hr : (Nat.choose N j : ℝ) * q ^ j * ((1 - q) ^ (N - (j + 1)) * (1 - q)) * ((j + 1 : ℕ) : ℝ) =
          ((Nat.choose N j : ℝ) * q ^ j * (1 - q) ^ (N - (j + 1))) * (((j + 1 : ℕ) : ℝ) * (1 - q)) := by ring
      rw [hl, hr]
      exact mul_le_mul_of_nonneg_left hrat (by positivity)
    exact le_of_mul_le_mul_right hmul (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ))
  have hP_max : ∀ j : ℕ, j ≤ N → P j ≤ P k := by
    intro j hjN
    by_cases hjk : j ≤ k
    · have hind : ∀ d : ℕ, j + d ≤ k → P j ≤ P (j + d) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ihd =>
          intro hd
          exact (ihd (by omega)).trans (hP_step_up (j + d) (by omega))
      simpa [Nat.add_sub_of_le hjk] using hind (k - j) (by omega)
    · have hind : ∀ d : ℕ, k + d ≤ N → P (k + d) ≤ P k := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ihd =>
          intro hd
          exact (hP_step_dn (k + d) (by omega) (by omega)).trans (ihd (by omega))
      simpa [Nat.add_sub_of_le (by omega : k ≤ j)] using hind (j - k) (by omega)
  have hPk_ge : 1 ≤ ((N + 1 : ℕ) : ℝ) * P k := by
    calc (1 : ℝ) = ∑ j ∈ Finset.range (N + 1), P j := (binomial_sum_one N q).symm
      _ ≤ ∑ _j ∈ Finset.range (N + 1), P k :=
          Finset.sum_le_sum fun j hj => hP_max j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      _ = ((N + 1 : ℕ) : ℝ) * P k := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hprob_eq : q ^ k * (1 - q) ^ (N - k) = (2 : ℝ) ^ (-((N : ℝ) * binaryEntropy q)) := by
    have hq_pow : q ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 q) := by
      rw [← Real.rpow_natCast q k, Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos (by norm_num)]
      unfold Real.logb
      congr 1; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    have h1mq_pow : (1 - q) ^ (N - k) = (2 : ℝ) ^ (((N - k : ℕ) : ℝ) * Real.logb 2 (1 - q)) := by
      rw [← Real.rpow_natCast (1 - q) (N - k), Real.rpow_def_of_pos h1mq_pos, Real.rpow_def_of_pos (by norm_num)]
      unfold Real.logb
      congr 1; field_simp [(Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    rw [hq_pow, h1mq_pow, ← Real.rpow_add (by norm_num)]
    congr 1
    unfold binaryEntropy
    rw [Nat.cast_sub hkN.le]
    have hkq : (N : ℝ) * q = (k : ℝ) := by dsimp only [q]; field_simp [hN_pos.ne']
    have h1q : (N : ℝ) * (1 - q) = (N : ℝ) - (k : ℝ) := by linarith
    calc (k : ℝ) * Real.logb 2 q + ((N : ℝ) - (k : ℝ)) * Real.logb 2 (1 - q)
        = (N : ℝ) * q * Real.logb 2 q + (N : ℝ) * (1 - q) * Real.logb 2 (1 - q) := by rw [hkq, h1q]
      _ = -((N : ℝ) * -(q * Real.logb 2 q + (1 - q) * Real.logb 2 (1 - q))) := by ring
  dsimp only [P] at hPk_ge
  rw [mul_assoc (Nat.choose N k : ℝ), hprob_eq] at hPk_ge
  have h2pos : 0 < (2 : ℝ) ^ ((N : ℝ) * binaryEntropy q) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul := mul_le_mul_of_nonneg_right hPk_ge h2pos.le
  rw [one_mul, mul_assoc, mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel,
    Real.rpow_zero, mul_one] at hmul
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((N + 1 : ℕ) : ℝ))]
  linarith

private theorem binaryEntropy_chi_sq_lb {q p : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hp0 : 0 < p) (hp1 : p < 1) :
    -(q * Real.logb 2 p + (1 - q) * Real.logb 2 (1 - p)) -
        (q - p) ^ 2 / (p * (1 - p) * Real.log 2) ≤
      binaryEntropy q := by
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 := Real.log_le_sub_one_of_pos (div_pos hq0 hp0)
  have h2 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < 1 - q) (by linarith : 0 < 1 - p))
  rw [Real.log_div hq0.ne' hp0.ne'] at h1
  rw [Real.log_div (by linarith) (by linarith)] at h2
  have hcomb : q * (Real.log q - Real.log p) + (1 - q) * (Real.log (1 - q) - Real.log (1 - p)) ≤
      q * (q / p - 1) + (1 - q) * ((1 - q) / (1 - p) - 1) :=
    add_le_add (mul_le_mul_of_nonneg_left h1 hq0.le) (mul_le_mul_of_nonneg_left h2 (by linarith))
  have hrhs : q * (q / p - 1) + (1 - q) * ((1 - q) / (1 - p) - 1) =
      (q - p) ^ 2 / (p * (1 - p)) := by
    field_simp [hp0.ne', (show 1 - p ≠ 0 by linarith)]; ring
  rw [hrhs] at hcomb
  have hdiv := div_le_div_of_nonneg_right hcomb hln2_pos.le
  unfold binaryEntropy Real.logb
  have hlhs_eq : (q * (Real.log q - Real.log p) + (1 - q) * (Real.log (1 - q) - Real.log (1 - p))) /
        Real.log 2 =
      -(q * (Real.log p / Real.log 2) + (1 - q) * (Real.log (1 - p) / Real.log 2)) -
        -(q * (Real.log q / Real.log 2) + (1 - q) * (Real.log (1 - q) / Real.log 2)) := by
    field_simp [hln2_pos.ne']; ring
  rw [hlhs_eq, div_div] at hdiv
  linarith

private theorem T3_2adic_word_surj (k : ℕ) (w : Fin k → Bool) :
    ∃ n0 : ℕ, n0 < 2 ^ k ∧ ∀ (a : ℕ) (i : Fin k),
      (T3^[i.val] (n0 + a * 2 ^ k)) % 2 = if w i then 1 else 0 := by
  induction k with
  | zero => exact ⟨0, by decide, fun _ i => Fin.elim0 i⟩
  | succ k ih =>
    obtain ⟨m0, hm0_lt, hm0_spec⟩ := ih (fun i => w i.succ)
    by_cases hw0 : w 0 = false
    · refine ⟨2 * m0, by rw [pow_succ']; omega, fun a i => ?_⟩
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, Function.iterate_zero_apply, hw0, Bool.false_eq_true, ↓reduceIte]
        have h2pow : a * 2 ^ (k + 1) = 2 * (a * 2 ^ k) := by rw [pow_succ']; ring
        rw [h2pow]; omega
      | succ j =>
        simp only [Fin.val_succ, Function.iterate_succ_apply]
        have hstep : T3 (2 * m0 + a * 2 ^ (k + 1)) = m0 + a * 2 ^ k := by
          have h2pow : a * 2 ^ (k + 1) = 2 * (a * 2 ^ k) := by rw [pow_succ']; ring
          unfold T3; rw [h2pow, if_pos (by omega)]; omega
        rw [hstep]
        exact hm0_spec a j
    · have hw0_true : w 0 = true := by cases h : w 0 <;> simp [h] at hw0 ⊢
      have hcop : Nat.Coprime 3 (2 ^ (k + 1)) := (by decide : Nat.Coprime 3 2).pow_right (k + 1)
      have hpow_pos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
      have hmul_inj : Function.Injective (fun x : Fin (2 ^ (k + 1)) =>
          (⟨(3 * x.val) % 2 ^ (k + 1), Nat.mod_lt _ hpow_pos⟩ : Fin (2 ^ (k + 1)))) := by
        intro x1 x2 h
        have hmod : 3 * x1.val ≡ 3 * x2.val [MOD 2 ^ (k + 1)] := congrArg Fin.val h
        have hx := Nat.ModEq.cancel_left_of_coprime hcop.symm hmod
        exact Fin.ext (by
          change x1.val % 2 ^ (k + 1) = x2.val % 2 ^ (k + 1) at hx
          rwa [Nat.mod_eq_of_lt x1.isLt, Nat.mod_eq_of_lt x2.isLt] at hx)
      have hmul_surj := Finite.injective_iff_surjective.mp hmul_inj
      let tgt : ℕ := (2 * m0 + 2 ^ (k + 1) - 1) % 2 ^ (k + 1)
      obtain ⟨n0f, hn0f⟩ := hmul_surj ⟨tgt, Nat.mod_lt _ hpow_pos⟩
      have hn0_mod : (3 * n0f.val + 1) % 2 ^ (k + 1) = 2 * m0 := by
        have h1 : (3 * n0f.val) % 2 ^ (k + 1) = tgt := congrArg Fin.val hn0f
        have h2 : 2 * m0 < 2 ^ (k + 1) := by rw [pow_succ']; omega
        have htgt_lt : tgt < 2 ^ (k + 1) := Nat.mod_lt _ hpow_pos
        have h3 : (3 * n0f.val + 1) % 2 ^ (k + 1) = (tgt + 1) % 2 ^ (k + 1) := by
          rw [Nat.add_mod (3 * n0f.val) 1, h1, Nat.add_mod tgt 1, Nat.mod_eq_of_lt htgt_lt]
        have h4 : (tgt + 1) % 2 ^ (k + 1) = (2 * m0 + 2 ^ (k + 1)) % 2 ^ (k + 1) := by
          dsimp only [tgt]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show 2 * m0 + 2 ^ (k + 1) - 1 + 1 =
            2 * m0 + 2 ^ (k + 1) by omega]
        rw [h3, h4, Nat.add_mod_right, Nat.mod_eq_of_lt h2]
      have hn0_odd : n0f.val % 2 = 1 := by
        have h2dvd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
        have hev : (3 * n0f.val + 1) % 2 = 0 := by
          rw [← Nat.mod_mod_of_dvd (3 * n0f.val + 1) h2dvd, hn0_mod]; omega
        omega
      refine ⟨n0f.val, n0f.isLt, fun a i => ?_⟩
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.val_zero, Function.iterate_zero_apply, hw0_true, ↓reduceIte]
        have h2pow : a * 2 ^ (k + 1) = 2 * (a * 2 ^ k) := by rw [pow_succ']; ring
        rw [h2pow]; omega
      | succ j =>
        simp only [Fin.val_succ, Function.iterate_succ_apply]
        set q := (3 * n0f.val + 1) / 2 ^ (k + 1)
        have hdiv_eq : 3 * n0f.val + 1 = 2 ^ (k + 1) * q + 2 * m0 := by
          rw [← hn0_mod, Nat.div_add_mod]
        have hstep : T3 (n0f.val + a * 2 ^ (k + 1)) = m0 + (q + 3 * a) * 2 ^ k := by
          have h2pow : a * 2 ^ (k + 1) = 2 * (a * 2 ^ k) := by rw [pow_succ']; ring
          have hpow_q : 2 ^ (k + 1) * q = 2 * (q * 2 ^ k) := by rw [pow_succ']; ring
          unfold T3
          rw [if_neg (by rw [h2pow]; omega)]
          have : 3 * (n0f.val + a * 2 ^ (k + 1)) + 1 = 2 * (m0 + (q + 3 * a) * 2 ^ k) := by
            rw [h2pow]
            rw [hpow_q] at hdiv_eq
            have hring : 2 * (m0 + (q + 3 * a) * 2 ^ k) = 2 * m0 + 2 * (q * 2 ^ k) + 6 * (a * 2 ^ k) := by ring
            linarith
          omega
        rw [hstep]
        exact hm0_spec (q + 3 * a) j

private theorem T3_orbit_ge_two_pow_surplus (n : ℕ) (j : ℕ) :
    (n : ℝ) * (2 : ℝ) ^ (∑ i ∈ Finset.range j,
        if (T3^[i] n) % 2 = 1 then Real.logb 2 (3 / 2) else -1) ≤
      (T3^[j] n : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Real.rpow_add (by norm_num), ← mul_assoc, Function.iterate_succ_apply']
    have hstep : (T3^[j] n : ℝ) *
        (2 : ℝ) ^ (if (T3^[j] n) % 2 = 1 then Real.logb 2 (3 / 2) else -1) ≤
        (T3 (T3^[j] n) : ℝ) := by
      set m := T3^[j] n
      by_cases hodd : m % 2 = 1
      · rw [if_pos hodd, Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
        unfold T3; rw [if_neg (by omega)]
        have hnat : 3 * m ≤ 2 * ((3 * m + 1) / 2) := by omega
        have hr : (3 : ℝ) * (m : ℝ) ≤ 2 * (((3 * m + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      · rw [if_neg hodd, show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by
          rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]]
        unfold T3; rw [if_pos (by omega)]
        have hnat : m = 2 * (m / 2) := by omega
        have hr : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
    exact (mul_le_mul_of_nonneg_right ih (Real.rpow_pos_of_pos (by norm_num) _).le).trans hstep

private theorem T3_halving_bound (x : ℕ) : x ≤ 2 * T3 x := by
  unfold T3; split_ifs <;> omega

private theorem T10_halving_bound (x : ℕ) : x ≤ 2 * T10 x := by
  unfold T10; split_ifs with hev
  · omega
  · have : 1 ≤ x % 10 := by omega
    have : 1 * x ≤ (x % 10) * x := Nat.mul_le_mul_right x this
    omega

private theorem list_sum_ofFn : ∀ {M : ℕ} (f : Fin M → ℕ), (List.ofFn f).sum = ∑ t : Fin M, f t
  | 0, _ => by simp
  | M + 1, f => by
      rw [List.ofFn_succ, List.sum_cons, Fin.sum_univ_succ, list_sum_ofFn]

private theorem classical_sym_part1 (n : ℕ) (hn : 3 ≤ n) :
    let H : ℝ := binaryEntropy (Real.logb 3 2)
    let k : ℕ := ⌈(n : ℝ) * Real.logb 3 2⌉₊
    k ≤ n ∧
    0 ≤ (k : ℝ) * Real.logb 2 (3 / 2) + ((n - k : ℕ) : ℝ) * (-1) ∧
    (k : ℝ) * Real.logb 2 (3 / 2) + ((n - k : ℕ) : ℝ) * (-1) < Real.logb 2 3 ∧
    (2 : ℝ) ^ (H * (n : ℝ)) / (32 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
      ({w : Fin n → Bool | (Finset.univ.filter (fun i => w i = true)).card = k ∧
        ∀ m ≤ n, 0 ≤ ∑ j ∈ Finset.range m,
          if w ⟨j % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn)⟩
          then Real.logb 2 (3 / 2) else -1}.ncard : ℝ) := by
  intro H k
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  let p : ℝ := Real.logb 3 2
  have hp_lo : (63 / 100 : ℝ) < p := classical_sigma_star_numeric_bounds.1
  have hp_hi : p < 2 / 3 := by
    dsimp only [p]; unfold Real.logb
    rw [div_lt_iff₀ hln3_pos]
    have hnat : (2 : ℕ) ^ 3 < 3 ^ 2 := by decide
    have hr : (2 : ℝ) ^ (3 : ℕ) < (3 : ℝ) ^ (2 : ℕ) := by exact_mod_cast hnat
    have hlog := Real.log_lt_log (by positivity) hr
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith
  have hlog32_eq : Real.logb 2 (3 / 2) = 1 / p - 1 := by
    dsimp only [p]; unfold Real.logb
    rw [Real.log_div (by norm_num) (by norm_num)]
    field_simp [hln2_pos.ne', hln3_pos.ne']
  have hlog23_eq : Real.logb 2 3 = 1 / p := by
    dsimp only [p]; unfold Real.logb
    field_simp [hln2_pos.ne', hln3_pos.ne']
  have hn_r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp_pos : 0 < (n : ℝ) * p := by positivity
  have hnp_lt : (n : ℝ) * p < (n : ℝ) - 1 := by nlinarith
  have hk_lt_n : k < n := by
    have hceil_lt : (k : ℝ) < (n : ℝ) * p + 1 := Nat.ceil_lt_add_one hnp_pos.le
    have : (k : ℝ) < (n : ℝ) := by linarith
    exact_mod_cast this
  have hk_ge1 : 1 ≤ k := by
    have : (0 : ℝ) < (k : ℝ) := lt_of_lt_of_le hnp_pos (Nat.le_ceil _)
    have : 0 < k := by exact_mod_cast this
    omega
  have hk_le : k ≤ n := hk_lt_n.le
  have hsurp_eq : (k : ℝ) * Real.logb 2 (3 / 2) + ((n - k : ℕ) : ℝ) * (-1) =
      ((k : ℝ) - (n : ℝ) * p) / p := by
    rw [hlog32_eq, Nat.cast_sub hk_le]
    field_simp [show p ≠ 0 by linarith]; ring
  have hk_ge_np : (n : ℝ) * p ≤ (k : ℝ) := Nat.le_ceil _
  have hk_lt_np1 : (k : ℝ) < (n : ℝ) * p + 1 := Nat.ceil_lt_add_one hnp_pos.le
  have hsurp_nn : 0 ≤ (k : ℝ) * Real.logb 2 (3 / 2) + ((n - k : ℕ) : ℝ) * (-1) := by
    rw [hsurp_eq]; exact div_nonneg (by linarith) (by linarith)
  have hsurp_lt : (k : ℝ) * Real.logb 2 (3 / 2) + ((n - k : ℕ) : ℝ) * (-1) < Real.logb 2 3 := by
    rw [hsurp_eq, hlog23_eq]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  have hch1 := choose_ge_two_pow_binaryEntropy hk_ge1 hk_lt_n
  let q : ℝ := (k : ℝ) / (n : ℝ)
  have hq0 : 0 < q := div_pos (by exact_mod_cast hk_ge1) (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).mpr (by exact_mod_cast hk_lt_n)
  have hchi := binaryEntropy_chi_sq_lb (p := p) hq0 hq1 (by linarith) (by linarith)
  have hchi_mul : (n : ℝ) * (-(q * Real.logb 2 p + (1 - q) * Real.logb 2 (1 - p))) -
        ((k : ℝ) - (n : ℝ) * p) ^ 2 / ((n : ℝ) * p * (1 - p) * Real.log 2) ≤
      (n : ℝ) * binaryEntropy q := by
    have h1 := mul_le_mul_of_nonneg_left hchi (by linarith : (0 : ℝ) ≤ (n : ℝ))
    have hsq : (n : ℝ) * ((q - p) ^ 2 / (p * (1 - p) * Real.log 2)) =
        ((k : ℝ) - (n : ℝ) * p) ^ 2 / ((n : ℝ) * p * (1 - p) * Real.log 2) := by
      dsimp only [q]; field_simp [(by linarith : (n : ℝ) ≠ 0), (by linarith : p ≠ 0),
        (by linarith : 1 - p ≠ 0), hln2_pos.ne']
    rw [mul_sub, hsq] at h1
    exact h1
  have hcross_ge : H * (n : ℝ) - 1 ≤
      (n : ℝ) * (-(q * Real.logb 2 p + (1 - q) * Real.logb 2 (1 - p))) := by
    have hid : (n : ℝ) * (-(q * Real.logb 2 p + (1 - q) * Real.logb 2 (1 - p))) =
        H * (n : ℝ) - ((k : ℝ) - (n : ℝ) * p) * Real.logb 2 (p / (1 - p)) := by
      have hnq : (n : ℝ) * q = (k : ℝ) := by dsimp only [q]; field_simp [(by linarith : (n : ℝ) ≠ 0)]
      have hlogdiv : Real.logb 2 (p / (1 - p)) = Real.logb 2 p - Real.logb 2 (1 - p) :=
        Real.logb_div (by linarith) (by linarith)
      rw [hlogdiv, ← hnq]
      dsimp only [H, p]; unfold binaryEntropy; ring
    have hlog_lt1 : Real.logb 2 (p / (1 - p)) ≤ 1 := by
      have hlt2 : p / (1 - p) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (div_pos (by linarith) (by linarith)) hlt2
      rwa [Real.logb_self_eq_one (by norm_num)] at this
    have hlog_nn : 0 ≤ Real.logb 2 (p / (1 - p)) :=
      Real.logb_nonneg (by norm_num) ((one_le_div (by linarith)).mpr (by linarith))
    rw [hid]
    nlinarith
  have hchi_err_le4 : ((k : ℝ) - (n : ℝ) * p) ^ 2 / ((n : ℝ) * p * (1 - p) * Real.log 2) ≤ 4 := by
    have hln2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hden_ge : (1 / 4 : ℝ) ≤ (n : ℝ) * p * (1 - p) * Real.log 2 := by
      have hp1p : (1 / 5 : ℝ) ≤ p * (1 - p) := by nlinarith
      have hnp1p : (3 / 5 : ℝ) ≤ (n : ℝ) * (p * (1 - p)) := by nlinarith
      calc (1 / 4 : ℝ) ≤ (3 / 5 : ℝ) * (1 / 2 : ℝ) := by norm_num
        _ ≤ ((n : ℝ) * (p * (1 - p))) * Real.log 2 :=
            mul_le_mul hnp1p hln2_ge (by norm_num) (by linarith)
        _ = (n : ℝ) * p * (1 - p) * Real.log 2 := by ring
    have hnum_le : ((k : ℝ) - (n : ℝ) * p) ^ 2 ≤ 1 := by nlinarith
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hexp_ge : H * (n : ℝ) - 5 ≤ (n : ℝ) * binaryEntropy q := by linarith
  have hch_ge : (2 : ℝ) ^ (H * (n : ℝ)) / (32 * ((n + 1 : ℕ) : ℝ)) ≤ (Nat.choose n k : ℝ) := by
    have h2pow : (2 : ℝ) ^ (H * (n : ℝ) - 5) = (2 : ℝ) ^ (H * (n : ℝ)) / 32 := by
      rw [Real.rpow_sub (by norm_num), show (2 : ℝ) ^ (5 : ℝ) = 32 by norm_num]
    have hmono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_ge
    rw [h2pow] at hmono
    have hdiv := div_le_div_of_nonneg_right hmono (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
    rw [div_div] at hdiv
    exact hdiv.trans hch1
  have hrot := decimal_eulerian_walk_count_lower_bound.1 n k (by omega)
    (fun b => if b then Real.logb 2 (3 / 2) else -1) (by simpa using hsurp_nn)
  let C : ℝ := ({w : Fin n → Bool | (Finset.univ.filter (fun i => w i = true)).card = k ∧
    ∀ m ≤ n, 0 ≤ ∑ j ∈ Finset.range m,
      if w ⟨j % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn)⟩
      then Real.logb 2 (3 / 2) else -1}.ncard : ℝ)
  have hrot_r : (Nat.choose n k : ℝ) ≤ (n : ℝ) * C := by
    dsimp only [C]
    exact_mod_cast hrot
  have hcard_ge : (2 : ℝ) ^ (H * (n : ℝ)) / (32 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤ C := by
    have h1 : (Nat.choose n k : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ C := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
      have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
      have hnn : (0 : ℝ) ≤ C := Nat.cast_nonneg _
      calc (Nat.choose n k : ℝ)
          ≤ (n : ℝ) * C := hrot_r
        _ ≤ ((n + 1 : ℕ) : ℝ) * C := mul_le_mul_of_nonneg_right hle hnn
        _ = C * ((n + 1 : ℕ) : ℝ) := mul_comm _ _
    have h2 := div_le_div_of_nonneg_right hch_ge (by positivity : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ))
    rw [div_div, show 32 * ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) = 32 * ((n + 1 : ℕ) : ℝ) ^ 2 by ring] at h2
    exact h2.trans h1
  exact ⟨hk_le, hsurp_nn, hsurp_lt, hcard_ge⟩

private theorem classical_sym_part2 (M : ℕ) (ns : Fin M → ℕ) (hns : ∀ t : Fin M, 3 ≤ ns t) :
    let H : ℝ := binaryEntropy (Real.logb 3 2)
    ∏ t : Fin M, ((2 : ℝ) ^ (H * (ns t : ℝ)) / (32 * ((ns t + 1 : ℕ) : ℝ) ^ 2)) ≤
      ({w : List Bool | w.length = ∑ t : Fin M, ns t ∧
        ∃ blocks : (t : Fin M) → Fin (ns t) → Bool,
          w = (List.ofFn fun t => List.ofFn (blocks t)).flatten ∧
          ∀ t : Fin M,
            (Finset.univ.filter (fun i => blocks t i = true)).card = ⌈(ns t : ℝ) * Real.logb 3 2⌉₊ ∧
            ∀ m ≤ ns t, 0 ≤ ∑ j ∈ Finset.range m,
              if blocks t ⟨j % ns t, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (hns t))⟩
              then Real.logb 2 (3 / 2) else -1}.ncard : ℝ) := by
  classical
  intro H
  let p : ℝ := Real.logb 3 2
  let goodBlock : (t : Fin M) → Finset (Fin (ns t) → Bool) := fun t =>
    Finset.univ.filter fun w =>
      (Finset.univ.filter (fun i => w i = true)).card = ⌈(ns t : ℝ) * p⌉₊ ∧
      ∀ m ≤ ns t, 0 ≤ ∑ j ∈ Finset.range m,
        if w ⟨j % ns t, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (hns t))⟩
        then Real.logb 2 (3 / 2) else -1
  let prodSet : Finset ((t : Fin M) → Fin (ns t) → Bool) :=
    Fintype.piFinset goodBlock
  let cat : ((t : Fin M) → Fin (ns t) → Bool) → List Bool := fun blocks =>
    (List.ofFn fun t => List.ofFn (blocks t)).flatten
  have hcat_len : ∀ blocks, (cat blocks).length = ∑ t : Fin M, ns t := by
    intro blocks
    dsimp only [cat]
    rw [List.length_flatten, List.map_ofFn, list_sum_ofFn]
    refine Finset.sum_congr rfl fun t _ => by simp
  have hflatten_inj : ∀ {L1 L2 : List (List Bool)},
      L1.length = L2.length →
      (∀ i (h1 : i < L1.length) (h2 : i < L2.length), L1[i].length = L2[i].length) →
      L1.flatten = L2.flatten → L1 = L2 := by
    intro L1
    induction L1 with
    | nil =>
      intro L2 hlen _ _; cases L2 with
      | nil => rfl
      | cons _ _ => simp at hlen
    | cons a L1 ih =>
      intro L2 hlen hlens hflat
      cases L2 with
      | nil => simp at hlen
      | cons b L2 =>
        simp only [List.flatten_cons] at hflat
        have hab_len : a.length = b.length := hlens 0 (by simp) (by simp)
        have hpair : a = b ∧ L1.flatten = L2.flatten := List.append_inj hflat hab_len
        rw [hpair.1, ih (by simp at hlen; omega)
          (fun i h1 h2 => hlens (i + 1) (by simp; omega) (by simp; omega)) hpair.2]
  have hcat_inj : Function.Injective cat := by
    intro b1 b2 heq
    have hlists : List.ofFn (fun t => List.ofFn (b1 t)) = List.ofFn (fun t => List.ofFn (b2 t)) :=
      hflatten_inj (by simp) (fun i h1 h2 => by simp) heq
    funext t i
    have ht : List.ofFn (b1 t) = List.ofFn (b2 t) := by
      have := congrArg (fun L => L[t.val]?) hlists
      simpa [List.getElem?_ofFn, t.isLt] using this
    have := congrArg (fun L => L[i.val]?) ht
    simpa [List.getElem?_ofFn, i.isLt] using this
  have hsub : ((prodSet.image cat) : Set (List Bool)) ⊆
      {w : List Bool | w.length = ∑ t : Fin M, ns t ∧
        ∃ blocks : (t : Fin M) → Fin (ns t) → Bool,
          w = cat blocks ∧
          ∀ t : Fin M,
            (Finset.univ.filter (fun i => blocks t i = true)).card = ⌈(ns t : ℝ) * p⌉₊ ∧
            ∀ m ≤ ns t, 0 ≤ ∑ j ∈ Finset.range m,
              if blocks t ⟨j % ns t, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (hns t))⟩
              then Real.logb 2 (3 / 2) else -1} := by
    intro w hw
    rw [Finset.mem_coe] at hw
    obtain ⟨blocks, hbm, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨hcat_len blocks, blocks, rfl, fun t => ?_⟩
    exact (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hbm t)).2
  have hfin_target : {w : List Bool | w.length = ∑ t : Fin M, ns t ∧
        ∃ blocks : (t : Fin M) → Fin (ns t) → Bool,
          w = cat blocks ∧
          ∀ t : Fin M,
            (Finset.univ.filter (fun i => blocks t i = true)).card = ⌈(ns t : ℝ) * p⌉₊ ∧
            ∀ m ≤ ns t, 0 ≤ ∑ j ∈ Finset.range m,
              if blocks t ⟨j % ns t, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (hns t))⟩
              then Real.logb 2 (3 / 2) else -1}.Finite := by
    refine Set.Finite.subset ((Finset.univ : Finset ((t : Fin M) → Fin (ns t) → Bool)).image cat).finite_toSet ?_
    rintro w ⟨_, blocks, rfl, _⟩
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨blocks, Finset.mem_univ _, rfl⟩)
  have hcard_ge : ((prodSet.card : ℕ) : ℝ) ≤
      ({w : List Bool | w.length = ∑ t : Fin M, ns t ∧
        ∃ blocks : (t : Fin M) → Fin (ns t) → Bool,
          w = cat blocks ∧
          ∀ t : Fin M,
            (Finset.univ.filter (fun i => blocks t i = true)).card = ⌈(ns t : ℝ) * p⌉₊ ∧
            ∀ m ≤ ns t, 0 ≤ ∑ j ∈ Finset.range m,
              if blocks t ⟨j % ns t, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (hns t))⟩
              then Real.logb 2 (3 / 2) else -1}.ncard : ℝ) := by
    have h1 : (prodSet.image cat).card = prodSet.card := Finset.card_image_of_injective _ hcat_inj
    have h2 := Set.ncard_le_ncard hsub hfin_target
    rw [Set.ncard_coe_finset, h1] at h2
    exact_mod_cast h2
  have hprod_card : ((prodSet.card : ℕ) : ℝ) = ∏ t : Fin M, ((goodBlock t).card : ℝ) := by
    dsimp only [prodSet]
    rw [Fintype.card_piFinset, Nat.cast_prod]
  have hblock_lb : ∀ t : Fin M,
      (2 : ℝ) ^ (H * (ns t : ℝ)) / (32 * ((ns t + 1 : ℕ) : ℝ) ^ 2) ≤ ((goodBlock t).card : ℝ) := by
    intro t
    have h1 := (classical_sym_part1 (ns t) (hns t)).2.2.2
    have hset_eq : (goodBlock t : Set (Fin (ns t) → Bool)) =
        {w : Fin (ns t) → Bool | (Finset.univ.filter (fun i => w i = true)).card = ⌈(ns t : ℝ) * p⌉₊ ∧
          ∀ m ≤ ns t, 0 ≤ ∑ j ∈ Finset.range m,
            if w ⟨j % ns t, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (hns t))⟩
            then Real.logb 2 (3 / 2) else -1} := by
      ext w; simp [goodBlock]
    rw [← hset_eq, Set.ncard_coe_finset] at h1
    exact h1
  calc ∏ t : Fin M, ((2 : ℝ) ^ (H * (ns t : ℝ)) / (32 * ((ns t + 1 : ℕ) : ℝ) ^ 2))
      ≤ ∏ t : Fin M, ((goodBlock t).card : ℝ) :=
        Finset.prod_le_prod₀ (fun t _ => by positivity) (fun t _ => hblock_lb t)
    _ = ((prodSet.card : ℕ) : ℝ) := hprod_card.symm
    _ ≤ _ := hcard_ge

private theorem classical_sym_part3 (J : ℕ → ℕ)
    (hJ : ∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k ≥ k0, (J (2 ^ (k + 1)) : ℝ) ≤ (k : ℝ) + ε * (k : ℝ))
    {h K : ℝ} (hh : 1 - binaryEntropy (Real.logb 3 2) < h) (hK : 0 < K) :
    ∃ X Y : ℕ, 1 ≤ Y ∧
      K * (X : ℝ) * (Y : ℝ) ^ (-h) <
        ({n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ j ≤ J X, Y < T3^[j] n}.ncard : ℝ) := by
  classical
  let H : ℝ := binaryEntropy (Real.logb 3 2)
  let p : ℝ := Real.logb 3 2
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH_gt : 1 - h < H := by linarith
  let δ : ℝ := H - (1 - h)
  have hδ_pos : 0 < δ := by linarith
  have hH_pos : 0 < H := by
    have h94 := classical_entropy_conditioning_copy_constants.1.1
    dsimp only [H]
    linarith
  let ε : ℝ := min (1 / 8) (δ / (4 * H))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨k0, hk0⟩ := hJ ε hε_pos
  let a : ℝ := (δ / 2) * Real.log 2 / 3
  have ha_pos : 0 < a := by positivity
  let Cbig : ℝ := 256 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ (2 * H)
  have hCbig_pos : 0 < Cbig := by positivity
  let k : ℕ := max (max k0 20) (⌈Cbig / a ^ 3⌉₊ + 1)
  have hk_ge_k0 : k0 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk_ge_20 : 20 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk_gt_big : Cbig / a ^ 3 < (k : ℝ) := by
    have h1 : Cbig / a ^ 3 ≤ (⌈Cbig / a ^ 3⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈Cbig / a ^ 3⌉₊ < k := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    have h3 : (⌈Cbig / a ^ 3⌉₊ : ℝ) < (k : ℝ) := by exact_mod_cast h2
    linarith
  let A := 2 ^ k
  let X := 2 ^ (k + 1)
  let Y := A - 1
  have hY_ge1 : 1 ≤ Y := by
    have : 2 ≤ 2 ^ k := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    dsimp only [Y, A]; omega
  let q : ℕ := J X - k
  have hq_le : (q : ℝ) ≤ ε * (k : ℝ) := by
    have hJ_le := hk0 k hk_ge_k0
    by_cases hJk : k ≤ J X
    · dsimp only [q]; rw [Nat.cast_sub hJk]; linarith
    · have : q = 0 := by dsimp only [q]; omega
      rw [this, Nat.cast_zero]; positivity
  let r : ℕ := 2 * q + 2
  have hr_lt : r + 3 ≤ k := by
    have hq_r : (q : ℝ) ≤ (1 / 8 : ℝ) * (k : ℝ) :=
      hq_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg k))
    have hk_r : (20 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_20
    have hr_r : ((r + 3 : ℕ) : ℝ) ≤ (k : ℝ) := by dsimp only [r]; push_cast; linarith
    exact_mod_cast hr_r
  let n := k - r
  have hn3 : 3 ≤ n := by omega
  have hlog32_gt_half : (1 / 2 : ℝ) < Real.logb 2 (3 / 2) := by
    have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) < 3 / 2 := by
      have hsq : ((2 : ℝ) ^ (1 / 2 : ℝ)) ^ (2 : ℕ) < (3 / 2 : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
      exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
    have h2 := Real.logb_lt_logb (b := 2) (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) h1
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
  let goodW : Finset (Fin n → Bool) := Finset.univ.filter fun w =>
    (Finset.univ.filter (fun i => w i = true)).card = ⌈(n : ℝ) * p⌉₊ ∧
    ∀ m ≤ n, 0 ≤ ∑ j ∈ Finset.range m,
      if w ⟨j % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3)⟩
      then Real.logb 2 (3 / 2) else -1
  let padW : (Fin n → Bool) → (Fin k → Bool) := fun w i =>
    if hi : i.val < r then true else w ⟨i.val - r, by omega⟩
  let startOf : (Fin n → Bool) → ℕ := fun w =>
    Classical.choose (T3_2adic_word_surj k (padW w)) + 2 ^ k
  have hstart_spec : ∀ w : Fin n → Bool,
      A ≤ startOf w ∧ startOf w < X ∧
      ∀ i : Fin k, (T3^[i.val] (startOf w)) % 2 = if padW w i then 1 else 0 := by
    intro w
    have hs := Classical.choose_spec (T3_2adic_word_surj k (padW w))
    refine ⟨by dsimp only [startOf, A]; omega, by dsimp only [startOf, X]; rw [pow_succ']; omega,
      fun i => by simpa [startOf] using hs.2 1 i⟩
  have hstart_inj : Function.Injective startOf := by
    intro w1 w2 heq
    funext j
    have h1 := (hstart_spec w1).2.2 ⟨r + j.val, by omega⟩
    have h2 := (hstart_spec w2).2.2 ⟨r + j.val, by omega⟩
    rw [heq] at h1
    have hpad1 : padW w1 ⟨r + j.val, by omega⟩ = w1 j := by
      dsimp only [padW]; rw [dif_neg (by omega)]; congr 1; apply Fin.ext; dsimp only; omega
    have hpad2 : padW w2 ⟨r + j.val, by omega⟩ = w2 j := by
      dsimp only [padW]; rw [dif_neg (by omega)]; congr 1; apply Fin.ext; dsimp only; omega
    rw [hpad1] at h1; rw [hpad2] at h2
    have hite := h1.symm.trans h2
    cases hw1 : w1 j <;> cases hw2 : w2 j <;> simp [hw1, hw2] at hite ⊢
  have hstart_good : ∀ w ∈ goodW, 1 ≤ startOf w ∧ startOf w ≤ X ∧ ∀ j ≤ J X, Y < T3^[j] (startOf w) := by
    intro w hw
    have hw_spec := (Finset.mem_filter.mp hw).2
    obtain ⟨hgeA, hltX, hpar⟩ := hstart_spec w
    refine ⟨by omega, hltX.le, fun j hj => ?_⟩
    have hsurp_ge : ∀ t ≤ k,
        (if t ≤ r then (t : ℝ) * Real.logb 2 (3 / 2) else (r : ℝ) * Real.logb 2 (3 / 2)) ≤
          ∑ i ∈ Finset.range t, if (T3^[i] (startOf w)) % 2 = 1 then Real.logb 2 (3 / 2) else -1 := by
      intro t ht
      let f : ℕ → ℝ := fun i =>
        if hi : i < r then Real.logb 2 (3 / 2)
        else if hi2 : i < k then
          if w ⟨i - r, by omega⟩ then Real.logb 2 (3 / 2) else -1
        else 0
      have hpar_eq : ∀ i ∈ Finset.range t,
          (if (T3^[i] (startOf w)) % 2 = 1 then Real.logb 2 (3 / 2) else -1) = f i := by
        intro i hi
        have hlt : i < k := by have := Finset.mem_range.mp hi; omega
        have hp := hpar ⟨i, hlt⟩
        dsimp only [f]
        by_cases hir : i < r
        · have hpw : padW w ⟨i, hlt⟩ = true := by dsimp only [padW]; rw [dif_pos hir]
          rw [dif_pos hir, hp, hpw]; simp
        · have hpw : padW w ⟨i, hlt⟩ = w ⟨i - r, by omega⟩ := by dsimp only [padW]; rw [dif_neg hir]
          rw [dif_neg hir, dif_pos hlt, hp, hpw]
          cases w ⟨i - r, by omega⟩ <;> simp
      rw [Finset.sum_congr rfl hpar_eq]
      by_cases htr : t ≤ r
      · rw [if_pos htr]
        have hall : ∀ i ∈ Finset.range t, f i = Real.logb 2 (3 / 2) := by
          intro i hi
          dsimp only [f]; rw [dif_pos (lt_of_lt_of_le (Finset.mem_range.mp hi) htr)]
        rw [Finset.sum_congr rfl hall, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · rw [if_neg htr]
        have hsum_split : ∑ i ∈ Finset.range t, f i =
            (r : ℝ) * Real.logb 2 (3 / 2) +
            ∑ i ∈ Finset.range (t - r),
              (if w ⟨i % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3)⟩
                then Real.logb 2 (3 / 2) else -1) := by
          have h1 : ∀ (g : ℕ → ℝ), ∑ i ∈ Finset.range t, g i =
              (∑ i ∈ Finset.range r, g i) + ∑ i ∈ Finset.range (t - r), g (r + i) := by
            intro g
            have h0 := Finset.sum_range_add g r (t - r)
            rwa [show r + (t - r) = t by omega] at h0
          rw [h1 f]
          congr 1
          · have : ∀ i ∈ Finset.range r, f i = Real.logb 2 (3 / 2) := fun i hi => by
              dsimp only [f]; rw [dif_pos (Finset.mem_range.mp hi)]
            rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          · refine Finset.sum_congr rfl fun i hi => ?_
            have hilt : i < t - r := Finset.mem_range.mp hi
            have hin : i < n := by omega
            dsimp only [f]
            rw [dif_neg (by omega), dif_pos (by omega)]
            have hsub : r + i - r = i := by omega
            have hmod : i % n = i := Nat.mod_eq_of_lt hin
            simp [hsub, hmod]
        rw [hsum_split]
        linarith [hw_spec.2 (t - r) (by omega)]
    by_cases hjk : j ≤ k
    · have hnn : 0 ≤ ∑ i ∈ Finset.range j,
          if (T3^[i] (startOf w)) % 2 = 1 then Real.logb 2 (3 / 2) else -1 := by
        have hs := hsurp_ge j hjk
        split_ifs at hs
        · exact le_trans (mul_nonneg (Nat.cast_nonneg j) (by linarith)) hs
        · exact le_trans (mul_nonneg (Nat.cast_nonneg r) (by linarith)) hs
      have hge := T3_orbit_ge_two_pow_surplus (startOf w) j
      have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (∑ i ∈ Finset.range j,
          if (T3^[i] (startOf w)) % 2 = 1 then Real.logb 2 (3 / 2) else -1) :=
        Real.one_le_rpow (by norm_num) hnn
      have hge_s : (startOf w : ℝ) ≤ (T3^[j] (startOf w) : ℝ) := by
        have := mul_le_mul_of_nonneg_left h2ge1 (Nat.cast_nonneg (α := ℝ) (startOf w))
        linarith
      have hge_nat : startOf w ≤ T3^[j] (startOf w) := by exact_mod_cast hge_s
      omega
    · have hsurp_k : (q : ℝ) ≤ ∑ i ∈ Finset.range k,
          if (T3^[i] (startOf w)) % 2 = 1 then Real.logb 2 (3 / 2) else -1 := by
        have hs := hsurp_ge k le_rfl
        rw [if_neg (by omega)] at hs
        have hrq : (q : ℝ) ≤ (r : ℝ) * Real.logb 2 (3 / 2) := by
          dsimp only [r]; push_cast; nlinarith
        linarith
      have hTk_ge : 2 ^ q * startOf w ≤ T3^[k] (startOf w) := by
        have hge := T3_orbit_ge_two_pow_surplus (startOf w) k
        have h2q : ((2 ^ q : ℕ) : ℝ) ≤ (2 : ℝ) ^ (∑ i ∈ Finset.range k,
            if (T3^[i] (startOf w)) % 2 = 1 then Real.logb 2 (3 / 2) else -1) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsurp_k
        have hmul := mul_le_mul_of_nonneg_left h2q (Nat.cast_nonneg (α := ℝ) (startOf w))
        have hr : ((2 ^ q * startOf w : ℕ) : ℝ) ≤ (T3^[k] (startOf w) : ℝ) := by
          rw [Nat.cast_mul, mul_comm]; linarith
        exact_mod_cast hr
      have hbuf := halving_buffer_preserves_height T3 T3_halving_bound (startOf w) k q hTk_ge
        (j - k) (by dsimp only [q]; omega)
      rw [show k + (j - k) = j by omega] at hbuf
      have h1 : 1 ≤ 2 ^ (q - (j - k)) := Nat.two_pow_pos _
      have h2 : startOf w ≤ T3^[j] (startOf w) :=
        le_trans (Nat.le_mul_of_pos_left _ h1) hbuf
      omega
  refine ⟨X, Y, hY_ge1, ?_⟩
  have hcard_target : ((goodW.card : ℕ) : ℝ) ≤
      ({n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ j ≤ J X, Y < T3^[j] n}.ncard : ℝ) := by
    have hsub : ((goodW.image startOf) : Set ℕ) ⊆
        {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ j ≤ J X, Y < T3^[j] n} := by
      intro m hm
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm)
      exact hstart_good w hw
    have hfin : {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ j ≤ J X, Y < T3^[j] n}.Finite :=
      (Finset.Icc 1 X).finite_toSet.subset fun m hm => Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm.1, hm.2.1⟩)
    have hle := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hstart_inj] at hle
    exact_mod_cast hle
  have hgoodW_lb : (2 : ℝ) ^ (H * (n : ℝ)) / (32 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ ((goodW.card : ℕ) : ℝ) := by
    have h1 := (classical_sym_part1 n hn3).2.2.2
    have hset_eq : (goodW : Set (Fin n → Bool)) =
        {w : Fin n → Bool | (Finset.univ.filter (fun i => w i = true)).card = ⌈(n : ℝ) * p⌉₊ ∧
          ∀ m ≤ n, 0 ≤ ∑ j ∈ Finset.range m,
            if w ⟨j % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn3)⟩
            then Real.logb 2 (3 / 2) else -1} := by
      ext w; simp [goodW]
    rw [← hset_eq, Set.ncard_coe_finset] at h1
    have hnk : ((n + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ k + 1)
    have hden : 32 * ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 32 * ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
    exact (div_le_div_of_nonneg_left (Real.rpow_pos_of_pos (by norm_num) _).le (by positivity) hden).trans h1
  have hY_ge_half : (2 : ℝ) ^ (k - 1) ≤ (Y : ℝ) := by
    have : 2 ^ (k - 1) ≤ Y := by
      have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        obtain ⟨m, hm⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
        rw [hm, Nat.add_sub_cancel, pow_succ']
      have hge2 : 1 ≤ 2 ^ (k - 1) := Nat.two_pow_pos _
      dsimp only [Y, A]; omega
    exact_mod_cast this
  have hKXY_le : K * (X : ℝ) * (Y : ℝ) ^ (-h) ≤
      2 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ ((1 - h) * (k : ℝ)) := by
    have hh_pos : 0 < h := by
      have hH_lt1 : H < 1 := by
        have := classical_entropy_conditioning_copy_constants.1.2
        dsimp only [H]; linarith
      linarith
    have hX_eq : (X : ℝ) = 2 * (2 : ℝ) ^ (k : ℝ) := by
      dsimp only [X]; rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ', Real.rpow_natCast]
    have hY_pow : (Y : ℝ) ^ (-h) ≤ (2 : ℝ) ^ h * (2 : ℝ) ^ (-h * (k : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (z := -h) (pow_pos (by norm_num) (k - 1)) hY_ge_half (by linarith)
      have h2 : ((2 : ℝ) ^ (k - 1)) ^ (-h) = (2 : ℝ) ^ h * (2 : ℝ) ^ (-h * (k : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) (k - 1), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
      linarith
    calc K * (X : ℝ) * (Y : ℝ) ^ (-h)
        ≤ K * (2 * (2 : ℝ) ^ (k : ℝ)) * ((2 : ℝ) ^ h * (2 : ℝ) ^ (-h * (k : ℝ))) := by
          rw [hX_eq]; exact mul_le_mul_of_nonneg_left hY_pow (by positivity)
      _ = 2 * K * (2 : ℝ) ^ h * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-h * (k : ℝ))) := by ring
      _ = 2 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ ((1 - h) * (k : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 2; ring
  have hHn_ge : (H - δ / 2) * (k : ℝ) - 2 * H ≤ H * (n : ℝ) := by
    have hr_le : (r : ℝ) ≤ 2 * ε * (k : ℝ) + 2 := by dsimp only [r]; push_cast; linarith
    have h2εH : 2 * ε * H ≤ δ / 2 := by
      have h1 : ε ≤ δ / (4 * H) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hH_pos.le
      rw [div_mul_eq_mul_div] at h2
      have h3 : δ * H / (4 * H) = δ / 4 := by field_simp [hH_pos.ne']
      calc 2 * ε * H = 2 * (ε * H) := by ring
        _ ≤ 2 * (δ / 4) := by linarith
        _ = δ / 2 := by ring
    have hHr_le : H * (r : ℝ) ≤ (δ / 2) * (k : ℝ) + 2 * H := by
      calc H * (r : ℝ) ≤ H * (2 * ε * (k : ℝ) + 2) := mul_le_mul_of_nonneg_left hr_le hH_pos.le
        _ = (2 * ε * H) * (k : ℝ) + 2 * H := by ring
        _ ≤ (δ / 2) * (k : ℝ) + 2 * H := by
            linarith [mul_le_mul_of_nonneg_right h2εH (Nat.cast_nonneg (α := ℝ) k)]
    have hn_eq : (n : ℝ) = (k : ℝ) - (r : ℝ) := by dsimp only [n]; rw [Nat.cast_sub (by omega)]
    rw [hn_eq, mul_sub, sub_mul]; linarith
  have h2_gap : Cbig * ((k : ℝ) ^ 2) < (2 : ℝ) ^ ((δ / 2) * (k : ℝ)) := by
    have hexp_ge : (a * (k : ℝ)) ^ 3 ≤ (2 : ℝ) ^ ((δ / 2) * (k : ℝ)) := by
      have h1 : a * (k : ℝ) ≤ Real.exp (a * (k : ℝ)) := by linarith [Real.add_one_le_exp (a * (k : ℝ))]
      have h2 : (a * (k : ℝ)) ^ 3 ≤ Real.exp ((3 : ℝ) * (a * (k : ℝ))) := by
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) h1 3
      have h3 : (3 : ℝ) * (a * (k : ℝ)) = (δ / 2) * (k : ℝ) * Real.log 2 := by
        dsimp only [a]; ring
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2), ← h3]; exact h2
    have hlt : Cbig * (k : ℝ) ^ 2 < (a * (k : ℝ)) ^ 3 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have h1 : Cbig < (k : ℝ) * a ^ 3 := (div_lt_iff₀ (pow_pos ha_pos 3)).mp hk_gt_big
      calc Cbig * (k : ℝ) ^ 2
          < ((k : ℝ) * a ^ 3) * (k : ℝ) ^ 2 := mul_lt_mul_of_pos_right h1 (pow_pos hk_pos 2)
        _ = (a * (k : ℝ)) ^ 3 := by ring
    linarith
  have hk1_sq : ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 4 * (k : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    push_cast; nlinarith
  have hstrict : 2 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ ((1 - h) * (k : ℝ)) <
      (2 : ℝ) ^ (H * (n : ℝ)) / (32 * ((k + 1 : ℕ) : ℝ) ^ 2) := by
    rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 32 * ((k + 1 : ℕ) : ℝ) ^ 2)]
    have hpow_ge : (2 : ℝ) ^ ((1 - h) * (k : ℝ)) * (2 : ℝ) ^ ((δ / 2) * (k : ℝ)) ≤
        (2 : ℝ) ^ (H * (n : ℝ)) * (2 : ℝ) ^ (2 * H) := by
      rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      dsimp only [δ]; linarith
    have hmul1 : (2 * K * (2 : ℝ) ^ h * (32 * ((k + 1 : ℕ) : ℝ) ^ 2)) * (2 : ℝ) ^ (2 * H) ≤
        Cbig * (k : ℝ) ^ 2 := by
      have hle := mul_le_mul_of_nonneg_left hk1_sq (by positivity :
        0 ≤ 64 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ (2 * H))
      calc (2 * K * (2 : ℝ) ^ h * (32 * ((k + 1 : ℕ) : ℝ) ^ 2)) * (2 : ℝ) ^ (2 * H)
          = (64 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ (2 * H)) * ((k + 1 : ℕ) : ℝ) ^ 2 := by ring
        _ ≤ (64 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ (2 * H)) * (4 * (k : ℝ) ^ 2) := hle
        _ = Cbig * (k : ℝ) ^ 2 := by dsimp only [Cbig]; ring
    have hmul2 : (2 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ ((1 - h) * (k : ℝ)) * (32 * ((k + 1 : ℕ) : ℝ) ^ 2)) *
          (2 : ℝ) ^ (2 * H) <
        (2 : ℝ) ^ ((1 - h) * (k : ℝ)) * (2 : ℝ) ^ ((δ / 2) * (k : ℝ)) := by
      have hpos1 : 0 < (2 : ℝ) ^ ((1 - h) * (k : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      calc (2 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ ((1 - h) * (k : ℝ)) * (32 * ((k + 1 : ℕ) : ℝ) ^ 2)) *
              (2 : ℝ) ^ (2 * H)
          = (2 : ℝ) ^ ((1 - h) * (k : ℝ)) *
              ((2 * K * (2 : ℝ) ^ h * (32 * ((k + 1 : ℕ) : ℝ) ^ 2)) * (2 : ℝ) ^ (2 * H)) := by ring
        _ ≤ (2 : ℝ) ^ ((1 - h) * (k : ℝ)) * (Cbig * (k : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hmul1 hpos1.le
        _ < (2 : ℝ) ^ ((1 - h) * (k : ℝ)) * (2 : ℝ) ^ ((δ / 2) * (k : ℝ)) :=
            mul_lt_mul_of_pos_left h2_gap hpos1
    have h2H_pos : 0 < (2 : ℝ) ^ (2 * H) := Real.rpow_pos_of_pos (by norm_num) _
    exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hmul2 hpow_ge) h2H_pos.le
  linarith

/-- **Theorem 14(a) Classical Symbolic Window Entropy, Multi-Block Concatenation, and `T_3` Deadline Wall
(Paper 4, Theorem 14(a), classical — 100% unconditional in Lean 4):**
With `H := binaryEntropy (Real.logb 3 2)`:
1. *Single-block entropy lower bound:* For every `n ≥ 3`, setting `k := ⌈n · log_3 2⌉₊`, there are
   at least `2^{H n} / (32 (n + 1)^2)` parity words of length `n` with `k` odd steps (shared product
   `3^k`), all prefix surpluses `≥ 0`, and final surplus in `[0, log_2 3)`.
2. *Multi-block concatenation:* For any finite tuple of block lengths `ns : Fin M → ℕ` (`∀ t, 3 ≤ ns t`),
   concatenating one nonnegative-prefix bounded-surplus block per `t` produces at least
   `∏ t, 2^{H · ns t} / (32 (ns t + 1)^2)` distinct words of length `∑ t, ns t`.
3. *One-sided `T_3` deadline-wall obstruction:* For every deadline `J : ℕ → ℕ` with
   `J(2^{k+1}) = k + o(k)`, every `h > 1 - H`, and every `K > 0`, there exist `X, Y : ℕ` (`Y ≥ 1`)
   with `K · X · Y^{-h} < #{1 ≤ n ≤ X : ∀ j ≤ J X, Y < T3^[j] n}` (a one-sided obstruction on the
   proved range `h > 1 - H`, without asserting optimality across all deadlines). -/
theorem classical_symbolic_entropy_and_deadline_wall :
    let H : ℝ := binaryEntropy (Real.logb 3 2)
    (∀ (n : ℕ) (hn : 3 ≤ n),
      let k : ℕ := ⌈(n : ℝ) * Real.logb 3 2⌉₊
      k ≤ n ∧
      0 ≤ (k : ℝ) * Real.logb 2 (3 / 2) + ((n - k : ℕ) : ℝ) * (-1) ∧
      (k : ℝ) * Real.logb 2 (3 / 2) + ((n - k : ℕ) : ℝ) * (-1) < Real.logb 2 3 ∧
      (2 : ℝ) ^ (H * (n : ℝ)) / (32 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        ({w : Fin n → Bool | (Finset.univ.filter (fun i => w i = true)).card = k ∧
          ∀ m ≤ n, 0 ≤ ∑ j ∈ Finset.range m,
            if w ⟨j % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn)⟩ then Real.logb 2 (3 / 2) else -1}.ncard : ℝ)) ∧
    (∀ (M : ℕ) (ns : Fin M → ℕ) (hns : ∀ t : Fin M, 3 ≤ ns t),
      ∏ t : Fin M, ((2 : ℝ) ^ (H * (ns t : ℝ)) / (32 * ((ns t + 1 : ℕ) : ℝ) ^ 2)) ≤
        ({w : List Bool | w.length = ∑ t : Fin M, ns t ∧
          ∃ blocks : (t : Fin M) → Fin (ns t) → Bool,
            w = (List.ofFn fun t => List.ofFn (blocks t)).flatten ∧
            ∀ t : Fin M,
              (Finset.univ.filter (fun i => blocks t i = true)).card = ⌈(ns t : ℝ) * Real.logb 3 2⌉₊ ∧
              ∀ m ≤ ns t, 0 ≤ ∑ j ∈ Finset.range m,
                if blocks t ⟨j % ns t, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (hns t))⟩
                then Real.logb 2 (3 / 2) else -1}.ncard : ℝ)) ∧
    (∀ (J : ℕ → ℕ), (∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k ≥ k0, (J (2 ^ (k + 1)) : ℝ) ≤ (k : ℝ) + ε * (k : ℝ)) →
      ∀ {h K : ℝ}, 1 - H < h → 0 < K →
        ∃ X Y : ℕ, 1 ≤ Y ∧
          K * (X : ℝ) * (Y : ℝ) ^ (-h) <
            ({n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ j ≤ J X, Y < T3^[j] n}.ncard : ℝ)) := by
  intro H
  exact ⟨classical_sym_part1, classical_sym_part2,
    fun J hJ _ _ hh hK => classical_sym_part3 J hJ hh hK⟩

/-! ## Decimal Theorem 14(a): 6-Cycle Basis Rounding, Rotation, Padding, Multi-Block, & `T_10` Deadline Wall -/

private theorem decWalkEnd_append (s : Fin 5) (w1 w2 : List Bool) :
    decWalkEnd s (w1 ++ w2) = decWalkEnd (decWalkEnd s w1) w2 := by
  induction w1 generalizing s with
  | nil => rfl
  | cons b ws ih => exact ih (decStepChart s b)

private theorem decWordSurplus_append (s : Fin 5) (w1 w2 : List Bool) :
    decWordSurplus s (w1 ++ w2) = decWordSurplus s w1 + decWordSurplus (decWalkEnd s w1) w2 := by
  induction w1 generalizing s with
  | nil => simp [decWordSurplus, decWalkEnd]
  | cons b ws ih =>
    simp only [List.cons_append, decWordSurplus, decWalkEnd, ih (decStepChart s b)]
    ring

private theorem decWordProd_append (s : Fin 5) (w1 w2 : List Bool) :
    decWordProd s (w1 ++ w2) = decWordProd s w1 * decWordProd (decWalkEnd s w1) w2 := by
  induction w1 generalizing s with
  | nil => simp [decWordProd, decWalkEnd]
  | cons b ws ih =>
    simp only [List.cons_append, decWordProd, decWalkEnd, ih (decStepChart s b)]
    ring

private theorem decWordSurplus_eq_edgeCount (s : Fin 5) (w : List Bool) :
    decWordSurplus s w =
      ∑ u : Fin 5, ((decWalkEdgeCount s u false w : ℝ) * (-1) +
        (decWalkEdgeCount s u true w : ℝ) * Real.logb 2 ((decDigit u : ℝ) / 2)) := by
  induction w generalizing s with
  | nil => simp [decWordSurplus, decWalkEdgeCount]
  | cons b ws ih =>
    simp only [decWordSurplus, decWalkEdgeCount, ih (decStepChart s b)]
    have hsplit : ∑ u : Fin 5,
          ((((if s = u ∧ b = false then 1 else 0) + decWalkEdgeCount (decStepChart s b) u false ws : ℕ) : ℝ) * (-1) +
          (((if s = u ∧ b = true then 1 else 0) + decWalkEdgeCount (decStepChart s b) u true ws : ℕ) : ℝ) *
            Real.logb 2 ((decDigit u : ℝ) / 2)) =
        (∑ u : Fin 5,
          ((if s = u ∧ b = false then (1 : ℝ) else 0) * (-1) +
            (if s = u ∧ b = true then (1 : ℝ) else 0) * Real.logb 2 ((decDigit u : ℝ) / 2))) +
        (∑ u : Fin 5,
          ((decWalkEdgeCount (decStepChart s b) u false ws : ℝ) * (-1) +
            (decWalkEdgeCount (decStepChart s b) u true ws : ℝ) * Real.logb 2 ((decDigit u : ℝ) / 2))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun u _ => ?_
      push_cast
      cases b <;> by_cases hsu : s = u <;> simp [hsu] <;> ring
    rw [hsplit]
    congr 1
    rw [Finset.sum_eq_single s]
    · cases b <;> simp
    · intro u _ hus; simp [hus.symm]
    · intro h; exact absurd (Finset.mem_univ s) h

private theorem decWordProd_eq_edgeCount (s : Fin 5) (w : List Bool) :
    decWordProd s w = ∏ u : Fin 5, (decDigit u) ^ (decWalkEdgeCount s u true w) := by
  induction w generalizing s with
  | nil => simp [decWordProd, decWalkEdgeCount]
  | cons b ws ih =>
    simp only [decWordProd, decWalkEdgeCount, ih (decStepChart s b)]
    have hsplit : ∏ u : Fin 5, (decDigit u) ^
          ((if s = u ∧ b = true then 1 else 0) + decWalkEdgeCount (decStepChart s b) u true ws) =
        (∏ u : Fin 5, (decDigit u) ^ (if s = u ∧ b = true then 1 else 0)) *
        (∏ u : Fin 5, (decDigit u) ^ (decWalkEdgeCount (decStepChart s b) u true ws)) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => pow_add _ _ _
    rw [hsplit]
    congr 1
    rw [Finset.prod_eq_single s]
    · cases b <;> simp
    · intro u _ hus; simp [hus.symm]
    · intro h; exact absurd (Finset.mem_univ s) h

private def decPrePath (c : Fin 5) : List Bool :=
  match c.val with
  | 0 => []
  | 1 => [true, false, false, false]
  | 2 => [true, false, false]
  | 3 => [true]
  | _ => [true, false]

private def decSufPath (c : Fin 5) : List Bool :=
  match c.val with
  | 0 => []
  | 1 => [false, true]
  | 2 => [true]
  | 3 => [true]
  | _ => [false, true]

private def decLoop030 : ℕ → List Bool
  | 0 => []
  | p + 1 => true :: true :: decLoop030 p

private theorem decLoop030_props (p : ℕ) :
    (decLoop030 p).length = 2 * p ∧
    decWalkEnd 0 (decLoop030 p) = 0 ∧
    decWordSurplus 0 (decLoop030 p) = (p : ℝ) * Real.logb 2 (15 / 4) ∧
    ∀ j ≤ 2 * p, 0 ≤ decWordSurplus 0 ((decLoop030 p).take j) := by
  have hlog52_pos : 0 < Real.logb 2 (5 / 2) := Real.logb_pos (by norm_num) (by norm_num)
  have hlog32_pos : 0 < Real.logb 2 (3 / 2) := Real.logb_pos (by norm_num) (by norm_num)
  have hlog154 : Real.logb 2 (5 / 2) + Real.logb 2 (3 / 2) = Real.logb 2 (15 / 4) := by
    rw [← Real.logb_mul (by norm_num) (by norm_num)]; norm_num
  have hstep_end : decStepChart (decStepChart 0 true) true = 0 := by decide
  have hstep_d0 : (decDigit 0 : ℝ) / 2 = 5 / 2 := by unfold decDigit; norm_num
  have hstep_d3 : (decDigit (decStepChart 0 true) : ℝ) / 2 = 3 / 2 := by
    have : decStepChart 0 true = 3 := by decide
    rw [this]; unfold decDigit; norm_num
  induction p with
  | zero =>
    refine ⟨rfl, rfl, by simp [decLoop030, decWordSurplus], fun j hj => ?_⟩
    simp [decLoop030, decWordSurplus]
  | succ p ih =>
    obtain ⟨hlen, hend, hsurp, hpre⟩ := ih
    have h1 : (decLoop030 (p + 1)).length = 2 * (p + 1) := by
      simp [decLoop030, hlen]; omega
    have h2 : decWalkEnd 0 (decLoop030 (p + 1)) = 0 := by
      simp only [decLoop030, decWalkEnd, hstep_end]; exact hend
    have h3 : decWordSurplus 0 (decLoop030 (p + 1)) = ((p + 1 : ℕ) : ℝ) * Real.logb 2 (15 / 4) := by
      simp only [decLoop030, decWordSurplus, hstep_end, hstep_d0, hstep_d3, ↓reduceIte, hsurp]
      push_cast; linarith
    refine ⟨h1, h2, h3, fun j hj => ?_⟩
    match j with
    | 0 => simp [decWordSurplus]
    | 1 => simp [decLoop030, decWordSurplus, hstep_d0]; exact hlog52_pos.le
    | j' + 2 =>
      simp only [decLoop030, List.take_succ_cons, decWordSurplus, hstep_end, hstep_d0, hstep_d3, ↓reduceIte]
      have := hpre j' (by omega)
      linarith

private theorem decWordSurplus_ge_neg_len (s : Fin 5) (w : List Bool) :
    -(w.length : ℝ) ≤ decWordSurplus s w := by
  induction w generalizing s with
  | nil => simp [decWordSurplus]
  | cons b ws ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, decWordSurplus]
    have hstep : (-1 : ℝ) ≤ if b then Real.logb 2 ((decDigit s : ℝ) / 2) else -1 := by
      cases b
      · simp
      · simp only [↓reduceIte]
        have hd1 : (1 : ℝ) ≤ (decDigit s : ℝ) := by unfold decDigit; fin_cases s <;> norm_num
        have hhalf : (2 : ℝ) ^ (-1 : ℝ) ≤ (decDigit s : ℝ) / 2 := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_one, inv_eq_one_div]; linarith
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) hhalf
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    linarith [ih (decStepChart s b)]

private theorem decWordSurplus_le_three_len (s : Fin 5) (w : List Bool) :
    decWordSurplus s w ≤ 3 * (w.length : ℝ) := by
  induction w generalizing s with
  | nil => simp [decWordSurplus]
  | cons b ws ih =>
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, decWordSurplus]
    have hstep : (if b then Real.logb 2 ((decDigit s : ℝ) / 2) else -1) ≤ 3 := by
      cases b
      · norm_num
      · simp only [↓reduceIte]
        have hd9 : (decDigit s : ℝ) ≤ 9 := by unfold decDigit; fin_cases s <;> norm_num
        have hlt8 : (decDigit s : ℝ) / 2 ≤ (2 : ℝ) ^ (3 : ℝ) := by norm_num; linarith
        have hdpos : (0 : ℝ) < (decDigit s : ℝ) / 2 := by unfold decDigit; fin_cases s <;> norm_num
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) hdpos hlt8
        rwa [Real.logb_rpow (by norm_num) (by norm_num)] at this
    linarith [ih (decStepChart s b)]

private theorem decDigit_pos (c : Fin 5) : (0 : ℝ) < (decDigit c : ℝ) / 2 := by
  unfold decDigit; fin_cases c <;> norm_num

private theorem decDigit_odd (c : Fin 5) : decDigit c % 2 = 1 := by
  unfold decDigit; fin_cases c <;> decide

private theorem mod10_eq_decDigit {m : ℕ} {c : Fin 5} (hodd : m % 2 = 1) (hmod5 : m % 5 = c.val) :
    m % 10 = decDigit c := by
  unfold decDigit; fin_cases c <;> simp at hmod5 ⊢ <;> omega

private theorem T10_2adic_word_surj (w : List Bool) :
    ∀ s : Fin 5, ∃ n0 : ℕ, n0 < 5 * 2 ^ w.length ∧ n0 % 5 = s.val ∧
      ∀ (a : ℕ) (i : ℕ) (hi : i < w.length),
        (T10^[i] (n0 + a * (5 * 2 ^ w.length))) % 2 = (if w[i] then 1 else 0) ∧
        (T10^[i] (n0 + a * (5 * 2 ^ w.length))) % 5 = (decWalkEnd s (w.take i)).val := by
  induction w with
  | nil =>
    intro s
    exact ⟨s.val, by simpa using s.isLt, Nat.mod_eq_of_lt s.isLt, fun _ i hi => by simp at hi⟩
  | cons b ws ih =>
    intro s
    obtain ⟨m0, hm0_lt, hm0_5, hm0_spec⟩ := ih (decStepChart s b)
    cases b with
    | false =>
      have hev_end : (decStepChart s false).val = (3 * s.val) % 5 := rfl
      refine ⟨2 * m0, by simp only [List.length_cons, pow_succ']; omega, ?_, fun a i hi => ?_⟩
      · rw [Nat.mul_mod, hm0_5, hev_end]; have := s.isLt; omega
      · cases i with
        | zero =>
          simp only [Function.iterate_zero_apply, List.getElem_cons_zero, Bool.false_eq_true,
            ↓reduceIte, List.take_zero, decWalkEnd, List.length_cons]
          have h5 : (2 * m0) % 5 = s.val := by rw [Nat.mul_mod, hm0_5, hev_end]; have := s.isLt; omega
          have h2pow : a * (5 * 2 ^ (ws.length + 1)) = 2 * (a * (5 * 2 ^ ws.length)) := by
            rw [pow_succ']; ring
          have h5pow : a * (5 * 2 ^ (ws.length + 1)) = 5 * (a * 2 ^ (ws.length + 1)) := by ring
          exact ⟨by rw [h2pow]; omega, by rw [h5pow]; omega⟩
        | succ j =>
          simp only [Function.iterate_succ_apply, List.getElem_cons_succ, List.take_succ_cons, decWalkEnd]
          have hstep : T10 (2 * m0 + a * (5 * 2 ^ (ws.length + 1))) = m0 + a * (5 * 2 ^ ws.length) := by
            have h2pow : a * (5 * 2 ^ (ws.length + 1)) = 2 * (a * (5 * 2 ^ ws.length)) := by
              rw [pow_succ']; ring
            unfold T10
            rw [h2pow, if_pos (by omega)]; omega
          simpa only [List.length_cons, hstep] using hm0_spec a j (by simp at hi; omega)
    | true =>
      let k := ws.length
      have hpow_pos : 0 < 2 ^ (k + 1) := Nat.two_pow_pos (k + 1)
      have h5pow_pos : 0 < 5 * 2 ^ (k + 1) := by omega
      have hd_odd : decDigit s % 2 = 1 := decDigit_odd s
      have hcop_d : Nat.Coprime (decDigit s) (2 ^ (k + 1)) :=
        (by unfold decDigit; fin_cases s <;> decide : Nat.Coprime (decDigit s) 2).pow_right (k + 1)
      have hmul_inj : Function.Injective (fun x : Fin (2 ^ (k + 1)) =>
          (⟨(decDigit s * x.val) % 2 ^ (k + 1), Nat.mod_lt _ hpow_pos⟩ : Fin (2 ^ (k + 1)))) := by
        intro x1 x2 h
        have hmod : decDigit s * x1.val ≡ decDigit s * x2.val [MOD 2 ^ (k + 1)] := congrArg Fin.val h
        have hx := Nat.ModEq.cancel_left_of_coprime hcop_d.symm hmod
        exact Fin.ext (by
          change x1.val % 2 ^ (k + 1) = x2.val % 2 ^ (k + 1) at hx
          rwa [Nat.mod_eq_of_lt x1.isLt, Nat.mod_eq_of_lt x2.isLt] at hx)
      have hmul_surj := Finite.injective_iff_surjective.mp hmul_inj
      let m2 := m0 % 2 ^ k
      let tgt : ℕ := (2 * m2 + 2 ^ (k + 1) - 1) % 2 ^ (k + 1)
      obtain ⟨r0f, hr0f⟩ := hmul_surj ⟨tgt, Nat.mod_lt _ hpow_pos⟩
      -- CRT on `Fin (5 * 2^(k+1)) ≃ Fin 5 × Fin (2^(k+1))`
      have hcop5 : Nat.Coprime 5 (2 ^ (k + 1)) := (by decide : Nat.Coprime 5 2).pow_right (k + 1)
      have hcrt_inj : Function.Injective (fun x : Fin (5 * 2 ^ (k + 1)) =>
          ((⟨x.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5),
           (⟨x.val % 2 ^ (k + 1), Nat.mod_lt _ hpow_pos⟩ : Fin (2 ^ (k + 1))))) := by
        intro x1 x2 h
        have h1 : x1.val ≡ x2.val [MOD 5] := congrArg (fun p : Fin 5 × Fin (2 ^ (k + 1)) => p.1.val) h
        have h2 : x1.val ≡ x2.val [MOD 2 ^ (k + 1)] := congrArg (fun p : Fin 5 × Fin (2 ^ (k + 1)) => p.2.val) h
        have h12 : x1.val ≡ x2.val [MOD 5 * 2 ^ (k + 1)] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop5).mp ⟨h1, h2⟩
        exact Fin.ext (by
          change x1.val % (5 * 2 ^ (k + 1)) = x2.val % (5 * 2 ^ (k + 1)) at h12
          rwa [Nat.mod_eq_of_lt x1.isLt, Nat.mod_eq_of_lt x2.isLt] at h12)
      have hcrt_surj : Function.Surjective (fun x : Fin (5 * 2 ^ (k + 1)) =>
          ((⟨x.val % 5, Nat.mod_lt _ (by decide)⟩ : Fin 5),
           (⟨x.val % 2 ^ (k + 1), Nat.mod_lt _ hpow_pos⟩ : Fin (2 ^ (k + 1))))) :=
        ((Fintype.bijective_iff_injective_and_card _).mpr
          ⟨hcrt_inj, by simp [Fintype.card_prod]⟩).2
      obtain ⟨n0f, hn0f⟩ := hcrt_surj (s, r0f)
      have hn0_5 : n0f.val % 5 = s.val := congrArg (fun p => p.1.val) hn0f
      have hn0_2k1 : n0f.val % 2 ^ (k + 1) = r0f.val := congrArg (fun p => p.2.val) hn0f
      have hn0_mod : (decDigit s * n0f.val + 1) % 2 ^ (k + 1) = 2 * m2 := by
        have hr0_mod : (decDigit s * r0f.val) % 2 ^ (k + 1) = tgt := congrArg Fin.val hr0f
        have h2m2 : 2 * m2 < 2 ^ (k + 1) := by
          have : m2 < 2 ^ k := Nat.mod_lt m0 (Nat.two_pow_pos k)
          rw [pow_succ']; omega
        have h1 : (decDigit s * n0f.val) % 2 ^ (k + 1) = tgt := by
          rw [← hr0_mod, Nat.mul_mod (decDigit s) n0f.val, Nat.mul_mod (decDigit s) r0f.val,
            hn0_2k1, Nat.mod_eq_of_lt r0f.isLt]
        have htgt_lt : tgt < 2 ^ (k + 1) := Nat.mod_lt _ hpow_pos
        have h2 : (decDigit s * n0f.val + 1) % 2 ^ (k + 1) = (tgt + 1) % 2 ^ (k + 1) := by
          rw [Nat.add_mod (decDigit s * n0f.val) 1, h1, Nat.add_mod tgt 1, Nat.mod_eq_of_lt htgt_lt]
        have h3 : (tgt + 1) % 2 ^ (k + 1) = (2 * m2 + 2 ^ (k + 1)) % 2 ^ (k + 1) := by
          dsimp only [tgt]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show 2 * m2 + 2 ^ (k + 1) - 1 + 1 =
            2 * m2 + 2 ^ (k + 1) by omega]
        rw [h2, h3, Nat.add_mod_right, Nat.mod_eq_of_lt h2m2]
      have hn0_odd : n0f.val % 2 = 1 := by
        have h2dvd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (by omega)
        have hev : (decDigit s * n0f.val + 1) % 2 = 0 := by
          rw [← Nat.mod_mod_of_dvd _ h2dvd, hn0_mod]; omega
        have hmul2 : (decDigit s * n0f.val) % 2 = n0f.val % 2 := by
          rw [Nat.mul_mod, hd_odd, one_mul, Nat.mod_mod]
        omega
      have hn0_10 : n0f.val % 10 = decDigit s := mod10_eq_decDigit hn0_odd hn0_5
      have hT10_n0_mod : ((decDigit s * n0f.val + 1) / 2) % (5 * 2 ^ k) = m0 := by
        have hcop5k : Nat.Coprime 5 (2 ^ k) := (by decide : Nat.Coprime 5 2).pow_right k
        have hmod_2k : ((decDigit s * n0f.val + 1) / 2) ≡ m0 [MOD 2 ^ k] := by
          change ((decDigit s * n0f.val + 1) / 2) % 2 ^ k = m0 % 2 ^ k
          set q := (decDigit s * n0f.val + 1) / 2 ^ (k + 1)
          have hdiv : decDigit s * n0f.val + 1 = 2 ^ (k + 1) * q + 2 * m2 := by
            rw [← hn0_mod, Nat.div_add_mod]
          have hhalf : (decDigit s * n0f.val + 1) / 2 = m2 + 2 ^ k * q := by
            have hpow_q : 2 ^ (k + 1) * q = 2 * (2 ^ k * q) := by rw [pow_succ']; ring
            rw [hpow_q] at hdiv; omega
          rw [hhalf, Nat.add_mul_mod_self_left]
          exact Nat.mod_eq_of_lt (Nat.mod_lt m0 (Nat.two_pow_pos k))
        have hmod_5 : ((decDigit s * n0f.val + 1) / 2) ≡ m0 [MOD 5] := by
          change ((decDigit s * n0f.val + 1) / 2) % 5 = m0 % 5
          rw [hm0_5]
          have hodd_end : (decStepChart s true).val = (3 * (decDigit s * s.val + 1)) % 5 := rfl
          rw [hodd_end]
          have hprod_ev : (decDigit s * n0f.val + 1) % 2 = 0 := by
            simp [Nat.add_mod, Nat.mul_mod, hd_odd, hn0_odd]
          have h2eq : 2 * ((decDigit s * n0f.val + 1) / 2) = decDigit s * n0f.val + 1 := by omega
          have hprod5 : (decDigit s * n0f.val + 1) % 5 = (decDigit s * s.val + 1) % 5 := by
            rw [Nat.add_mod (decDigit s * n0f.val) 1, Nat.add_mod (decDigit s * s.val) 1,
              Nat.mul_mod (decDigit s) n0f.val, Nat.mul_mod (decDigit s) s.val,
              hn0_5, Nat.mod_eq_of_lt s.isLt]
          omega
        have h12 := (Nat.modEq_and_modEq_iff_modEq_mul hcop5k).mp ⟨hmod_5, hmod_2k⟩
        change ((decDigit s * n0f.val + 1) / 2) % (5 * 2 ^ k) = m0 % (5 * 2 ^ k) at h12
        rwa [Nat.mod_eq_of_lt hm0_lt] at h12
      refine ⟨n0f.val, by simpa [List.length_cons, k] using n0f.isLt, hn0_5, fun a i hi => ?_⟩
      cases i with
      | zero =>
        simp only [Function.iterate_zero_apply, List.getElem_cons_zero, ↓reduceIte,
          List.take_zero, decWalkEnd, List.length_cons, k]
        have h2pow_a : a * (5 * 2 ^ (k + 1)) = 2 * (a * (5 * 2 ^ k)) := by rw [pow_succ']; ring
        have h5pow_a : a * (5 * 2 ^ (k + 1)) = 5 * (a * 2 ^ (k + 1)) := by ring
        exact ⟨by rw [h2pow_a]; omega, by rw [h5pow_a]; omega⟩
      | succ j =>
        simp only [Function.iterate_succ_apply, List.getElem_cons_succ, List.take_succ_cons,
          decWalkEnd, List.length_cons, k]
        set q0 := ((decDigit s * n0f.val + 1) / 2) / (5 * 2 ^ k)
        have hdiv0 : (decDigit s * n0f.val + 1) / 2 = m0 + q0 * (5 * 2 ^ k) := by
          have := (Nat.div_add_mod ((decDigit s * n0f.val + 1) / 2) (5 * 2 ^ k)).symm
          rw [hT10_n0_mod, add_comm ((5 * 2 ^ k) * q0) m0, mul_comm (5 * 2 ^ k) q0] at this
          exact this
        have hstep : T10 (n0f.val + a * (5 * 2 ^ (k + 1))) = m0 + (q0 + decDigit s * a) * (5 * 2 ^ k) := by
          have h10_a : a * (5 * 2 ^ (k + 1)) = 10 * (a * 2 ^ k) := by rw [pow_succ']; ring
          have h2_a : a * (5 * 2 ^ (k + 1)) = 2 * (a * (5 * 2 ^ k)) := by rw [pow_succ']; ring
          have h10 : (n0f.val + a * (5 * 2 ^ (k + 1))) % 10 = decDigit s := by
            rw [h10_a]; omega
          unfold T10
          rw [if_neg (by rw [h2_a]; omega), h10]
          have h2eq : decDigit s * (n0f.val + a * (5 * 2 ^ (k + 1))) + 1 =
              2 * (m0 + (q0 + decDigit s * a) * (5 * 2 ^ k)) := by
            have hev : (decDigit s * n0f.val + 1) % 2 = 0 := by
              simp [Nat.add_mod, Nat.mul_mod, hd_odd, hn0_odd]
            have hhalf_eq : decDigit s * n0f.val + 1 = 2 * ((decDigit s * n0f.val + 1) / 2) := by omega
            rw [h2_a]
            have hring1 : decDigit s * (n0f.val + 2 * (a * (5 * 2 ^ k))) + 1 =
                (decDigit s * n0f.val + 1) + 2 * (decDigit s * a * (5 * 2 ^ k)) := by ring
            have hring2 : 2 * (m0 + (q0 + decDigit s * a) * (5 * 2 ^ k)) =
                2 * (m0 + q0 * (5 * 2 ^ k)) + 2 * (decDigit s * a * (5 * 2 ^ k)) := by ring
            linarith
          omega
        rw [hstep]
        exact hm0_spec (q0 + decDigit s * a) j (by simp at hi; omega)

private theorem T10_orbit_ge_two_pow_decWordSurplus (n : ℕ) (s : Fin 5) (w : List Bool)
    (hmatch : ∀ (i : ℕ) (hi : i < w.length),
      (T10^[i] n) % 2 = (if w[i] then 1 else 0) ∧
      (T10^[i] n) % 5 = (decWalkEnd s (w.take i)).val) :
    ∀ j ≤ w.length, (n : ℝ) * (2 : ℝ) ^ (decWordSurplus s (w.take j)) ≤ (T10^[j] n : ℝ) := by
  intro j hj
  induction j with
  | zero => simp [decWordSurplus]
  | succ j ih =>
    have hj_lt : j < w.length := by omega
    have htake : w.take (j + 1) = w.take j ++ [w[j]] := List.take_succ_eq_append_getElem hj_lt
    rw [htake, decWordSurplus_append, Real.rpow_add (by norm_num), ← mul_assoc, Function.iterate_succ_apply']
    obtain ⟨hpar, hmod5⟩ := hmatch j hj_lt
    set m := T10^[j] n
    set c := decWalkEnd s (w.take j)
    have hstep : (m : ℝ) * (2 : ℝ) ^ (decWordSurplus c [w[j]]) ≤ (T10 m : ℝ) := by
      simp only [decWordSurplus, add_zero]
      cases hb : w[j] with
      | false =>
        rw [hb] at hpar
        simp only [Bool.false_eq_true, ↓reduceIte] at hpar ⊢
        rw [show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]]
        unfold T10; rw [if_pos hpar]
        have hnat : m = 2 * (m / 2) := by omega
        have hr : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
        linarith
      | true =>
        rw [hb] at hpar
        simp only [↓reduceIte] at hpar ⊢
        have hd_pos : (0 : ℝ) < (decDigit c : ℝ) / 2 := decDigit_pos c
        rw [Real.rpow_logb (by norm_num) (by norm_num) hd_pos]
        have hm10 : m % 10 = decDigit c := mod10_eq_decDigit hpar hmod5
        unfold T10; rw [if_neg (by omega), hm10]
        have hnat : decDigit c * m ≤ 2 * ((decDigit c * m + 1) / 2) := by omega
        have hr : (decDigit c : ℝ) * (m : ℝ) ≤ 2 * (((decDigit c * m + 1) / 2 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        linarith
    exact (mul_le_mul_of_nonneg_right (ih (by omega)) (Real.rpow_pos_of_pos (by norm_num) _).le).trans hstep

private theorem dec_tilted_flow_bal_and_entropy
    (f0 f1 : Fin 5 → ℝ)
    (hf_pos : ∀ s : Fin 5, 0 < f0 s ∧ 0 < f1 s)
    (hf_sum : ∑ s : Fin 5, (f0 s + f1 s) = 1)
    (hf_bal : ∀ u : Fin 5,
      f0 u + f1 u = ∑ s : Fin 5, ((if decEvenChart s = u then f0 s else 0) +
        (if decOddChart s = u then f1 s else 0))) :
    (f1 0 = f1 2 + f1 3 ∧ f0 4 = f0 2 + f1 2 ∧
      f0 3 = f1 2 + f0 2 + f1 4 ∧ f0 1 = f0 2 + f1 4) ∧
    (f0 0 + f1 1 + 2 * f1 3 + 4 * f1 2 + 4 * f0 2 + 3 * f1 4 = 1) ∧
    (0 < ∑ s : Fin 5, (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s)) ∧
      ∑ s : Fin 5, (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s)) ≤ 1) ∧
    ((3 / 2 : ℝ) < Real.logb 2 (15 / 4) ∧ Real.logb 2 (15 / 4) < 2) ∧
    ((1 : ℝ) < Real.logb 2 (35 / 16) ∧ Real.logb 2 (35 / 16) < 2) ∧
    ((0 : ℝ) < Real.logb 2 (9 / 8) ∧ Real.logb 2 (9 / 8) < 1) := by
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hbal_eqs : f1 0 = f1 2 + f1 3 ∧ f0 4 = f0 2 + f1 2 ∧
      f0 3 = f1 2 + f0 2 + f1 4 ∧ f0 1 = f0 2 + f1 4 := by
    have hb0 := hf_bal 0; have hb1 := hf_bal 1; have hb2 := hf_bal 2
    have hb3 := hf_bal 3; have hb4 := hf_bal 4
    rw [Fin.sum_univ_five] at hb0 hb1 hb2 hb3 hb4
    have hev : decEvenChart 0 = 0 ∧ decEvenChart 1 = 3 ∧ decEvenChart 2 = 1 ∧
        decEvenChart 3 = 4 ∧ decEvenChart 4 = 2 := by decide
    have hodd : decOddChart 0 = 3 ∧ decOddChart 1 = 1 ∧ decOddChart 2 = 0 ∧
        decOddChart 3 = 0 ∧ decOddChart 4 = 1 := by decide
    simp only [hev, hodd] at hb0 hb1 hb2 hb3 hb4
    norm_num at hb0 hb1 hb2 hb3 hb4
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hsum_6 : f0 0 + f1 1 + 2 * f1 3 + 4 * f1 2 + 4 * f0 2 + 3 * f1 4 = 1 := by
    rw [Fin.sum_univ_five] at hf_sum
    linarith [hbal_eqs.1, hbal_eqs.2.1, hbal_eqs.2.2.1, hbal_eqs.2.2.2]
  have hH_bounds :
      0 < ∑ s : Fin 5, (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s)) ∧
      ∑ s : Fin 5, (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s)) ≤ 1 := by
    have hterm : ∀ s : Fin 5,
        0 < binaryEntropy (f0 s / (f0 s + f1 s)) ∧ binaryEntropy (f0 s / (f0 s + f1 s)) ≤ 1 := by
      intro s
      obtain ⟨h0, h1⟩ := hf_pos s
      let ps := f0 s / (f0 s + f1 s)
      have hps0 : 0 < ps := div_pos h0 (by linarith)
      have hps1 : ps < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      have h1mps : 0 < 1 - ps := by linarith
      constructor
      · change 0 < binaryEntropy ps
        unfold binaryEntropy
        have hl1 : Real.logb 2 ps < 0 := by
          rw [Real.logb]
          exact div_neg_of_neg_of_pos (Real.log_neg hps0 hps1) hln2_pos
        have hl2 : Real.logb 2 (1 - ps) < 0 := by
          rw [Real.logb]
          exact div_neg_of_neg_of_pos (Real.log_neg h1mps (by linarith)) hln2_pos
        nlinarith
      · have h1m := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) hps0)
        have h2m := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 1 / 2) h1mps)
        rw [Real.log_div (by norm_num) hps0.ne'] at h1m
        rw [Real.log_div (by norm_num) h1mps.ne'] at h2m
        have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1m hps0.le)
          (mul_le_mul_of_nonneg_left h2m h1mps.le)
        have hrhs : ps * ((1 / 2 : ℝ) / ps - 1) + (1 - ps) * ((1 / 2 : ℝ) / (1 - ps) - 1) = 0 := by
          field_simp [hps0.ne', h1mps.ne']; ring
        rw [hrhs] at hcomb
        have hloghalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
          rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub]
        rw [hloghalf] at hcomb
        have hcomb' : -Real.log 2 - (ps * Real.log ps + (1 - ps) * Real.log (1 - ps)) ≤ 0 := by
          linarith [show ps * (-Real.log 2 - Real.log ps) + (1 - ps) * (-Real.log 2 - Real.log (1 - ps)) =
            -Real.log 2 - (ps * Real.log ps + (1 - ps) * Real.log (1 - ps)) by ring]
        change binaryEntropy ps ≤ 1
        unfold binaryEntropy Real.logb
        rw [show -(ps * (Real.log ps / Real.log 2) + (1 - ps) * (Real.log (1 - ps) / Real.log 2)) =
            -(ps * Real.log ps + (1 - ps) * Real.log (1 - ps)) / Real.log 2 by ring,
          div_le_one hln2_pos]
        linarith
    constructor
    · exact Finset.sum_pos (fun s _ => mul_pos (by linarith [(hf_pos s).1, (hf_pos s).2]) (hterm s).1)
        Finset.univ_nonempty
    · calc ∑ s : Fin 5, (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s))
          ≤ ∑ s : Fin 5, (f0 s + f1 s) * 1 :=
            Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hterm s).2
              (by linarith [(hf_pos s).1, (hf_pos s).2])
        _ = 1 := by simp [hf_sum]
  have hlog154 : (3 / 2 : ℝ) < Real.logb 2 (15 / 4) ∧ Real.logb 2 (15 / 4) < 2 := by
    constructor
    · have h1 : (2 : ℝ) ^ (3 / 2 : ℝ) < 15 / 4 := by
        have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ (2 : ℕ) < (15 / 4 : ℝ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]; norm_num
        exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
      have h2 := Real.logb_lt_logb (b := 2) (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _) h1
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
    · have h2 := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) (by norm_num : (15 / 4 : ℝ) < (2 : ℝ) ^ (2 : ℝ))
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
  have hlog3516 : (1 : ℝ) < Real.logb 2 (35 / 16) ∧ Real.logb 2 (35 / 16) < 2 := by
    constructor
    · have h2 := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) (by norm_num : (2 : ℝ) ^ (1 : ℝ) < 35 / 16)
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
    · have h2 := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) (by norm_num : (35 / 16 : ℝ) < (2 : ℝ) ^ (2 : ℝ))
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
  have hlog98 : (0 : ℝ) < Real.logb 2 (9 / 8) ∧ Real.logb 2 (9 / 8) < 1 := by
    constructor
    · exact Real.logb_pos (by norm_num) (by norm_num)
    · have h2 := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) (by norm_num : (9 / 8 : ℝ) < (2 : ℝ) ^ (1 : ℝ))
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h2
  exact ⟨hbal_eqs, hsum_6, hH_bounds, hlog154, hlog3516, hlog98⟩

private theorem dec_tilted_flow_chart_choose
    (f0 f1 : Fin 5 → ℝ) (hf_pos : ∀ s : Fin 5, 0 < f0 s ∧ 0 < f1 s)
    (E0 E1 : Fin 5 → ℕ) (m n : ℕ) (s : Fin 5)
    (hE0_pos : 1 ≤ E0 s) (hE1_pos : 1 ≤ E1 s) (hNs_le : E0 s + E1 s ≤ n)
    (hd0 : |(E0 s : ℝ) - (m : ℝ) * f0 s| ≤ 30)
    (hd1 : |(E1 s : ℝ) - (m : ℝ) * f1 s| ≤ 30) :
    let ps : ℝ := f0 s / (f0 s + f1 s)
    let err : ℝ := 30 * (|Real.logb 2 ps| + |Real.logb 2 (1 - ps)|) +
      900 / (ps * (1 - ps) * Real.log 2)
    (2 : ℝ) ^ ((m : ℝ) * (f0 s + f1 s) * binaryEntropy ps - err) / ((n + 1 : ℕ) : ℝ) ≤
      (Nat.choose (E0 s + E1 s) (E0 s) : ℝ) := by
  intro ps err
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hf0p : 0 < f0 s := (hf_pos s).1
  have hf1p : 0 < f1 s := (hf_pos s).2
  have hps0 : 0 < ps := div_pos hf0p (by linarith)
  have hps1 : ps < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  let Ns := E0 s + E1 s
  let ks := E0 s
  have hks1 : 1 ≤ ks := hE0_pos
  have hksN : ks < Ns := by dsimp only [Ns, ks]; omega
  have hch := choose_ge_two_pow_binaryEntropy hks1 hksN
  let qs : ℝ := (ks : ℝ) / (Ns : ℝ)
  have hNs_pos : (0 : ℝ) < (Ns : ℝ) := by exact_mod_cast (by omega : 0 < Ns)
  have hqs0 : 0 < qs := div_pos (by exact_mod_cast hks1) hNs_pos
  have hqs1 : qs < 1 := (div_lt_one hNs_pos).mpr (by exact_mod_cast hksN)
  have hchi := binaryEntropy_chi_sq_lb hqs0 hqs1 hps0 hps1
  have hks_diff : |(ks : ℝ) - (Ns : ℝ) * ps| ≤ 30 := by
    have h1 : (ks : ℝ) - (Ns : ℝ) * ps =
        (1 - ps) * ((E0 s : ℝ) - (m : ℝ) * f0 s) - ps * ((E1 s : ℝ) - (m : ℝ) * f1 s) := by
      dsimp only [ks, Ns, ps]; push_cast
      field_simp [(by linarith : f0 s + f1 s ≠ 0)]; ring
    rw [h1]
    have htri := abs_sub ((1 - ps) * ((E0 s : ℝ) - (m : ℝ) * f0 s))
      (ps * ((E1 s : ℝ) - (m : ℝ) * f1 s))
    rw [abs_mul, abs_mul, abs_of_pos (show 0 < 1 - ps by linarith), abs_of_pos hps0] at htri
    nlinarith [htri, hd0, hd1, hps0, hps1]
  have hchi_err : (Ns : ℝ) * ((qs - ps) ^ 2 / (ps * (1 - ps) * Real.log 2)) ≤
      900 / (ps * (1 - ps) * Real.log 2) := by
    have heq : (Ns : ℝ) * ((qs - ps) ^ 2 / (ps * (1 - ps) * Real.log 2)) =
        ((ks : ℝ) - (Ns : ℝ) * ps) ^ 2 / ((Ns : ℝ) * (ps * (1 - ps) * Real.log 2)) := by
      dsimp only [qs]
      field_simp [hNs_pos.ne', hps0.ne', (by linarith : 1 - ps ≠ 0), hln2_pos.ne']
    rw [heq]
    have hsq_le : ((ks : ℝ) - (Ns : ℝ) * ps) ^ 2 ≤ 900 := by
      have hsq : ((ks : ℝ) - (Ns : ℝ) * ps) ^ 2 ≤ (30 : ℝ) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 30)]; exact hks_diff)
      linarith [show (30 : ℝ) ^ 2 = 900 by norm_num]
    have hNs_ge1 : (1 : ℝ) ≤ (Ns : ℝ) := by exact_mod_cast (by omega : 1 ≤ Ns)
    have hden_pos : 0 < ps * (1 - ps) * Real.log 2 :=
      mul_pos (mul_pos hps0 (by linarith)) hln2_pos
    calc ((ks : ℝ) - (Ns : ℝ) * ps) ^ 2 / ((Ns : ℝ) * (ps * (1 - ps) * Real.log 2))
        ≤ 900 / ((Ns : ℝ) * (ps * (1 - ps) * Real.log 2)) :=
          div_le_div_of_nonneg_right hsq_le (by positivity)
      _ ≤ 900 / (1 * (ps * (1 - ps) * Real.log 2)) :=
          div_le_div_of_nonneg_left (by norm_num) (by linarith) (by nlinarith)
      _ = 900 / (ps * (1 - ps) * Real.log 2) := by ring
  have hcross_ge : (m : ℝ) * (f0 s + f1 s) * binaryEntropy ps -
        30 * (|Real.logb 2 ps| + |Real.logb 2 (1 - ps)|) ≤
      (Ns : ℝ) * (-(qs * Real.logb 2 ps + (1 - qs) * Real.logb 2 (1 - ps))) := by
    have hNsq : (Ns : ℝ) * qs = (E0 s : ℝ) := by dsimp only [qs, ks]; field_simp [hNs_pos.ne']
    have hNs1q : (Ns : ℝ) * (1 - qs) = (E1 s : ℝ) := by
      have : (Ns : ℝ) = (E0 s : ℝ) + (E1 s : ℝ) := by dsimp only [Ns]; push_cast; rfl
      linarith
    have hf0_eq : (f0 s + f1 s) * ps = f0 s := by
      dsimp only [ps]; field_simp [(by linarith : f0 s + f1 s ≠ 0)]
    have hf1_eq : (f0 s + f1 s) * (1 - ps) = f1 s := by linarith
    have hid : (Ns : ℝ) * (-(qs * Real.logb 2 ps + (1 - qs) * Real.logb 2 (1 - ps))) -
          (m : ℝ) * (f0 s + f1 s) * binaryEntropy ps =
        -((E0 s : ℝ) - (m : ℝ) * f0 s) * Real.logb 2 ps -
          ((E1 s : ℝ) - (m : ℝ) * f1 s) * Real.logb 2 (1 - ps) := by
      unfold binaryEntropy
      calc (Ns : ℝ) * (-(qs * Real.logb 2 ps + (1 - qs) * Real.logb 2 (1 - ps))) -
            (m : ℝ) * (f0 s + f1 s) * -(ps * Real.logb 2 ps + (1 - ps) * Real.logb 2 (1 - ps))
          = -((Ns : ℝ) * qs * Real.logb 2 ps + (Ns : ℝ) * (1 - qs) * Real.logb 2 (1 - ps)) +
            (m : ℝ) * ((f0 s + f1 s) * ps * Real.logb 2 ps +
              (f0 s + f1 s) * (1 - ps) * Real.logb 2 (1 - ps)) := by ring
        _ = -((E0 s : ℝ) * Real.logb 2 ps + (E1 s : ℝ) * Real.logb 2 (1 - ps)) +
            (m : ℝ) * (f0 s * Real.logb 2 ps + f1 s * Real.logb 2 (1 - ps)) := by
            rw [hNsq, hNs1q, hf0_eq, hf1_eq]
        _ = -((E0 s : ℝ) - (m : ℝ) * f0 s) * Real.logb 2 ps -
            ((E1 s : ℝ) - (m : ℝ) * f1 s) * Real.logb 2 (1 - ps) := by ring
    have hb1 : |((E0 s : ℝ) - (m : ℝ) * f0 s) * Real.logb 2 ps| ≤ 30 * |Real.logb 2 ps| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd0 (abs_nonneg _)
    have hb2 : |((E1 s : ℝ) - (m : ℝ) * f1 s) * Real.logb 2 (1 - ps)| ≤ 30 * |Real.logb 2 (1 - ps)| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hd1 (abs_nonneg _)
    linarith [(abs_le.mp hb1).2, (abs_le.mp hb2).2, hid]
  have hexp_ge : (m : ℝ) * (f0 s + f1 s) * binaryEntropy ps - err ≤
      (Ns : ℝ) * binaryEntropy qs := by
    have hmul := mul_le_mul_of_nonneg_left hchi hNs_pos.le
    rw [mul_sub] at hmul
    dsimp only [err]; linarith
  have h2mono := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp_ge
  have hden_le : ((Ns + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : Ns + 1 ≤ n + 1)
  calc (2 : ℝ) ^ ((m : ℝ) * (f0 s + f1 s) * binaryEntropy ps - err) / ((n + 1 : ℕ) : ℝ)
      ≤ (2 : ℝ) ^ ((Ns : ℝ) * binaryEntropy qs) / ((n + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right h2mono (by positivity)
    _ ≤ (2 : ℝ) ^ ((Ns : ℝ) * binaryEntropy qs) / ((Ns + 1 : ℕ) : ℝ) :=
        div_le_div_of_nonneg_left (Real.rpow_pos_of_pos (by norm_num) _).le (by positivity) hden_le
    _ ≤ (Nat.choose Ns ks : ℝ) := hch

private theorem dec_tilted_flow_rot_and_pad
    (E0 E1 : Fin 5 → ℕ) (n m L : ℕ) (H_f totalErr : ℝ)
    (hm_eq : m = n - 100) (hn200 : 200 ≤ n) (hL_lo : m + 52 ≤ L) (hL_hi : L ≤ m + 67)
    (hSL_lo : 30 ≤ ∑ u : Fin 5, ((E0 u : ℝ) * (-1) + (E1 u : ℝ) * Real.logb 2 ((decDigit u : ℝ) / 2)))
    (hSL_hi : ∑ u : Fin 5, ((E0 u : ℝ) * (-1) + (E1 u : ℝ) * Real.logb 2 ((decDigit u : ℝ) / 2)) ≤ 70)
    (hlog154_lo : (3 / 2 : ℝ) < Real.logb 2 (15 / 4))
    (hlog154_hi : Real.logb 2 (15 / 4) < 2)
    (heuler_lb : (2 : ℝ) ^ (H_f * (m : ℝ) - totalErr) / ((n + 1 : ℕ) : ℝ) ^ 9 ≤
      ({w : List Bool | w.length = L ∧ decWalkEnd 0 w = 0 ∧
        ∀ u : Fin 5, decWalkEdgeCount 0 u false w = E0 u ∧ decWalkEdgeCount 0 u true w = E1 u}.ncard : ℝ)) :
    ∃ D_n : ℕ,
      ((1 / 5 : ℝ) * (2 : ℝ) ^ (-(totalErr + 100 * H_f))) * ((n + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) *
          (2 : ℝ) ^ (H_f * (n : ℝ)) ≤
        ({w : List Bool | w.length = n ∧ decWalkEnd 0 w = 0 ∧ decWordProd 0 w = D_n ∧
          (∀ j ≤ n, 0 ≤ decWordSurplus 0 (w.take j)) ∧ decWordSurplus 0 w ≤ 130}.ncard : ℝ) := by
  classical
  let S_L : ℝ := ∑ u : Fin 5, ((E0 u : ℝ) * (-1) + (E1 u : ℝ) * Real.logb 2 ((decDigit u : ℝ) / 2))
  let eulerSet : Set (List Bool) :=
    {w : List Bool | w.length = L ∧ decWalkEnd 0 w = 0 ∧
      ∀ u : Fin 5, decWalkEdgeCount 0 u false w = E0 u ∧ decWalkEdgeCount 0 u true w = E1 u}
  have heuler_fin : eulerSet.Finite := by
    have hsub : eulerSet ⊆ ((Finset.univ : Finset (Fin L → Bool)).image List.ofFn : Set (List Bool)) := by
      intro w hw
      rw [Finset.mem_coe]
      refine Finset.mem_image.mpr ⟨fun i => w[i.val]'(hw.1.symm ▸ i.isLt), Finset.mem_univ _, ?_⟩
      apply List.ext_getElem (by simp [hw.1])
      intro i hi1 hi2; simp
    exact (Finset.finite_toSet _).subset hsub
  have hL_pos : 0 < L := by omega
  have hrot_ex : ∀ w ∈ eulerSet, ∃ (r : Fin L),
      let wrot := w.drop r.val ++ w.take r.val
      let ch := decWalkEnd 0 (w.take r.val)
      wrot.length = L ∧ decWalkEnd ch wrot = ch ∧
      decWordProd ch wrot = ∏ u : Fin 5, (decDigit u) ^ (E1 u) ∧
      decWordSurplus ch wrot = S_L ∧
      ∀ j ≤ L, 0 ≤ decWordSurplus ch (wrot.take j) := by
    intro w hw
    obtain ⟨hw_len, hw_end, hw_cnt⟩ := hw
    let uStep : Fin L → ℝ := fun i =>
      let ci := decWalkEnd 0 (w.take i.val)
      if w[i.val]'(hw_len.symm ▸ i.isLt) then Real.logb 2 ((decDigit ci : ℝ) / 2) else -1
    have hprefix_sum : ∀ t ≤ L, decWordSurplus 0 (w.take t) =
        ∑ i ∈ Finset.range t, uStep ⟨i % L, Nat.mod_lt _ hL_pos⟩ := by
      intro t
      induction t with
      | zero => intro _; simp [decWordSurplus]
      | succ t iht =>
        intro ht
        have ht_lt : t < w.length := by omega
        rw [List.take_succ_eq_append_getElem ht_lt, decWordSurplus_append, iht (by omega),
          Finset.sum_range_succ]
        congr 1
        dsimp only [uStep]
        simp only [decWordSurplus, add_zero, Nat.mod_eq_of_lt (by omega : t < L)]
    have hsum_u : ∑ i : Fin L, uStep i = S_L := by
      have h1 := hprefix_sum L le_rfl
      rw [List.take_of_length_le (by omega : w.length ≤ L)] at h1
      have h3 : decWordSurplus 0 w = S_L := by
        rw [decWordSurplus_eq_edgeCount]
        dsimp only [S_L]
        refine Finset.sum_congr rfl fun u _ => by rw [(hw_cnt u).1, (hw_cnt u).2]
      have h4 : ∑ i ∈ Finset.range L, uStep ⟨i % L, Nat.mod_lt _ hL_pos⟩ = ∑ i : Fin L, uStep i := by
        refine Finset.sum_bij (fun i hi => ⟨i, Finset.mem_range.mp hi⟩) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Fin.val h) (fun i _ => ⟨i.val, Finset.mem_range.mpr i.isLt, rfl⟩)
          (fun i hi => by congr 1; ext; exact Nat.mod_eq_of_lt (Finset.mem_range.mp hi))
      linarith
    obtain ⟨r, hr_nn⟩ := cyclic_nonneg_prefix_rotation hL_pos uStep (by linarith [hSL_lo])
    refine ⟨r, ?_, ?_, ?_, ?_, ?_⟩
    · simp [hw_len]
    · have hsplit : w = w.take r.val ++ w.drop r.val := (List.take_append_drop r.val w).symm
      have hend0 : decWalkEnd (decWalkEnd 0 (w.take r.val)) (w.drop r.val) = 0 := by
        rw [← decWalkEnd_append, ← hsplit]; exact hw_end
      rw [decWalkEnd_append, hend0]
    · have hsplit : w = w.take r.val ++ w.drop r.val := (List.take_append_drop r.val w).symm
      have hend0 : decWalkEnd (decWalkEnd 0 (w.take r.val)) (w.drop r.val) = 0 := by
        rw [← decWalkEnd_append, ← hsplit]; exact hw_end
      have hprod_w : decWordProd 0 w = ∏ u : Fin 5, (decDigit u) ^ (E1 u) := by
        rw [decWordProd_eq_edgeCount]; refine Finset.prod_congr rfl fun u _ => by rw [(hw_cnt u).2]
      rw [decWordProd_append, hend0, mul_comm, ← decWordProd_append, ← hsplit, hprod_w]
    · have hsplit : w = w.take r.val ++ w.drop r.val := (List.take_append_drop r.val w).symm
      have hend0 : decWalkEnd (decWalkEnd 0 (w.take r.val)) (w.drop r.val) = 0 := by
        rw [← decWalkEnd_append, ← hsplit]; exact hw_end
      have hsurp_w : decWordSurplus 0 w = S_L := by
        rw [decWordSurplus_eq_edgeCount]; dsimp only [S_L]
        refine Finset.sum_congr rfl fun u _ => by rw [(hw_cnt u).1, (hw_cnt u).2]
      rw [decWordSurplus_append, hend0, add_comm, ← decWordSurplus_append, ← hsplit, hsurp_w]
    · intro j hj
      have hsplit : w = w.take r.val ++ w.drop r.val := (List.take_append_drop r.val w).symm
      have hend0 : decWalkEnd (decWalkEnd 0 (w.take r.val)) (w.drop r.val) = 0 := by
        rw [← decWalkEnd_append, ← hsplit]; exact hw_end
      have hlen_drop : (w.drop r.val).length = L - r.val := by simp [hw_len]
      have hrot_surp : decWordSurplus (decWalkEnd 0 (w.take r.val)) ((w.drop r.val ++ w.take r.val).take j) =
          ∑ i ∈ Finset.range j, uStep ⟨(r.val + i) % L, Nat.mod_lt _ hL_pos⟩ := by
        by_cases hj1 : j ≤ L - r.val
        · have htk : (w.drop r.val ++ w.take r.val).take j = (w.drop r.val).take j := by
            rw [List.take_append_of_le_length (by omega)]
          have htk2 : w.take (r.val + j) = w.take r.val ++ (w.drop r.val).take j := by
            rw [← List.take_append_drop r.val (w.take (r.val + j)), List.take_take,
              Nat.min_eq_left (by omega), List.drop_take, Nat.add_sub_cancel_left]
          have hs1 := hprefix_sum (r.val + j) (by omega)
          have hs2 := hprefix_sum r.val r.isLt.le
          rw [htk2, decWordSurplus_append] at hs1
          have hsum_shift : ∑ i ∈ Finset.range (r.val + j), uStep ⟨i % L, Nat.mod_lt _ hL_pos⟩ =
              (∑ i ∈ Finset.range r.val, uStep ⟨i % L, Nat.mod_lt _ hL_pos⟩) +
              ∑ i ∈ Finset.range j, uStep ⟨(r.val + i) % L, Nat.mod_lt _ hL_pos⟩ :=
            Finset.sum_range_add (fun i => uStep ⟨i % L, Nat.mod_lt _ hL_pos⟩) r.val j
          rw [htk]; linarith
        · have htk : (w.drop r.val ++ w.take r.val).take j =
              w.drop r.val ++ w.take (j - (L - r.val)) := by
            rw [List.take_append, hlen_drop, List.take_of_length_le (by rw [hlen_drop]; omega), List.take_take,
              Nat.min_eq_left (by omega)]
          rw [htk, decWordSurplus_append, hend0]
          have hdrop_eq : decWordSurplus (decWalkEnd 0 (w.take r.val)) (w.drop r.val) =
              S_L - decWordSurplus 0 (w.take r.val) := by
            have hsurp_w : decWordSurplus 0 w = S_L := by
              rw [decWordSurplus_eq_edgeCount]; dsimp only [S_L]
              refine Finset.sum_congr rfl fun u _ => by rw [(hw_cnt u).1, (hw_cnt u).2]
            have := decWordSurplus_append 0 (w.take r.val) (w.drop r.val)
            rw [← hsplit, hsurp_w] at this; linarith
          have hs_r := hprefix_sum r.val r.isLt.le
          have hs_rem := hprefix_sum (j - (L - r.val)) (by omega)
          have hs_L := hprefix_sum L le_rfl
          rw [List.take_of_length_le (by omega : w.length ≤ L)] at hs_L
          have hsurp_w : decWordSurplus 0 w = S_L := by
            rw [decWordSurplus_eq_edgeCount]; dsimp only [S_L]
            refine Finset.sum_congr rfl fun u _ => by rw [(hw_cnt u).1, (hw_cnt u).2]
          rw [hsurp_w] at hs_L
          have hsum_L : ∑ i ∈ Finset.range L, uStep ⟨i % L, Nat.mod_lt _ hL_pos⟩ =
              (∑ i ∈ Finset.range r.val, uStep ⟨i % L, Nat.mod_lt _ hL_pos⟩) +
              ∑ i ∈ Finset.range (L - r.val), uStep ⟨(r.val + i) % L, Nat.mod_lt _ hL_pos⟩ := by
            have h0 := Finset.sum_range_add (fun i => uStep ⟨i % L, Nat.mod_lt _ hL_pos⟩) r.val (L - r.val)
            rwa [Nat.add_sub_of_le r.isLt.le] at h0
          have hsum_j : ∑ i ∈ Finset.range j, uStep ⟨(r.val + i) % L, Nat.mod_lt _ hL_pos⟩ =
              (∑ i ∈ Finset.range (L - r.val), uStep ⟨(r.val + i) % L, Nat.mod_lt _ hL_pos⟩) +
              ∑ i ∈ Finset.range (j - (L - r.val)), uStep ⟨i % L, Nat.mod_lt _ hL_pos⟩ := by
            have h0 := Finset.sum_range_add (fun i => uStep ⟨(r.val + i) % L, Nat.mod_lt _ hL_pos⟩)
              (L - r.val) (j - (L - r.val))
            rw [show (L - r.val) + (j - (L - r.val)) = j by omega] at h0
            rw [h0]; congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; ext; dsimp only
            rw [show r.val + (L - r.val + i) = L + i by omega, Nat.add_mod_left]
          linarith
      rw [hrot_surp]
      exact hr_nn j hj
  let eulerFin : Finset (List Bool) := heuler_fin.toFinset
  let rotOf : List Bool → Fin 5 × List Bool := fun w =>
    if hw : w ∈ eulerSet then
      let r := Classical.choose (hrot_ex w hw)
      (decWalkEnd 0 (w.take r.val), w.drop r.val ++ w.take r.val)
    else (0, [])
  let rotSet (ch : Fin 5) : Finset (List Bool) :=
    (eulerFin.filter (fun w => (rotOf w).1 = ch)).image (fun w => (rotOf w).2)
  have hcard_pigeon : eulerFin.card ≤ L * ∑ ch : Fin 5, (rotSet ch).card := by
    have hpart : eulerFin.card = ∑ ch : Fin 5, (eulerFin.filter (fun w => (rotOf w).1 = ch)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext w; simp
      · intro c1 _ c2 _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro w h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart, Finset.mul_sum]
    refine Finset.sum_le_sum fun ch _ => ?_
    let S := eulerFin.filter (fun w => (rotOf w).1 = ch)
    have hfib : ∀ wrot ∈ rotSet ch, (S.filter (fun w => (rotOf w).2 = wrot)).card ≤ L := by
      intro wrot _
      have hinj : Set.InjOn (fun w => if hw : w ∈ eulerSet then (Classical.choose (hrot_ex w hw)).val else 0)
          ((S.filter (fun w => (rotOf w).2 = wrot)) : Set (List Bool)) := by
        intro w1 hw1 w2 hw2 heq
        have hm1 := Finset.mem_filter.mp (Finset.mem_coe.mp hw1)
        have hm2 := Finset.mem_filter.mp (Finset.mem_coe.mp hw2)
        have he1 : w1 ∈ eulerSet := heuler_fin.mem_toFinset.mp (Finset.mem_filter.mp hm1.1).1
        have he2 : w2 ∈ eulerSet := heuler_fin.mem_toFinset.mp (Finset.mem_filter.mp hm2.1).1
        dsimp only at heq
        rw [dif_pos he1, dif_pos he2] at heq
        have hrot1 : w1.drop (Classical.choose (hrot_ex w1 he1)).val ++
            w1.take (Classical.choose (hrot_ex w1 he1)).val = wrot := by
          simpa [rotOf, he1] using hm1.2
        have hrot2 : w2.drop (Classical.choose (hrot_ex w2 he2)).val ++
            w2.take (Classical.choose (hrot_ex w2 he2)).val = wrot := by
          simpa [rotOf, he2] using hm2.2
        set rval := (Classical.choose (hrot_ex w1 he1)).val
        rw [← heq] at hrot2
        have hlen1 : (w1.drop rval).length = L - rval := by simp [he1.1]
        have hlen2 : (w2.drop rval).length = L - rval := by simp [he2.1]
        have hpair := List.append_inj (hrot1.trans hrot2.symm) (hlen1.trans hlen2.symm)
        rw [← List.take_append_drop rval w1, ← List.take_append_drop rval w2, hpair.1, hpair.2]
      have hsub : (S.filter (fun w => (rotOf w).2 = wrot)).image
            (fun w => if hw : w ∈ eulerSet then (Classical.choose (hrot_ex w hw)).val else 0) ⊆
          Finset.range L := by
        intro k hk
        obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hk
        have he : w ∈ eulerSet := heuler_fin.mem_toFinset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1
        rw [dif_pos he, Finset.mem_range]
        exact (Classical.choose (hrot_ex w he)).isLt
      have h1 := Finset.card_le_card hsub
      rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
    calc S.card = ∑ wrot ∈ rotSet ch, (S.filter (fun w => (rotOf w).2 = wrot)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext w; simp only [Finset.mem_biUnion, Finset.mem_filter, rotSet, Finset.mem_image]
            constructor
            · intro hw; exact ⟨(rotOf w).2, ⟨w, Finset.mem_filter.mp hw, rfl⟩, hw, rfl⟩
            · rintro ⟨_, _, hw, _⟩; exact hw
          · intro a _ b _ hab; change Disjoint _ _; rw [Finset.disjoint_left]; intro w h1 h2
            exact hab ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ ≤ ∑ _wrot ∈ rotSet ch, L := Finset.sum_le_sum hfib
      _ = L * (rotSet ch).card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  obtain ⟨cstar, _, hcstar_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 5))
    (fun ch => (rotSet ch).card) Finset.univ_nonempty
  have hcstar_card : eulerFin.card ≤ 5 * L * (rotSet cstar).card := by
    have hsum_le : ∑ ch : Fin 5, (rotSet ch).card ≤ 5 * (rotSet cstar).card := by
      calc ∑ ch : Fin 5, (rotSet ch).card
          ≤ ∑ _ch : Fin 5, (rotSet cstar).card := Finset.sum_le_sum fun ch _ => hcstar_max ch (Finset.mem_univ _)
        _ = 5 * (rotSet cstar).card := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc eulerFin.card ≤ L * ∑ ch : Fin 5, (rotSet ch).card := hcard_pigeon
      _ ≤ L * (5 * (rotSet cstar).card) := Nat.mul_le_mul_left L hsum_le
      _ = 5 * L * (rotSet cstar).card := by ring
  have hpre_props : decWalkEnd 0 (decPrePath cstar) = cstar ∧ (decPrePath cstar).length ≤ 4 ∧
      decWalkEnd cstar (decSufPath cstar) = 0 ∧ (decSufPath cstar).length ≤ 2 := by
    fin_cases cstar <;> decide
  obtain ⟨hpre_end0, hpre_len4, hsuf_end0, hsuf_len2⟩ := hpre_props
  let rem : ℕ := n - L - (decPrePath cstar).length - (decSufPath cstar).length
  have hrem_range : 27 ≤ rem ∧ rem ≤ 48 := by dsimp only [rem]; omega
  let p_pad : ℕ := rem / 2
  let q_pad : ℕ := rem % 2
  let preAll : List Bool := decLoop030 p_pad ++ decPrePath cstar
  let sufAll : List Bool := decSufPath cstar ++ List.replicate q_pad false
  let padFn : List Bool → List Bool := fun wrot => preAll ++ wrot ++ sufAll
  have hpad_inj : Function.Injective padFn := fun w1 w2 h =>
    List.append_cancel_left (List.append_cancel_right h)
  let D_n : ℕ := decWordProd 0 preAll * (∏ u : Fin 5, (decDigit u) ^ (E1 u)) * decWordProd cstar sufAll
  have hpad_good : ∀ wrot ∈ rotSet cstar,
      (padFn wrot).length = n ∧ decWalkEnd 0 (padFn wrot) = 0 ∧ decWordProd 0 (padFn wrot) = D_n ∧
      (∀ j ≤ n, 0 ≤ decWordSurplus 0 ((padFn wrot).take j)) ∧ decWordSurplus 0 (padFn wrot) ≤ 130 := by
    intro wrot hwrot
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hwrot
    have he : w ∈ eulerSet := heuler_fin.mem_toFinset.mp (Finset.mem_filter.mp hwS).1
    have hch_eq : decWalkEnd 0 (w.take (Classical.choose (hrot_ex w he)).val) = cstar := by
      simpa [rotOf, he] using (Finset.mem_filter.mp hwS).2
    have hrot_sp := Classical.choose_spec (hrot_ex w he)
    rw [hch_eq] at hrot_sp
    set wrot' := w.drop (Classical.choose (hrot_ex w he)).val ++ w.take (Classical.choose (hrot_ex w he)).val
    have hrot_eq : (rotOf w).2 = wrot' := by simp [rotOf, he, wrot']
    rw [hrot_eq]
    obtain ⟨hl_len, hl_end, hl_surp, hl_pre⟩ := decLoop030_props p_pad
    have hpre_end : decWalkEnd 0 preAll = cstar := by
      dsimp only [preAll]; rw [decWalkEnd_append, hl_end]; exact hpre_end0
    have hsuf_end : decWalkEnd cstar sufAll = 0 := by
      dsimp only [sufAll]; rw [decWalkEnd_append, hsuf_end0]
      have hrep0 : ∀ t : ℕ, decWalkEnd 0 (List.replicate t false) = 0 := by
        intro t; induction t with
        | zero => rfl
        | succ t iht => simp only [List.replicate_succ, decWalkEnd]; exact iht
      exact hrep0 q_pad
    have hpw_end : decWalkEnd 0 (preAll ++ wrot') = cstar := by
      rw [decWalkEnd_append, hpre_end, hrot_sp.2.1]
    have hlen_all : (padFn wrot').length = n := by
      dsimp only [padFn, preAll, sufAll]
      simp only [List.length_append, hl_len, hrot_sp.1, List.length_replicate]
      dsimp only [p_pad, q_pad, rem]; omega
    have hend_all : decWalkEnd 0 (padFn wrot') = 0 := by
      dsimp only [padFn]; rw [decWalkEnd_append, hpw_end, hsuf_end]
    have hprod_all : decWordProd 0 (padFn wrot') = D_n := by
      dsimp only [padFn, D_n]
      rw [decWordProd_append, hpw_end, decWordProd_append, hpre_end, hrot_sp.2.2.1]
    have hpre_surp_ge : 15 ≤ decWordSurplus 0 preAll := by
      dsimp only [preAll]
      rw [decWordSurplus_append, hl_end, hl_surp]
      have h1 := decWordSurplus_ge_neg_len 0 (decPrePath cstar)
      have h2 : (13 : ℝ) ≤ (p_pad : ℝ) := by
        have : 13 ≤ p_pad := by dsimp only [p_pad]; omega
        exact_mod_cast this
      have h3 : ((decPrePath cstar).length : ℝ) ≤ 4 := by exact_mod_cast hpre_len4
      nlinarith [hlog154_lo]
    have hsurp_le_B : decWordSurplus 0 (padFn wrot') ≤ 130 := by
      dsimp only [padFn]
      rw [decWordSurplus_append, hpw_end, decWordSurplus_append, hpre_end, hrot_sp.2.2.2.1]
      dsimp only [preAll, sufAll]
      rw [decWordSurplus_append, hl_end, hl_surp, decWordSurplus_append, hsuf_end0]
      have hrep_surp : ∀ t : ℕ, decWordSurplus 0 (List.replicate t false) = -(t : ℝ) := by
        intro t; induction t with
        | zero => simp [decWordSurplus]
        | succ t iht =>
          simp only [List.replicate_succ, decWordSurplus, Bool.false_eq_true, ↓reduceIte,
            show decStepChart 0 false = 0 from rfl, iht]
          push_cast; ring
      rw [hrep_surp]
      have h1 := decWordSurplus_le_three_len 0 (decPrePath cstar)
      have h2 := decWordSurplus_le_three_len cstar (decSufPath cstar)
      have hsum_len : 2 * (p_pad : ℝ) + ((decPrePath cstar).length : ℝ) +
          ((decSufPath cstar).length : ℝ) ≤ 48 := by
        have : 2 * p_pad + (decPrePath cstar).length + (decSufPath cstar).length ≤ 48 := by
          dsimp only [p_pad, rem]; omega
        exact_mod_cast this
      have h4 : ((decPrePath cstar).length : ℝ) ≤ 4 := by exact_mod_cast hpre_len4
      have h5 : ((decSufPath cstar).length : ℝ) ≤ 2 := by exact_mod_cast hsuf_len2
      have hq_nn : (0 : ℝ) ≤ (q_pad : ℝ) := Nat.cast_nonneg _
      have hp_nn : (0 : ℝ) ≤ (p_pad : ℝ) := Nat.cast_nonneg _
      nlinarith [hlog154_hi, hSL_hi]
    refine ⟨hlen_all, hend_all, hprod_all, fun j hj => ?_, hsurp_le_B⟩
    by_cases hj1 : j ≤ 2 * p_pad
    · have htk : (padFn wrot').take j = (decLoop030 p_pad).take j := by
        dsimp only [padFn, preAll]
        rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length (by rw [hl_len]; exact hj1)]
      rw [htk]; exact hl_pre j hj1
    · by_cases hj2 : j ≤ preAll.length
      · have htk : (padFn wrot').take j = decLoop030 p_pad ++ (decPrePath cstar).take (j - 2 * p_pad) := by
          have hj2' : j ≤ (decLoop030 p_pad ++ decPrePath cstar).length := hj2
          dsimp only [padFn, preAll]
          rw [List.append_assoc, List.take_append_of_le_length hj2',
            List.take_append, hl_len, List.take_of_length_le (by rw [hl_len]; omega)]
        rw [htk, decWordSurplus_append, hl_end, hl_surp]
        have h1 := decWordSurplus_ge_neg_len 0 ((decPrePath cstar).take (j - 2 * p_pad))
        have h2 : (((decPrePath cstar).take (j - 2 * p_pad)).length : ℝ) ≤ 4 := by
          have : ((decPrePath cstar).take (j - 2 * p_pad)).length ≤ 4 := by
            rw [List.length_take]; exact (Nat.min_le_right _ _).trans hpre_len4
          exact_mod_cast this
        have h3 : (13 : ℝ) ≤ (p_pad : ℝ) := by
          have : 13 ≤ p_pad := by dsimp only [p_pad]; omega
          exact_mod_cast this
        nlinarith [hlog154_lo]
      · by_cases hj3 : j ≤ preAll.length + L
        · have htk : (padFn wrot').take j = preAll ++ wrot'.take (j - preAll.length) := by
            dsimp only [padFn]
            rw [List.take_append_of_le_length (by rw [List.length_append, hrot_sp.1]; omega),
              List.take_append, List.take_of_length_le (by omega)]
          rw [htk, decWordSurplus_append, hpre_end]
          linarith [hrot_sp.2.2.2.2 (j - preAll.length) (by omega)]
        · have htk : (padFn wrot').take j = preAll ++ wrot' ++ sufAll.take (j - (preAll.length + L)) := by
            dsimp only [padFn]
            rw [List.take_append, List.take_of_length_le (by rw [List.length_append, hrot_sp.1]; omega),
              List.length_append, hrot_sp.1]
          rw [htk, decWordSurplus_append, hpw_end, decWordSurplus_append, hpre_end, hrot_sp.2.2.2.1]
          have h1 := decWordSurplus_ge_neg_len cstar (sufAll.take (j - (preAll.length + L)))
          have h2 : ((sufAll.take (j - (preAll.length + L))).length : ℝ) ≤ 3 := by
            have hsuflen : sufAll.length ≤ 3 := by
              dsimp only [sufAll, q_pad]; simp only [List.length_append, List.length_replicate]; omega
            have htk_le : (sufAll.take (j - (preAll.length + L))).length ≤ 3 := by
              rw [List.length_take]; exact (Nat.min_le_right _ _).trans hsuflen
            exact_mod_cast htk_le
          linarith [hSL_lo]
  refine ⟨D_n, ?_⟩
  let targetSet : Set (List Bool) :=
    {w : List Bool | w.length = n ∧ decWalkEnd 0 w = 0 ∧ decWordProd 0 w = D_n ∧
      (∀ j ≤ n, 0 ≤ decWordSurplus 0 (w.take j)) ∧ decWordSurplus 0 w ≤ 130}
  have htarget_fin : targetSet.Finite := by
    have hsub : targetSet ⊆ ((Finset.univ : Finset (Fin n → Bool)).image List.ofFn : Set (List Bool)) := by
      intro w hw
      rw [Finset.mem_coe]
      refine Finset.mem_image.mpr ⟨fun i => w[i.val]'(hw.1.symm ▸ i.isLt), Finset.mem_univ _, ?_⟩
      apply List.ext_getElem (by simp [hw.1])
      intro i hi1 hi2; simp
    exact (Finset.finite_toSet _).subset hsub
  have hcard_ge : ((rotSet cstar).card : ℝ) ≤ (targetSet.ncard : ℝ) := by
    have hsub : (((rotSet cstar).image padFn) : Set (List Bool)) ⊆ targetSet := by
      intro w hw; obtain ⟨wrot, hwr, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
      exact hpad_good wrot hwr
    have h1 := Set.ncard_le_ncard hsub htarget_fin
    rw [Set.ncard_coe_finset, Finset.card_image_of_injective _ hpad_inj] at h1
    exact_mod_cast h1
  have heuler_eq : (eulerFin.card : ℝ) = (eulerSet.ncard : ℝ) := by
    dsimp only [eulerFin]; rw [Set.ncard_eq_toFinset_card eulerSet heuler_fin]
  have hL_le : (L : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : L ≤ n + 1)
  have hrot_ge : (eulerSet.ncard : ℝ) / (5 * ((n + 1 : ℕ) : ℝ)) ≤ ((rotSet cstar).card : ℝ) := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 5 * ((n + 1 : ℕ) : ℝ)), ← heuler_eq]
    have h1 : (eulerFin.card : ℝ) ≤ 5 * (L : ℝ) * ((rotSet cstar).card : ℝ) := by exact_mod_cast hcstar_card
    calc (eulerFin.card : ℝ)
        ≤ (5 * (L : ℝ)) * ((rotSet cstar).card : ℝ) := h1
      _ ≤ (5 * ((n + 1 : ℕ) : ℝ)) * ((rotSet cstar).card : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = ((rotSet cstar).card : ℝ) * (5 * ((n + 1 : ℕ) : ℝ)) := by ring
  have hpow_shift : ((1 / 5 : ℝ) * (2 : ℝ) ^ (-(totalErr + 100 * H_f))) * ((n + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) *
        (2 : ℝ) ^ (H_f * (n : ℝ)) =
      ((2 : ℝ) ^ (H_f * (m : ℝ) - totalErr) / ((n + 1 : ℕ) : ℝ) ^ 9) / (5 * ((n + 1 : ℕ) : ℝ)) := by
    have hm_r : (m : ℝ) = (n : ℝ) - 100 := by rw [hm_eq, Nat.cast_sub (by omega)]; norm_num
    have hpow10 : ((n + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) = (((n + 1 : ℕ) : ℝ) ^ 9 * ((n + 1 : ℕ) : ℝ))⁻¹ := by
      rw [Real.rpow_neg (by positivity), show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, pow_succ]
    have h2split : (2 : ℝ) ^ (-(totalErr + 100 * H_f)) * (2 : ℝ) ^ (H_f * (n : ℝ)) =
        (2 : ℝ) ^ (H_f * (m : ℝ) - totalErr) := by
      rw [← Real.rpow_add (by norm_num), hm_r]; congr 1; ring
    rw [hpow10, div_div, show ((n + 1 : ℕ) : ℝ) ^ 9 * (5 * ((n + 1 : ℕ) : ℝ)) =
      5 * (((n + 1 : ℕ) : ℝ) ^ 9 * ((n + 1 : ℕ) : ℝ)) by ring, ← h2split]
    ring
  rw [hpow_shift]
  exact (div_le_div_of_nonneg_right heuler_lb (by positivity)).trans (hrot_ge.trans hcard_ge)

private theorem choose_succ_mul_succ_eq (m r : ℕ) (hrm : r ≤ m) :
    Nat.choose (m + 1) (r + 1) * (r + 1) = Nat.choose m r * (m + 1) := by
  have h1 : Nat.choose (m + 1) (r + 1) = Nat.choose m r + Nat.choose m (r + 1) :=
    Nat.choose_succ_succ m r
  have h2 : Nat.choose m (r + 1) * (r + 1) = Nat.choose m r * (m - r) := by
    linarith [Nat.choose_succ_right_eq m r]
  have h3 : (r + 1) + (m - r) = m + 1 := by omega
  rw [h1, add_mul, h2, ← mul_add, h3]

private lemma dec_tilted_flow_log_id (x0 x1 x2 x3 x4 x5 : ℝ) :
    x0 * (-1) + x1 * (-1) + x2 * Real.logb 2 (15 / 4) +
      x3 * Real.logb 2 (35 / 16) + x4 * (-4) + x5 * Real.logb 2 (9 / 8) =
    x0 * (-1) + (x2 + x3) * Real.logb 2 (5 / 2) +
    (x4 + x5) * (-1) + x1 * Real.logb 2 (1 / 2) +
    x4 * (-1) + x3 * Real.logb 2 (7 / 2) +
    (x3 + x4 + x5) * (-1) + x2 * Real.logb 2 (3 / 2) +
    (x3 + x4) * (-1) + x5 * Real.logb 2 (9 / 2) := by
  have hl12 : Real.logb 2 (1 / 2) = -1 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div],
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hl15 : Real.logb 2 (5 / 2) + Real.logb 2 (3 / 2) = Real.logb 2 (15 / 4) := by
    rw [← Real.logb_mul (by norm_num) (by norm_num)]; norm_num
  have hl35 : Real.logb 2 (5 / 2) + Real.logb 2 (7 / 2) - 2 = Real.logb 2 (35 / 16) := by
    rw [← Real.logb_mul (by norm_num) (by norm_num)]
    have : Real.logb 2 (35 / 16) = Real.logb 2 ((5 / 2 * (7 / 2)) / 2 ^ (2 : ℕ)) := by norm_num
    rw [this, Real.logb_div (by norm_num) (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]; norm_num
  have hl98 : Real.logb 2 (9 / 2) - 2 = Real.logb 2 (9 / 8) := by
    have h : Real.logb 2 (9 / 8) = Real.logb 2 ((9 / 2) / 2 ^ (2 : ℕ)) := by norm_num
    have h2 : Real.logb 2 ((9 / 2) / 2 ^ (2 : ℕ)) = Real.logb 2 (9 / 2) - 2 := by
      rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]
      push_cast; ring
    linarith
  rw [hl12, ← hl15, ← hl35, ← hl98]; ring

private theorem dec_tilted_flow_counts
    (f0 f1 : Fin 5 → ℝ)
    (hf_pos : ∀ s : Fin 5, 0 < f0 s ∧ 0 < f1 s)
    (hf_sum : ∑ s : Fin 5, (f0 s + f1 s) = 1)
    (hf_bal : ∀ u : Fin 5,
      f0 u + f1 u = ∑ s : Fin 5, ((if decEvenChart s = u then f0 s else 0) +
        (if decOddChart s = u then f1 s else 0)))
    (hf_mean : ∑ s : Fin 5,
      (f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2)) = 0)
    (m : ℕ)
    (hm_ge : ∀ s : Fin 5, (2 : ℝ) ≤ (m : ℝ) * f0 s ∧ (2 : ℝ) ≤ (m : ℝ) * f1 s) :
    ∃ E0 E1 : Fin 5 → ℕ,
      (∀ u : Fin 5, E0 u + E1 u =
        ∑ s : Fin 5, ((if decEvenChart s = u then E0 s else 0) +
          (if decOddChart s = u then E1 s else 0))) ∧
      (∀ s : Fin 5, s ≠ 0 → if decTreeBit s then 1 ≤ E1 s else 1 ≤ E0 s) ∧
      (∀ s : Fin 5, 1 ≤ E0 s ∧ 1 ≤ E1 s) ∧
      (m + 52 ≤ ∑ s : Fin 5, (E0 s + E1 s) ∧ ∑ s : Fin 5, (E0 s + E1 s) ≤ m + 67) ∧
      (30 ≤ ∑ u : Fin 5, ((E0 u : ℝ) * (-1) + (E1 u : ℝ) * Real.logb 2 ((decDigit u : ℝ) / 2)) ∧
        ∑ u : Fin 5, ((E0 u : ℝ) * (-1) + (E1 u : ℝ) * Real.logb 2 ((decDigit u : ℝ) / 2)) ≤ 70) ∧
      (∀ s : Fin 5, |(E0 s : ℝ) - (m : ℝ) * f0 s| ≤ 30 ∧ |(E1 s : ℝ) - (m : ℝ) * f1 s| ≤ 30) := by
  obtain ⟨hbal_eqs, hsum_6, _, hlog154, hlog3516, hlog98⟩ :=
    dec_tilted_flow_bal_and_entropy f0 f1 hf_pos hf_sum hf_bal
  let a1 : ℕ := ⌊(m : ℝ) * f0 0⌋₊
  let a2 : ℕ := ⌊(m : ℝ) * f1 1⌋₊
  let a3 : ℕ := ⌊(m : ℝ) * f1 3⌋₊ + 28
  let a4 : ℕ := ⌊(m : ℝ) * f1 2⌋₊ + 1
  let a5 : ℕ := ⌊(m : ℝ) * f0 2⌋₊ + 1
  let a6 : ℕ := ⌊(m : ℝ) * f1 4⌋₊ + 1
  let E0 : Fin 5 → ℕ := fun s => match s.val with
    | 0 => a1 | 1 => a5 + a6 | 2 => a5 | 3 => a4 + a5 + a6 | _ => a4 + a5
  let E1 : Fin 5 → ℕ := fun s => match s.val with
    | 0 => a3 + a4 | 1 => a2 | 2 => a4 | 3 => a3 | _ => a6
  have hE0_vals : E0 0 = a1 ∧ E0 1 = a5 + a6 ∧ E0 2 = a5 ∧ E0 3 = a4 + a5 + a6 ∧ E0 4 = a4 + a5 :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hE1_vals : E1 0 = a3 + a4 ∧ E1 1 = a2 ∧ E1 2 = a4 ∧ E1 3 = a3 ∧ E1 4 = a6 :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hE_bal : ∀ u : Fin 5, E0 u + E1 u =
      ∑ s : Fin 5, ((if decEvenChart s = u then E0 s else 0) +
        (if decOddChart s = u then E1 s else 0)) := by
    intro u
    rw [Fin.sum_univ_five]
    have hev : decEvenChart 0 = 0 ∧ decEvenChart 1 = 3 ∧ decEvenChart 2 = 1 ∧
        decEvenChart 3 = 4 ∧ decEvenChart 4 = 2 := by decide
    have hodd : decOddChart 0 = 3 ∧ decOddChart 1 = 1 ∧ decOddChart 2 = 0 ∧
        decOddChart 3 = 0 ∧ decOddChart 4 = 1 := by decide
    fin_cases u <;> simp [hev, hodd, E0, E1] <;> omega
  have hE_tree : ∀ s : Fin 5, s ≠ 0 → if decTreeBit s then 1 ≤ E1 s else 1 ≤ E0 s := by
    intro s hs
    fin_cases s
    · exact absurd rfl hs
    · simp [decTreeBit, E0, a5]; omega
    · simp [decTreeBit, E0, a5]
    · simp [decTreeBit, E1, a3]
    · simp [decTreeBit, E0, a4]; omega
  have hE_pos : ∀ s : Fin 5, 1 ≤ E0 s ∧ 1 ≤ E1 s := by
    have hfl_ge2 : ∀ s : Fin 5, 2 ≤ ⌊(m : ℝ) * f0 s⌋₊ ∧ 2 ≤ ⌊(m : ℝ) * f1 s⌋₊ := fun s =>
      ⟨Nat.le_floor (hm_ge s).1, Nat.le_floor (hm_ge s).2⟩
    have ha1_ge : 2 ≤ a1 := (hfl_ge2 0).1
    have ha2_ge : 2 ≤ a2 := (hfl_ge2 1).2
    have ha3_ge : 28 ≤ a3 := by dsimp only [a3]; omega
    have ha4_ge : 1 ≤ a4 := by dsimp only [a4]; omega
    have ha5_ge : 1 ≤ a5 := by dsimp only [a5]; omega
    have ha6_ge : 1 ≤ a6 := by dsimp only [a6]; omega
    intro s
    match s with
    | ⟨0, _⟩ => exact ⟨by change 1 ≤ a1; omega, by change 1 ≤ a3 + a4; omega⟩
    | ⟨1, _⟩ => exact ⟨by change 1 ≤ a5 + a6; omega, by change 1 ≤ a2; omega⟩
    | ⟨2, _⟩ => exact ⟨by change 1 ≤ a5; omega, by change 1 ≤ a4; omega⟩
    | ⟨3, _⟩ => exact ⟨by change 1 ≤ a4 + a5 + a6; omega, by change 1 ≤ a3; omega⟩
    | ⟨4, _⟩ => exact ⟨by change 1 ≤ a4 + a5; omega, by change 1 ≤ a6; omega⟩
  let L : ℕ := ∑ s : Fin 5, (E0 s + E1 s)
  have hL_eq : L = a1 + a2 + 2 * a3 + 4 * a4 + 4 * a5 + 3 * a6 := by
    dsimp only [L]; rw [Fin.sum_univ_five]; simp only [hE0_vals, hE1_vals]; omega
  have hfl_bounds : ∀ x : ℝ, 0 ≤ x → x - 1 < (⌊x⌋₊ : ℝ) ∧ (⌊x⌋₊ : ℝ) ≤ x := fun x hx =>
    ⟨by linarith [Nat.lt_floor_add_one x], Nat.floor_le hx⟩
  have h1 := hfl_bounds ((m : ℝ) * f0 0) (mul_nonneg (Nat.cast_nonneg m) (hf_pos 0).1.le)
  have h2 := hfl_bounds ((m : ℝ) * f1 1) (mul_nonneg (Nat.cast_nonneg m) (hf_pos 1).2.le)
  have h3 := hfl_bounds ((m : ℝ) * f1 3) (mul_nonneg (Nat.cast_nonneg m) (hf_pos 3).2.le)
  have h4 := hfl_bounds ((m : ℝ) * f1 2) (mul_nonneg (Nat.cast_nonneg m) (hf_pos 2).2.le)
  have h5 := hfl_bounds ((m : ℝ) * f0 2) (mul_nonneg (Nat.cast_nonneg m) (hf_pos 2).1.le)
  have h6 := hfl_bounds ((m : ℝ) * f1 4) (mul_nonneg (Nat.cast_nonneg m) (hf_pos 4).2.le)
  have ha1_lo : (m : ℝ) * f0 0 - 1 < (a1 : ℝ) := h1.1
  have ha1_hi : (a1 : ℝ) ≤ (m : ℝ) * f0 0 := h1.2
  have ha2_lo : (m : ℝ) * f1 1 - 1 < (a2 : ℝ) := h2.1
  have ha2_hi : (a2 : ℝ) ≤ (m : ℝ) * f1 1 := h2.2
  have ha3_lo : (m : ℝ) * f1 3 + 27 < (a3 : ℝ) := by dsimp only [a3]; push_cast; linarith [h3.1]
  have ha3_hi : (a3 : ℝ) ≤ (m : ℝ) * f1 3 + 28 := by dsimp only [a3]; push_cast; linarith [h3.2]
  have ha4_lo : (m : ℝ) * f1 2 < (a4 : ℝ) := by dsimp only [a4]; push_cast; linarith [h4.1]
  have ha4_hi : (a4 : ℝ) ≤ (m : ℝ) * f1 2 + 1 := by dsimp only [a4]; push_cast; linarith [h4.2]
  have ha5_lo : (m : ℝ) * f0 2 < (a5 : ℝ) := by dsimp only [a5]; push_cast; linarith [h5.1]
  have ha5_hi : (a5 : ℝ) ≤ (m : ℝ) * f0 2 + 1 := by dsimp only [a5]; push_cast; linarith [h5.2]
  have ha6_lo : (m : ℝ) * f1 4 < (a6 : ℝ) := by dsimp only [a6]; push_cast; linarith [h6.1]
  have ha6_hi : (a6 : ℝ) ≤ (m : ℝ) * f1 4 + 1 := by dsimp only [a6]; push_cast; linarith [h6.2]
  have hL_range : m + 52 ≤ L ∧ L ≤ m + 67 := by
    have hL_r : (L : ℝ) = (a1 : ℝ) + (a2 : ℝ) + 2 * (a3 : ℝ) + 4 * (a4 : ℝ) + 4 * (a5 : ℝ) + 3 * (a6 : ℝ) := by
      exact_mod_cast hL_eq
    have hm_sum : (m : ℝ) * f0 0 + (m : ℝ) * f1 1 + 2 * ((m : ℝ) * f1 3) +
        4 * ((m : ℝ) * f1 2) + 4 * ((m : ℝ) * f0 2) + 3 * ((m : ℝ) * f1 4) = (m : ℝ) := by
      linear_combination (m : ℝ) * hsum_6
    have hlo : ((m + 52 : ℕ) : ℝ) ≤ (L : ℝ) := by
      push_cast; linarith only [hL_r, hm_sum, ha1_lo, ha2_lo, ha3_lo, ha4_lo, ha5_lo, ha6_lo]
    have hhi : (L : ℝ) ≤ ((m + 67 : ℕ) : ℝ) := by
      push_cast; linarith only [hL_r, hm_sum, ha1_hi, ha2_hi, ha3_hi, ha4_hi, ha5_hi, ha6_hi]
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  let S_L : ℝ := ∑ u : Fin 5, ((E0 u : ℝ) * (-1) + (E1 u : ℝ) * Real.logb 2 ((decDigit u : ℝ) / 2))
  have hSL_bounds : 30 ≤ S_L ∧ S_L ≤ 70 := by
    have hd_vals : (decDigit 0 : ℝ) / 2 = 5 / 2 ∧ (decDigit 1 : ℝ) / 2 = 1 / 2 ∧
        (decDigit 2 : ℝ) / 2 = 7 / 2 ∧ (decDigit 3 : ℝ) / 2 = 3 / 2 ∧
        (decDigit 4 : ℝ) / 2 = 9 / 2 := by unfold decDigit; norm_num
    have hSL_eq : S_L = (a1 : ℝ) * (-1) + (a2 : ℝ) * (-1) + (a3 : ℝ) * Real.logb 2 (15 / 4) +
        (a4 : ℝ) * Real.logb 2 (35 / 16) + (a5 : ℝ) * (-4) + (a6 : ℝ) * Real.logb 2 (9 / 8) := by
      dsimp only [S_L]; rw [Fin.sum_univ_five]
      simp only [hE0_vals, hE1_vals, hd_vals]; push_cast
      linarith [dec_tilted_flow_log_id (a1 : ℝ) (a2 : ℝ) (a3 : ℝ) (a4 : ℝ) (a5 : ℝ) (a6 : ℝ)]
    have hmean_6 : (f0 0) * (-1) + (f1 1) * (-1) + (f1 3) * Real.logb 2 (15 / 4) +
        (f1 2) * Real.logb 2 (35 / 16) + (f0 2) * (-4) + (f1 4) * Real.logb 2 (9 / 8) = 0 := by
      rw [Fin.sum_univ_five] at hf_mean
      simp only [hd_vals] at hf_mean
      have h := dec_tilted_flow_log_id (f0 0) (f1 1) (f1 3) (f1 2) (f0 2) (f1 4)
      rw [hbal_eqs.1, hbal_eqs.2.1, hbal_eqs.2.2.1, hbal_eqs.2.2.2] at hf_mean
      linarith
    have hdiff_eq : S_L = ((a1 : ℝ) - (m : ℝ) * f0 0) * (-1) + ((a2 : ℝ) - (m : ℝ) * f1 1) * (-1) +
        ((a3 : ℝ) - (m : ℝ) * f1 3) * Real.logb 2 (15 / 4) +
        ((a4 : ℝ) - (m : ℝ) * f1 2) * Real.logb 2 (35 / 16) +
        ((a5 : ℝ) - (m : ℝ) * f0 2) * (-4) +
        ((a6 : ℝ) - (m : ℝ) * f1 4) * Real.logb 2 (9 / 8) := by
      rw [hSL_eq]; linear_combination (m : ℝ) * hmean_6
    rw [hdiff_eq]
    have ht3_lo : 40 < ((a3 : ℝ) - (m : ℝ) * f1 3) * Real.logb 2 (15 / 4) := by nlinarith only [ha3_lo, hlog154.1]
    have ht3_hi : ((a3 : ℝ) - (m : ℝ) * f1 3) * Real.logb 2 (15 / 4) < 56 := by nlinarith only [ha3_hi, ha3_lo, hlog154.2]
    have ht4_lo : 0 < ((a4 : ℝ) - (m : ℝ) * f1 2) * Real.logb 2 (35 / 16) := by nlinarith only [ha4_lo, hlog3516.1]
    have ht4_hi : ((a4 : ℝ) - (m : ℝ) * f1 2) * Real.logb 2 (35 / 16) < 2 := by nlinarith only [ha4_hi, ha4_lo, hlog3516.2]
    have ht6_lo : 0 < ((a6 : ℝ) - (m : ℝ) * f1 4) * Real.logb 2 (9 / 8) := by nlinarith only [ha6_lo, hlog98.1]
    have ht6_hi : ((a6 : ℝ) - (m : ℝ) * f1 4) * Real.logb 2 (9 / 8) < 1 := by nlinarith only [ha6_hi, ha6_lo, hlog98.2]
    constructor
    · linarith only [ha1_hi, ha2_hi, ha5_hi, ht3_lo, ht4_lo, ht6_lo]
    · linarith only [ha1_lo, ha2_lo, ha5_lo, ht3_hi, ht4_hi, ht6_hi]
  have hE_diff : ∀ s : Fin 5,
      |(E0 s : ℝ) - (m : ℝ) * f0 s| ≤ 30 ∧ |(E1 s : ℝ) - (m : ℝ) * f1 s| ≤ 30 := by
    have hmf10 : (m : ℝ) * f1 0 = (m : ℝ) * f1 2 + (m : ℝ) * f1 3 := by rw [hbal_eqs.1]; ring
    have hmf04 : (m : ℝ) * f0 4 = (m : ℝ) * f0 2 + (m : ℝ) * f1 2 := by rw [hbal_eqs.2.1]; ring
    have hmf03 : (m : ℝ) * f0 3 = (m : ℝ) * f1 2 + (m : ℝ) * f0 2 + (m : ℝ) * f1 4 := by rw [hbal_eqs.2.2.1]; ring
    have hmf01 : (m : ℝ) * f0 1 = (m : ℝ) * f0 2 + (m : ℝ) * f1 4 := by rw [hbal_eqs.2.2.2]; ring
    have hd0 : |(E0 0 : ℝ) - (m : ℝ) * f0 0| ≤ 30 ∧ |(E1 0 : ℝ) - (m : ℝ) * f1 0| ≤ 30 := by
      rw [hE0_vals.1, hE1_vals.1]; push_cast
      exact ⟨abs_le.mpr ⟨by linarith only [ha1_lo], by linarith only [ha1_hi]⟩,
        abs_le.mpr ⟨by linarith only [hmf10, ha3_lo, ha4_lo], by linarith only [hmf10, ha3_hi, ha4_hi]⟩⟩
    have hd1 : |(E0 1 : ℝ) - (m : ℝ) * f0 1| ≤ 30 ∧ |(E1 1 : ℝ) - (m : ℝ) * f1 1| ≤ 30 := by
      rw [hE0_vals.2.1, hE1_vals.2.1]; push_cast
      exact ⟨abs_le.mpr ⟨by linarith only [hmf01, ha5_lo, ha6_lo], by linarith only [hmf01, ha5_hi, ha6_hi]⟩,
        abs_le.mpr ⟨by linarith only [ha2_lo], by linarith only [ha2_hi]⟩⟩
    have hd2 : |(E0 2 : ℝ) - (m : ℝ) * f0 2| ≤ 30 ∧ |(E1 2 : ℝ) - (m : ℝ) * f1 2| ≤ 30 := by
      rw [hE0_vals.2.2.1, hE1_vals.2.2.1]
      exact ⟨abs_le.mpr ⟨by linarith only [ha5_lo], by linarith only [ha5_hi]⟩,
        abs_le.mpr ⟨by linarith only [ha4_lo], by linarith only [ha4_hi]⟩⟩
    have hd3 : |(E0 3 : ℝ) - (m : ℝ) * f0 3| ≤ 30 ∧ |(E1 3 : ℝ) - (m : ℝ) * f1 3| ≤ 30 := by
      rw [hE0_vals.2.2.2.1, hE1_vals.2.2.2.1]; push_cast
      exact ⟨abs_le.mpr ⟨by linarith only [hmf03, ha4_lo, ha5_lo, ha6_lo],
          by linarith only [hmf03, ha4_hi, ha5_hi, ha6_hi]⟩,
        abs_le.mpr ⟨by linarith only [ha3_lo], by linarith only [ha3_hi]⟩⟩
    have hd4 : |(E0 4 : ℝ) - (m : ℝ) * f0 4| ≤ 30 ∧ |(E1 4 : ℝ) - (m : ℝ) * f1 4| ≤ 30 := by
      rw [hE0_vals.2.2.2.2, hE1_vals.2.2.2.2]; push_cast
      exact ⟨abs_le.mpr ⟨by linarith only [hmf04, ha4_lo, ha5_lo], by linarith only [hmf04, ha4_hi, ha5_hi]⟩,
        abs_le.mpr ⟨by linarith only [ha6_lo], by linarith only [ha6_hi]⟩⟩
    intro s
    match s with
    | ⟨0, _⟩ => exact hd0
    | ⟨1, _⟩ => exact hd1
    | ⟨2, _⟩ => exact hd2
    | ⟨3, _⟩ => exact hd3
    | ⟨4, _⟩ => exact hd4
  exact ⟨E0, E1, hE_bal, hE_tree, hE_pos, hL_range, hSL_bounds, hE_diff⟩

private theorem dec_tilted_flow_part1
    (f0 f1 : Fin 5 → ℝ)
    (hf_pos : ∀ s : Fin 5, 0 < f0 s ∧ 0 < f1 s)
    (hf_sum : ∑ s : Fin 5, (f0 s + f1 s) = 1)
    (hf_bal : ∀ u : Fin 5,
      f0 u + f1 u = ∑ s : Fin 5, ((if decEvenChart s = u then f0 s else 0) +
        (if decOddChart s = u then f1 s else 0)))
    (hf_mean : ∑ s : Fin 5,
      (f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2)) = 0) :
    let H_f : ℝ := ∑ s : Fin 5, (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s))
    let pOf : Fin 5 → ℝ := fun s => f0 s / (f0 s + f1 s)
    let errChart : Fin 5 → ℝ := fun s =>
      30 * (|Real.logb 2 (pOf s)| + |Real.logb 2 (1 - pOf s)|) +
        900 / (pOf s * (1 - pOf s) * Real.log 2)
    let totalErr : ℝ := ∑ s : Fin 5, errChart s
    let fmin : ℝ := (Finset.univ.image (fun s : Fin 5 => min (f0 s) (f1 s))).min'
      (Finset.image_nonempty.mpr Finset.univ_nonempty)
    let N0 : ℕ := max 200 (⌈4 / fmin⌉₊ + 100)
    let c : ℝ := (1 / 5 : ℝ) * (2 : ℝ) ^ (-(totalErr + 100 * H_f))
    ∀ n : ℕ, N0 ≤ n → ∃ D_n : ℕ,
      c * ((n + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H_f * (n : ℝ)) ≤
        ({w : List Bool | w.length = n ∧ decWalkEnd 0 w = 0 ∧ decWordProd 0 w = D_n ∧
          (∀ j ≤ n, 0 ≤ decWordSurplus 0 (w.take j)) ∧ decWordSurplus 0 w ≤ 130}.ncard : ℝ) := by
  classical
  intro H_f pOf errChart totalErr fmin N0 c n hn
  obtain ⟨_, _, _, hlog154, _, _⟩ :=
    dec_tilted_flow_bal_and_entropy f0 f1 hf_pos hf_sum hf_bal
  have hfmin_pos : 0 < fmin := by
    obtain ⟨s, _, hs⟩ := Finset.mem_image.mp
      (Finset.min'_mem (Finset.univ.image (fun s : Fin 5 => min (f0 s) (f1 s)))
        (Finset.image_nonempty.mpr Finset.univ_nonempty))
    dsimp only [fmin]; rw [← hs]; exact lt_min (hf_pos s).1 (hf_pos s).2
  have hfmin_le : ∀ s : Fin 5, fmin ≤ f0 s ∧ fmin ≤ f1 s := fun s => by
    have hle : fmin ≤ min (f0 s) (f1 s) :=
      Finset.min'_le _ _ (Finset.mem_image.mpr ⟨s, Finset.mem_univ _, rfl⟩)
    exact ⟨le_trans hle (min_le_left _ _), le_trans hle (min_le_right _ _)⟩
  have hn200 : 200 ≤ n := le_trans (le_max_left 200 _) hn
  let m : ℕ := n - 100
  have hm_ge : (4 / fmin) ≤ (m : ℝ) :=
    (Nat.le_ceil _).trans (by
      have : ⌈4 / fmin⌉₊ ≤ m := by
        have := le_trans (le_max_right 200 _) hn; dsimp only [m]; omega
      exact_mod_cast this)
  have hm_ge2 : ∀ s : Fin 5, (2 : ℝ) ≤ (m : ℝ) * f0 s ∧ (2 : ℝ) ≤ (m : ℝ) * f1 s := fun s => by
    have h1 : (2 : ℝ) ≤ (m : ℝ) * f0 s := by
      have := mul_le_mul_of_nonneg_right hm_ge (hf_pos s).1.le
      have := mul_le_mul_of_nonneg_left (hfmin_le s).1 (by positivity : 0 ≤ 4 / fmin)
      rw [div_mul_cancel₀ _ hfmin_pos.ne'] at this; linarith
    have h2 : (2 : ℝ) ≤ (m : ℝ) * f1 s := by
      have := mul_le_mul_of_nonneg_right hm_ge (hf_pos s).2.le
      have := mul_le_mul_of_nonneg_left (hfmin_le s).2 (by positivity : 0 ≤ 4 / fmin)
      rw [div_mul_cancel₀ _ hfmin_pos.ne'] at this; linarith
    exact ⟨h1, h2⟩
  obtain ⟨E0, E1, hE_bal, hE_tree, hE_pos, hL_range, hSL_bounds, hE_diff⟩ :=
    dec_tilted_flow_counts f0 f1 hf_pos hf_sum hf_bal hf_mean m hm_ge2
  let L : ℕ := ∑ s : Fin 5, (E0 s + E1 s)
  have hNs_le : ∀ s : Fin 5, E0 s + E1 s ≤ n := fun s => by
    have hleL : E0 s + E1 s ≤ L :=
      Finset.single_le_sum (f := fun u => E0 u + E1 u) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s)
    have := hL_range.2; dsimp only [m] at this; omega
  have hchart_choose : ∀ s : Fin 5,
      (2 : ℝ) ^ ((m : ℝ) * (f0 s + f1 s) * binaryEntropy (pOf s) - errChart s) /
          ((n + 1 : ℕ) : ℝ) ≤
        (Nat.choose (E0 s + E1 s) (E0 s) : ℝ) := fun s =>
    dec_tilted_flow_chart_choose f0 f1 hf_pos E0 E1 m n s
      (hE_pos s).1 (hE_pos s).2 (hNs_le s) (hE_diff s).1 (hE_diff s).2
  have htree_choose : ∀ s : Fin 5, s ≠ 0 →
      (Nat.choose (E0 s + E1 s) (E0 s) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤
        (Nat.choose (E0 s + E1 s - 1) (if decTreeBit s then E0 s else E1 s) : ℝ) := by
    intro s _
    have h0p := (hE_pos s).1; have h1p := (hE_pos s).2
    have hNle := hNs_le s
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ))]
    have hnat : Nat.choose (E0 s + E1 s) (E0 s) ≤
        Nat.choose (E0 s + E1 s - 1) (if decTreeBit s then E0 s else E1 s) * (E0 s + E1 s) := by
      by_cases htb : decTreeBit s = true
      · rw [if_pos htb]
        have hsym : Nat.choose (E0 s + E1 s) (E0 s) = Nat.choose (E0 s + E1 s) (E1 s) := by
          rw [← Nat.choose_symm (by omega : E0 s ≤ E0 s + E1 s), Nat.add_sub_cancel_left]
        have hsym2 : Nat.choose (E0 s + E1 s - 1) (E0 s) = Nat.choose (E0 s + E1 s - 1) (E1 s - 1) := by
          rw [← Nat.choose_symm (by omega : E0 s ≤ E0 s + E1 s - 1)]; congr 1; omega
        rw [hsym, hsym2]
        have hsucc := choose_succ_mul_succ_eq (E0 s + E1 s - 1) (E1 s - 1) (by omega)
        rw [show E0 s + E1 s - 1 + 1 = E0 s + E1 s by omega, show E1 s - 1 + 1 = E1 s by omega] at hsucc
        have h1le : Nat.choose (E0 s + E1 s) (E1 s) ≤ Nat.choose (E0 s + E1 s) (E1 s) * E1 s :=
          Nat.le_mul_of_pos_right _ h1p
        exact h1le.trans_eq hsucc
      · rw [if_neg htb]
        have hsym2 : Nat.choose (E0 s + E1 s - 1) (E1 s) = Nat.choose (E0 s + E1 s - 1) (E0 s - 1) := by
          rw [← Nat.choose_symm (by omega : E1 s ≤ E0 s + E1 s - 1)]; congr 1; omega
        rw [hsym2]
        have hsucc := choose_succ_mul_succ_eq (E0 s + E1 s - 1) (E0 s - 1) (by omega)
        rw [show E0 s + E1 s - 1 + 1 = E0 s + E1 s by omega, show E0 s - 1 + 1 = E0 s by omega] at hsucc
        have h1le : Nat.choose (E0 s + E1 s) (E0 s) ≤ Nat.choose (E0 s + E1 s) (E0 s) * E0 s :=
          Nat.le_mul_of_pos_right _ h0p
        exact h1le.trans_eq hsucc
    have hr : (Nat.choose (E0 s + E1 s) (E0 s) : ℝ) ≤
        (Nat.choose (E0 s + E1 s - 1) (if decTreeBit s then E0 s else E1 s) : ℝ) * ((E0 s + E1 s : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have hle : ((E0 s + E1 s : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : E0 s + E1 s ≤ n + 1)
    exact hr.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
  have heuler_lb : (2 : ℝ) ^ (H_f * (m : ℝ) - totalErr) / ((n + 1 : ℕ) : ℝ) ^ 9 ≤
      ({w : List Bool | w.length = L ∧ decWalkEnd 0 w = 0 ∧
        ∀ u : Fin 5, decWalkEdgeCount 0 u false w = E0 u ∧ decWalkEdgeCount 0 u true w = E1 u}.ncard : ℝ) := by
    have hraw := decimal_eulerian_walk_count_lower_bound.2 E0 E1 hE_bal hE_tree
    have hraw_r : (Nat.choose (E0 0 + E1 0) (E0 0) : ℝ) *
          (∏ s ∈ Finset.univ.erase (0 : Fin 5),
            (Nat.choose (E0 s + E1 s - 1) (if decTreeBit s then E0 s else E1 s) : ℝ)) ≤
        ({w : List Bool | w.length = L ∧ decWalkEnd 0 w = 0 ∧
          ∀ u : Fin 5, decWalkEdgeCount 0 u false w = E0 u ∧ decWalkEdgeCount 0 u true w = E1 u}.ncard : ℝ) := by
      exact_mod_cast hraw
    have hprod_ge : (∏ s : Fin 5,
          ((2 : ℝ) ^ ((m : ℝ) * (f0 s + f1 s) * binaryEntropy (pOf s) - errChart s) / ((n + 1 : ℕ) : ℝ))) /
          ((n + 1 : ℕ) : ℝ) ^ 4 ≤
        (Nat.choose (E0 0 + E1 0) (E0 0) : ℝ) *
          (∏ s ∈ Finset.univ.erase (0 : Fin 5),
            (Nat.choose (E0 s + E1 s - 1) (if decTreeBit s then E0 s else E1 s) : ℝ)) := by
      have h1' : ∏ s ∈ Finset.univ.erase (0 : Fin 5),
            ((Nat.choose (E0 s + E1 s) (E0 s) : ℝ) / ((n + 1 : ℕ) : ℝ)) ≤
          ∏ s ∈ Finset.univ.erase (0 : Fin 5),
            (Nat.choose (E0 s + E1 s - 1) (if decTreeBit s then E0 s else E1 s) : ℝ) :=
        Finset.prod_le_prod₀ (fun s _ => by positivity)
          (fun s hs => htree_choose s (Finset.mem_erase.mp hs).1)
      have h2' : ∏ s ∈ Finset.univ.erase (0 : Fin 5),
            ((Nat.choose (E0 s + E1 s) (E0 s) : ℝ) / ((n + 1 : ℕ) : ℝ)) =
          (∏ s ∈ Finset.univ.erase (0 : Fin 5), (Nat.choose (E0 s + E1 s) (E0 s) : ℝ)) /
            ((n + 1 : ℕ) : ℝ) ^ 4 := by
        rw [Finset.prod_div_distrib, Finset.prod_const]
        have hcard4 : (Finset.univ.erase (0 : Fin 5)).card = 4 := by decide
        rw [hcard4]
      have h3' : (∏ s : Fin 5, (Nat.choose (E0 s + E1 s) (E0 s) : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ 4 =
          (Nat.choose (E0 0 + E1 0) (E0 0) : ℝ) *
            ((∏ s ∈ Finset.univ.erase (0 : Fin 5), (Nat.choose (E0 s + E1 s) (E0 s) : ℝ)) /
              ((n + 1 : ℕ) : ℝ) ^ 4) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun s => (Nat.choose (E0 s + E1 s) (E0 s) : ℝ))
          (Finset.mem_univ 0), mul_div_assoc]
      have h4' : ∏ s : Fin 5,
            ((2 : ℝ) ^ ((m : ℝ) * (f0 s + f1 s) * binaryEntropy (pOf s) - errChart s) / ((n + 1 : ℕ) : ℝ)) ≤
          ∏ s : Fin 5, (Nat.choose (E0 s + E1 s) (E0 s) : ℝ) :=
        Finset.prod_le_prod₀ (fun s _ => by positivity) (fun s _ => hchart_choose s)
      calc (∏ s : Fin 5,
              ((2 : ℝ) ^ ((m : ℝ) * (f0 s + f1 s) * binaryEntropy (pOf s) - errChart s) / ((n + 1 : ℕ) : ℝ))) /
              ((n + 1 : ℕ) : ℝ) ^ 4
          ≤ (∏ s : Fin 5, (Nat.choose (E0 s + E1 s) (E0 s) : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ 4 :=
            div_le_div_of_nonneg_right h4' (by positivity)
        _ = (Nat.choose (E0 0 + E1 0) (E0 0) : ℝ) *
              (∏ s ∈ Finset.univ.erase (0 : Fin 5),
                ((Nat.choose (E0 s + E1 s) (E0 s) : ℝ) / ((n + 1 : ℕ) : ℝ))) := by rw [h3', h2']
        _ ≤ _ := mul_le_mul_of_nonneg_left h1' (Nat.cast_nonneg _)
    have hprod_simp : (∏ s : Fin 5,
          ((2 : ℝ) ^ ((m : ℝ) * (f0 s + f1 s) * binaryEntropy (pOf s) - errChart s) / ((n + 1 : ℕ) : ℝ))) /
          ((n + 1 : ℕ) : ℝ) ^ 4 =
        (2 : ℝ) ^ (H_f * (m : ℝ) - totalErr) / ((n + 1 : ℕ) : ℝ) ^ 9 := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_div, ← pow_add,
        show (5 : ℕ) + 4 = 9 by norm_num]
      have hpow_prod : (∏ s : Fin 5, (2 : ℝ) ^ ((m : ℝ) * (f0 s + f1 s) * binaryEntropy (pOf s) - errChart s)) =
          (2 : ℝ) ^ (∑ s : Fin 5, ((m : ℝ) * (f0 s + f1 s) * binaryEntropy (pOf s) - errChart s)) := by
        rw [Fin.prod_univ_five, Fin.sum_univ_five]
        simp only [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      rw [hpow_prod, Finset.sum_sub_distrib]
      have hsum_H : ∑ s : Fin 5, (m : ℝ) * (f0 s + f1 s) * binaryEntropy (pOf s) = H_f * (m : ℝ) := by
        dsimp only [H_f, pOf]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
      rw [hsum_H]
    rw [hprod_simp] at hprod_ge
    exact hprod_ge.trans hraw_r
  exact dec_tilted_flow_rot_and_pad E0 E1 n m L H_f totalErr rfl hn200 hL_range.1 hL_range.2
    hSL_bounds.1 hSL_bounds.2 hlog154.1 hlog154.2 heuler_lb

private theorem dec_tilted_flow_part2
    {H_f B c : ℝ} {N0 : ℕ} (hc_pos : 0 < c)
    (hpart1 : ∀ n : ℕ, N0 ≤ n → ∃ D_n : ℕ,
      c * ((n + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H_f * (n : ℝ)) ≤
        ({w : List Bool | w.length = n ∧ decWalkEnd 0 w = 0 ∧ decWordProd 0 w = D_n ∧
          (∀ j ≤ n, 0 ≤ decWordSurplus 0 (w.take j)) ∧ decWordSurplus 0 w ≤ B}.ncard : ℝ))
    (M : ℕ) (ns : Fin M → ℕ) (hns : ∀ t : Fin M, N0 ≤ ns t) :
    ∏ t : Fin M, (c * ((ns t + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H_f * (ns t : ℝ))) ≤
      ({w : List Bool | w.length = ∑ t : Fin M, ns t ∧ decWalkEnd 0 w = 0 ∧
        ∃ blocks : Fin M → List Bool,
          w = (List.ofFn blocks).flatten ∧
          ∀ t : Fin M, (blocks t).length = ns t ∧ decWalkEnd 0 (blocks t) = 0 ∧
            (∀ j ≤ ns t, 0 ≤ decWordSurplus 0 ((blocks t).take j)) ∧
            decWordSurplus 0 (blocks t) ≤ B}.ncard : ℝ) := by
  classical
  let blkSet : (t : Fin M) → Finset (List Bool) := fun t =>
    ((Finset.univ : Finset (Fin (ns t) → Bool)).image List.ofFn).filter fun w =>
      w.length = ns t ∧ decWalkEnd 0 w = 0 ∧
      (∀ j ≤ ns t, 0 ≤ decWordSurplus 0 (w.take j)) ∧ decWordSurplus 0 w ≤ B
  let prodSet : Finset (Fin M → List Bool) := Fintype.piFinset blkSet
  let cat : (Fin M → List Bool) → List Bool := fun blocks => (List.ofFn blocks).flatten
  have hflatten_inj : ∀ {L1 L2 : List (List Bool)},
      L1.length = L2.length →
      (∀ i (h1 : i < L1.length) (h2 : i < L2.length), L1[i].length = L2[i].length) →
      L1.flatten = L2.flatten → L1 = L2 := by
    intro L1; induction L1 with
    | nil => intro L2 hlen _ _; cases L2 with | nil => rfl | cons _ _ => simp at hlen
    | cons a L1 ih =>
      intro L2 hlen hlens hflat
      cases L2 with
      | nil => simp at hlen
      | cons b L2 =>
        simp only [List.flatten_cons] at hflat
        have hpair := List.append_inj hflat (hlens 0 (by simp) (by simp))
        rw [hpair.1, ih (by simp at hlen; omega)
          (fun i h1 h2 => hlens (i + 1) (by simp; omega) (by simp; omega)) hpair.2]
  have hcat_inj : Set.InjOn cat (prodSet : Set (Fin M → List Bool)) := by
    intro b1 hb1 b2 hb2 heq
    have hlen1 : ∀ t : Fin M, (b1 t).length = ns t := fun t =>
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hb1) t)).2.1
    have hlen2 : ∀ t : Fin M, (b2 t).length = ns t := fun t =>
      (Finset.mem_filter.mp (Fintype.mem_piFinset.mp (Finset.mem_coe.mp hb2) t)).2.1
    have hlists : List.ofFn b1 = List.ofFn b2 :=
      hflatten_inj (by simp) (fun i h1 h2 => by simp at h1 h2 ⊢; rw [hlen1, hlen2]) heq
    funext t
    have := congrArg (fun L => L[t.val]?) hlists
    simpa [List.getElem?_ofFn, t.isLt] using this
  have hcat_end : ∀ blocks ∈ prodSet, (cat blocks).length = ∑ t : Fin M, ns t ∧ decWalkEnd 0 (cat blocks) = 0 := by
    intro blocks hb
    have hprop : ∀ t : Fin M, (blocks t).length = ns t ∧ decWalkEnd 0 (blocks t) = 0 := fun t => by
      have h := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hb t)).2
      exact ⟨h.1, h.2.1⟩
    constructor
    · dsimp only [cat]; rw [List.length_flatten, List.map_ofFn, list_sum_ofFn]
      exact Finset.sum_congr rfl fun t _ => (hprop t).1
    · have hflat_end : ∀ Ls : List (List Bool), (∀ l ∈ Ls, decWalkEnd 0 l = 0) →
          decWalkEnd 0 Ls.flatten = 0 := by
        intro Ls; induction Ls with
        | nil => intro _; rfl
        | cons l Ls ihL =>
          intro hLs
          simp only [List.flatten_cons, decWalkEnd_append]
          rw [hLs l List.mem_cons_self]
          exact ihL (fun l' hl' => hLs l' (List.mem_cons_of_mem l hl'))
      exact hflat_end (List.ofFn blocks) (fun l hl => by
        obtain ⟨t, rfl⟩ := List.mem_ofFn.mp hl; exact (hprop t).2)
  let tgtSet : Set (List Bool) :=
    {w : List Bool | w.length = ∑ t : Fin M, ns t ∧ decWalkEnd 0 w = 0 ∧
      ∃ blocks : Fin M → List Bool,
        w = (List.ofFn blocks).flatten ∧
        ∀ t : Fin M, (blocks t).length = ns t ∧ decWalkEnd 0 (blocks t) = 0 ∧
          (∀ j ≤ ns t, 0 ≤ decWordSurplus 0 ((blocks t).take j)) ∧ decWordSurplus 0 (blocks t) ≤ B}
  have htgt_fin : tgtSet.Finite := by
    have hsub : tgtSet ⊆ ((Finset.univ : Finset (Fin (∑ t : Fin M, ns t) → Bool)).image List.ofFn : Set (List Bool)) := by
      intro w hw; rw [Finset.mem_coe]
      refine Finset.mem_image.mpr ⟨fun i => w[i.val]'(hw.1.symm ▸ i.isLt), Finset.mem_univ _, ?_⟩
      apply List.ext_getElem (by simp [hw.1]); intro i hi1 hi2; simp
    exact (Finset.finite_toSet _).subset hsub
  have hsub : ((prodSet.image cat) : Set (List Bool)) ⊆ tgtSet := by
    intro w hw
    obtain ⟨blocks, hb, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hw)
    obtain ⟨hl, he⟩ := hcat_end blocks hb
    exact ⟨hl, he, blocks, rfl, fun t => (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hb t)).2⟩
  have hcard_ge : ((prodSet.card : ℕ) : ℝ) ≤ (tgtSet.ncard : ℝ) := by
    have h1 := Set.ncard_le_ncard hsub htgt_fin
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hcat_inj] at h1
    exact_mod_cast h1
  have hblk_lb : ∀ t : Fin M,
      c * ((ns t + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H_f * (ns t : ℝ)) ≤ ((blkSet t).card : ℝ) := by
    intro t
    obtain ⟨D_t, hDt⟩ := hpart1 (ns t) (hns t)
    have hsub_t : {w : List Bool | w.length = ns t ∧ decWalkEnd 0 w = 0 ∧ decWordProd 0 w = D_t ∧
        (∀ j ≤ ns t, 0 ≤ decWordSurplus 0 (w.take j)) ∧ decWordSurplus 0 w ≤ B} ⊆ (blkSet t : Set (List Bool)) := by
      intro w hw; rw [Finset.mem_coe]; dsimp only [blkSet]
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨fun i => w[i.val]'(hw.1.symm ▸ i.isLt), Finset.mem_univ _, ?_⟩,
        hw.1, hw.2.1, hw.2.2.2.1, hw.2.2.2.2⟩
      apply List.ext_getElem (by simp [hw.1]); intro i hi1 hi2; simp
    have h1 := Set.ncard_le_ncard hsub_t (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    exact hDt.trans (by exact_mod_cast h1)
  have hprod_card : ((prodSet.card : ℕ) : ℝ) = ∏ t : Fin M, ((blkSet t).card : ℝ) := by
    dsimp only [prodSet]; rw [Fintype.card_piFinset, Nat.cast_prod]
  calc ∏ t : Fin M, (c * ((ns t + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H_f * (ns t : ℝ)))
      ≤ ∏ t : Fin M, ((blkSet t).card : ℝ) :=
        Finset.prod_le_prod₀ (fun t _ => by positivity) (fun t _ => hblk_lb t)
    _ = ((prodSet.card : ℕ) : ℝ) := hprod_card.symm
    _ ≤ (tgtSet.ncard : ℝ) := hcard_ge

private lemma dec_tilted_flow_part3_arith
    {K c h H_f δ a Cbig : ℝ} {k n : ℕ}
    (hK : 0 < K) (hc_pos : 0 < c) (hδ_pos : 0 < δ) (ha_pos : 0 < a)
    (hk_ge1 : 1 ≤ k)
    (ha_eq : (11 : ℝ) * a = (δ / 2) * Real.log 2)
    (hCbig_mul : 10 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ (2 * H_f) * 2 ^ (10 : ℕ) = Cbig * c)
    (hk_gt_big : Cbig / a ^ 11 < (k : ℝ))
    (hHn_ge : (H_f - δ / 2) * (k : ℝ) - 2 * H_f ≤ H_f * (n : ℝ))
    (hδ_eq : δ = H_f - (1 - h)) :
    10 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ ((1 - h) * (k : ℝ)) <
      c * ((k + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H_f * (n : ℝ)) := by
  have h2_gap : Cbig * ((k : ℝ) ^ 10) < (2 : ℝ) ^ ((δ / 2) * (k : ℝ)) := by
    have hexp_ge : (a * (k : ℝ)) ^ 11 ≤ (2 : ℝ) ^ ((δ / 2) * (k : ℝ)) := by
      have h1 : a * (k : ℝ) ≤ Real.exp (a * (k : ℝ)) := by linarith [Real.add_one_le_exp (a * (k : ℝ))]
      have h2 : (a * (k : ℝ)) ^ 11 ≤ Real.exp ((11 : ℝ) * (a * (k : ℝ))) := by
        rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) h1 11
      have h3 : (11 : ℝ) * (a * (k : ℝ)) = (δ / 2) * (k : ℝ) * Real.log 2 := by
        calc (11 : ℝ) * (a * (k : ℝ)) = ((11 : ℝ) * a) * (k : ℝ) := by ring
          _ = ((δ / 2) * Real.log 2) * (k : ℝ) := by rw [ha_eq]
          _ = (δ / 2) * (k : ℝ) * Real.log 2 := by ring
      rw [Real.rpow_def_of_pos (by norm_num), mul_comm (Real.log 2), ← h3]; exact h2
    have hlt : Cbig * (k : ℝ) ^ 10 < (a * (k : ℝ)) ^ 11 := by
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have h1 : Cbig < (k : ℝ) * a ^ 11 := (div_lt_iff₀ (pow_pos ha_pos 11)).mp hk_gt_big
      calc Cbig * (k : ℝ) ^ 10
          < ((k : ℝ) * a ^ 11) * (k : ℝ) ^ 10 := mul_lt_mul_of_pos_right h1 (pow_pos hk_pos 10)
        _ = (a * (k : ℝ)) ^ 11 := by ring
    linarith
  have hk1_10 : ((k + 1 : ℕ) : ℝ) ^ (10 : ℕ) ≤ 2 ^ (10 : ℕ) * (k : ℝ) ^ 10 := by
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
      have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
      push_cast; linarith
    calc ((k + 1 : ℕ) : ℝ) ^ (10 : ℕ) ≤ (2 * (k : ℝ)) ^ (10 : ℕ) :=
          pow_le_pow_left₀ (by positivity) hk1_le 10
      _ = 2 ^ (10 : ℕ) * (k : ℝ) ^ 10 := mul_pow 2 (k : ℝ) 10
  have hk1_pow : ((k + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) = (((k + 1 : ℕ) : ℝ) ^ (10 : ℕ))⁻¹ := by
    rw [Real.rpow_neg (by positivity), show (10 : ℝ) = ((10 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hk1_pow,
    show c * (((k + 1 : ℕ) : ℝ) ^ (10 : ℕ))⁻¹ * (2 : ℝ) ^ (H_f * (n : ℝ)) =
      (c * (2 : ℝ) ^ (H_f * (n : ℝ))) / ((k + 1 : ℕ) : ℝ) ^ (10 : ℕ) by ring,
    lt_div_iff₀ (pow_pos (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ)) 10)]
  have hpow_ge : (2 : ℝ) ^ ((1 - h) * (k : ℝ)) * (2 : ℝ) ^ ((δ / 2) * (k : ℝ)) ≤
      (2 : ℝ) ^ (H_f * (n : ℝ)) * (2 : ℝ) ^ (2 * H_f) := by
    rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    have hlin : (1 - h) * (k : ℝ) + (δ / 2) * (k : ℝ) = (H_f - δ / 2) * (k : ℝ) := by
      rw [hδ_eq]; ring
    linarith
  have hmul1 : (10 * K * (2 : ℝ) ^ h * ((k + 1 : ℕ) : ℝ) ^ (10 : ℕ)) * (2 : ℝ) ^ (2 * H_f) ≤
      c * (Cbig * (k : ℝ) ^ 10) := by
    have hle := mul_le_mul_of_nonneg_left hk1_10 (by positivity :
      0 ≤ 10 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ (2 * H_f))
    calc (10 * K * (2 : ℝ) ^ h * ((k + 1 : ℕ) : ℝ) ^ (10 : ℕ)) * (2 : ℝ) ^ (2 * H_f)
        = (10 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ (2 * H_f)) * ((k + 1 : ℕ) : ℝ) ^ (10 : ℕ) := by ring
      _ ≤ (10 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ (2 * H_f)) * (2 ^ (10 : ℕ) * (k : ℝ) ^ 10) := hle
      _ = (10 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ (2 * H_f) * 2 ^ (10 : ℕ)) * (k : ℝ) ^ 10 := by ring
      _ = (Cbig * c) * (k : ℝ) ^ 10 := by rw [hCbig_mul]
      _ = c * (Cbig * (k : ℝ) ^ 10) := by ring
  have hmul2 : (10 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ ((1 - h) * (k : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (10 : ℕ)) *
        (2 : ℝ) ^ (2 * H_f) <
      c * ((2 : ℝ) ^ ((1 - h) * (k : ℝ)) * (2 : ℝ) ^ ((δ / 2) * (k : ℝ))) := by
    have hpos1 : 0 < (2 : ℝ) ^ ((1 - h) * (k : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
    calc (10 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ ((1 - h) * (k : ℝ)) * ((k + 1 : ℕ) : ℝ) ^ (10 : ℕ)) *
            (2 : ℝ) ^ (2 * H_f)
        = (2 : ℝ) ^ ((1 - h) * (k : ℝ)) *
            ((10 * K * (2 : ℝ) ^ h * ((k + 1 : ℕ) : ℝ) ^ (10 : ℕ)) * (2 : ℝ) ^ (2 * H_f)) := by ring
      _ ≤ (2 : ℝ) ^ ((1 - h) * (k : ℝ)) * (c * (Cbig * (k : ℝ) ^ 10)) :=
          mul_le_mul_of_nonneg_left hmul1 hpos1.le
      _ < (2 : ℝ) ^ ((1 - h) * (k : ℝ)) * (c * (2 : ℝ) ^ ((δ / 2) * (k : ℝ))) :=
          mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left h2_gap hc_pos) hpos1
      _ = c * ((2 : ℝ) ^ ((1 - h) * (k : ℝ)) * (2 : ℝ) ^ ((δ / 2) * (k : ℝ))) := by ring
  have h2H_pos : 0 < (2 : ℝ) ^ (2 * H_f) := Real.rpow_pos_of_pos (by norm_num) _
  have hmul3 : c * ((2 : ℝ) ^ ((1 - h) * (k : ℝ)) * (2 : ℝ) ^ ((δ / 2) * (k : ℝ))) ≤
      (c * (2 : ℝ) ^ (H_f * (n : ℝ))) * (2 : ℝ) ^ (2 * H_f) := by
    calc c * ((2 : ℝ) ^ ((1 - h) * (k : ℝ)) * (2 : ℝ) ^ ((δ / 2) * (k : ℝ)))
        ≤ c * ((2 : ℝ) ^ (H_f * (n : ℝ)) * (2 : ℝ) ^ (2 * H_f)) :=
          mul_le_mul_of_nonneg_left hpow_ge hc_pos.le
      _ = (c * (2 : ℝ) ^ (H_f * (n : ℝ))) * (2 : ℝ) ^ (2 * H_f) := by ring
  exact lt_of_mul_lt_mul_right (lt_of_lt_of_le hmul2 hmul3) h2H_pos.le

private theorem dec_tilted_flow_part3
    {H_f B c : ℝ} {N0 : ℕ} (hH_pos : 0 < H_f) (hH_le1 : H_f ≤ 1) (hc_pos : 0 < c)
    (hlog154_lo : (3 / 2 : ℝ) < Real.logb 2 (15 / 4))
    (hpart1 : ∀ n : ℕ, N0 ≤ n → ∃ D_n : ℕ,
      c * ((n + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H_f * (n : ℝ)) ≤
        ({w : List Bool | w.length = n ∧ decWalkEnd 0 w = 0 ∧ decWordProd 0 w = D_n ∧
          (∀ j ≤ n, 0 ≤ decWordSurplus 0 (w.take j)) ∧ decWordSurplus 0 w ≤ B}.ncard : ℝ))
    (J : ℕ → ℕ)
    (hJ : ∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k ≥ k0, (J (5 * 2 ^ (k + 1)) : ℝ) ≤ (k : ℝ) + ε * (k : ℝ))
    {h K : ℝ} (hh : 1 - H_f < h) (hK : 0 < K) :
    ∃ X Y : ℕ, 1 ≤ Y ∧
      K * (X : ℝ) * (Y : ℝ) ^ (-h) <
        ({n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ j ≤ J X, Y < T10^[j] n}.ncard : ℝ) := by
  classical
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let δ : ℝ := H_f - (1 - h)
  have hδ_pos : 0 < δ := by linarith
  let ε : ℝ := min (1 / 8) (δ / (4 * H_f))
  have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
  obtain ⟨k0, hk0⟩ := hJ ε hε_pos
  let a : ℝ := (δ / 2) * Real.log 2 / 11
  have ha_pos : 0 < a := by positivity
  let Cbig : ℝ := (10 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ (2 * H_f) * 2 ^ (10 : ℕ)) / c
  have hCbig_pos : 0 < Cbig := by positivity
  let k : ℕ := max (max k0 (2 * N0 + 20)) (⌈Cbig / a ^ 11⌉₊ + 1)
  have hk_ge_k0 : k0 ≤ k := le_trans (le_max_left _ _) (le_max_left _ _)
  have hk_ge_N0 : 2 * N0 + 20 ≤ k := le_trans (le_max_right _ _) (le_max_left _ _)
  have hk_gt_big : Cbig / a ^ 11 < (k : ℝ) := by
    have h1 : Cbig / a ^ 11 ≤ (⌈Cbig / a ^ 11⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈Cbig / a ^ 11⌉₊ < k := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
    have h3 : (⌈Cbig / a ^ 11⌉₊ : ℝ) < (k : ℝ) := by exact_mod_cast h2
    linarith
  let A := 5 * 2 ^ k
  let X := 5 * 2 ^ (k + 1)
  let Y := A - 1
  have hY_ge1 : 1 ≤ Y := by
    have : 1 ≤ 2 ^ k := Nat.two_pow_pos k
    dsimp only [Y, A]; omega
  let q : ℕ := J X - k
  have hq_le : (q : ℝ) ≤ ε * (k : ℝ) := by
    have hJ_le := hk0 k hk_ge_k0
    by_cases hJk : k ≤ J X
    · dsimp only [q]; rw [Nat.cast_sub hJk]; linarith
    · have : q = 0 := by dsimp only [q]; omega
      rw [this, Nat.cast_zero]; positivity
  let p_pre : ℕ := q + 1
  let r : ℕ := 2 * p_pre
  have hr_le : r + N0 ≤ k := by
    have hq_r : (q : ℝ) ≤ (1 / 8 : ℝ) * (k : ℝ) :=
      hq_le.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg k))
    have hk_r : (2 * (N0 : ℝ) + 20) ≤ (k : ℝ) := by exact_mod_cast hk_ge_N0
    have hr_r : ((r + N0 : ℕ) : ℝ) ≤ (k : ℝ) := by dsimp only [r, p_pre]; push_cast; linarith
    exact_mod_cast hr_r
  let n := k - r
  have hn_ge : N0 ≤ n := by omega
  obtain ⟨D_n, hDn⟩ := hpart1 n hn_ge
  let goodW : Finset (List Bool) :=
    ((Finset.univ : Finset (Fin n → Bool)).image List.ofFn).filter fun w =>
      w.length = n ∧ decWalkEnd 0 w = 0 ∧ decWordProd 0 w = D_n ∧
      (∀ j ≤ n, 0 ≤ decWordSurplus 0 (w.take j)) ∧ decWordSurplus 0 w ≤ B
  let padW : List Bool → List Bool := fun w => decLoop030 p_pre ++ w
  let startOf : List Bool → ℕ := fun w =>
    Classical.choose (T10_2adic_word_surj (padW w) 0) + 5 * 2 ^ k
  have hstart_spec : ∀ (w : List Bool) (hw : w ∈ goodW),
      A ≤ startOf w ∧ startOf w < X ∧
      (∀ (i : ℕ) (hi : i < k),
        (T10^[i] (startOf w)) % 2 = (if (padW w)[i]'(by
          dsimp only [padW]; rw [List.length_append, (decLoop030_props p_pre).1,
            (Finset.mem_filter.mp hw).2.1]; omega) then 1 else 0) ∧
        (T10^[i] (startOf w)) % 5 = (decWalkEnd 0 ((padW w).take i)).val) := by
    intro w hw
    have hlen_p : (padW w).length = k := by
      dsimp only [padW]; rw [List.length_append, (decLoop030_props p_pre).1, (Finset.mem_filter.mp hw).2.1]; omega
    have hs := Classical.choose_spec (T10_2adic_word_surj (padW w) 0)
    have hs1 : Classical.choose (T10_2adic_word_surj (padW w) 0) < 5 * 2 ^ k := hlen_p ▸ hs.1
    refine ⟨by dsimp only [startOf, A]; omega,
      by dsimp only [startOf, X]; rw [pow_succ']; omega, fun i hi => ?_⟩
    have h2 := hs.2.2 1 i (hlen_p.symm ▸ hi)
    simpa only [startOf, hlen_p, one_mul] using h2
  have hstart_inj : Set.InjOn startOf (goodW : Set (List Bool)) := by
    intro w1 hw1 w2 hw2 heq
    have h1 := Finset.mem_coe.mp hw1; have h2 := Finset.mem_coe.mp hw2
    have hlen1 := (Finset.mem_filter.mp h1).2.1; have hlen2 := (Finset.mem_filter.mp h2).2.1
    apply List.ext_getElem (hlen1.trans hlen2.symm)
    intro i hi1 hi2
    have hp1 := ((hstart_spec w1 h1).2.2 (r + i) (by omega)).1
    have hp2 := ((hstart_spec w2 h2).2.2 (r + i) (by omega)).1
    rw [heq] at hp1
    have hget1 : (padW w1)[r + i]'(by dsimp only [padW]; rw [List.length_append, (decLoop030_props p_pre).1, hlen1]; omega) = w1[i] := by
      dsimp only [padW]
      rw [List.getElem_append_right (by rw [(decLoop030_props p_pre).1]; omega)]
      congr 1; rw [(decLoop030_props p_pre).1]; omega
    have hget2 : (padW w2)[r + i]'(by dsimp only [padW]; rw [List.length_append, (decLoop030_props p_pre).1, hlen2]; omega) = w2[i] := by
      dsimp only [padW]
      rw [List.getElem_append_right (by rw [(decLoop030_props p_pre).1]; omega)]
      congr 1; rw [(decLoop030_props p_pre).1]; omega
    rw [hget1] at hp1; rw [hget2] at hp2
    have hite := hp1.symm.trans hp2
    cases hb1 : w1[i] <;> cases hb2 : w2[i] <;> simp [hb1, hb2] at hite ⊢
  have hstart_good : ∀ w ∈ goodW, 1 ≤ startOf w ∧ startOf w ≤ X ∧ ∀ j ≤ J X, Y < T10^[j] (startOf w) := by
    intro w hw
    have hw_sp := (Finset.mem_filter.mp hw).2
    have hlen_p : (padW w).length = k := by
      dsimp only [padW]; rw [List.length_append, (decLoop030_props p_pre).1, hw_sp.1]; omega
    obtain ⟨hgeA, hltX, hpar⟩ := hstart_spec w hw
    obtain ⟨hl_len, hl_end, hl_surp, hl_pre⟩ := decLoop030_props p_pre
    have hge_orb := T10_orbit_ge_two_pow_decWordSurplus (startOf w) 0 (padW w)
      (fun i hi => hpar i (hlen_p ▸ hi))
    refine ⟨by omega, hltX.le, fun j hj => ?_⟩
    by_cases hjk : j ≤ k
    · have hnn : 0 ≤ decWordSurplus 0 ((padW w).take j) := by
        by_cases hjr : j ≤ r
        · dsimp only [padW]
          rw [List.take_append_of_le_length (by rw [hl_len]; dsimp only [r] at hjr; exact hjr)]
          exact hl_pre j (by dsimp only [r] at hjr; omega)
        · dsimp only [padW]
          rw [List.take_append, hl_len, List.take_of_length_le (by rw [hl_len]; dsimp only [r] at hjr; omega),
            decWordSurplus_append, hl_end, hl_surp]
          have h1 := hw_sp.2.2.2.1 (j - 2 * p_pre) (by dsimp only [r, n] at hjr ⊢; omega)
          have h2 : 0 ≤ (p_pre : ℝ) * Real.logb 2 (15 / 4) :=
            mul_nonneg (Nat.cast_nonneg _) (by linarith)
          linarith
      have h1 := hge_orb j (hlen_p.symm ▸ hjk)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ (decWordSurplus 0 ((padW w).take j)) := Real.one_le_rpow (by norm_num) hnn
      have h3 : (startOf w : ℝ) ≤ (T10^[j] (startOf w) : ℝ) := by
        have := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (startOf w))
        linarith
      have h4 : startOf w ≤ T10^[j] (startOf w) := by exact_mod_cast h3
      omega
    · have hsurp_k : (q : ℝ) ≤ decWordSurplus 0 ((padW w).take k) := by
        rw [List.take_of_length_le hlen_p.le]
        dsimp only [padW]
        rw [decWordSurplus_append, hl_end, hl_surp]
        have h1 := hw_sp.2.2.2.1 n le_rfl
        rw [List.take_of_length_le hw_sp.1.le] at h1
        have h2 : (q : ℝ) ≤ (p_pre : ℝ) * Real.logb 2 (15 / 4) := by
          dsimp only [p_pre]; push_cast; nlinarith
        linarith
      have hTk_ge : 2 ^ q * startOf w ≤ T10^[k] (startOf w) := by
        have h1 := hge_orb k (hlen_p.symm ▸ le_rfl)
        have h2 : ((2 ^ q : ℕ) : ℝ) ≤ (2 : ℝ) ^ (decWordSurplus 0 ((padW w).take k)) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hsurp_k
        have h3 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (startOf w))
        have h4 : ((2 ^ q * startOf w : ℕ) : ℝ) ≤ (T10^[k] (startOf w) : ℝ) := by
          rw [Nat.cast_mul, mul_comm]; linarith
        exact_mod_cast h4
      have hbuf := halving_buffer_preserves_height T10 T10_halving_bound (startOf w) k q hTk_ge
        (j - k) (by dsimp only [q]; omega)
      rw [show k + (j - k) = j by omega] at hbuf
      have h2 : startOf w ≤ T10^[j] (startOf w) :=
        le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)) hbuf
      omega
  refine ⟨X, Y, hY_ge1, ?_⟩
  have hcard_target : ((goodW.card : ℕ) : ℝ) ≤
      ({n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ j ≤ J X, Y < T10^[j] n}.ncard : ℝ) := by
    have hsub : ((goodW.image startOf) : Set ℕ) ⊆
        {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ j ≤ J X, Y < T10^[j] n} := by
      intro m hm
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hm)
      exact hstart_good w hw
    have hfin : {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ j ≤ J X, Y < T10^[j] n}.Finite :=
      (Finset.Icc 1 X).finite_toSet.subset fun m hm => Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨hm.1, hm.2.1⟩)
    have hle := Set.ncard_le_ncard hsub hfin
    rw [Set.ncard_coe_finset, Finset.card_image_of_injOn hstart_inj] at hle
    exact_mod_cast hle
  have hgoodW_lb : c * ((k + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H_f * (n : ℝ)) ≤ ((goodW.card : ℕ) : ℝ) := by
    have hsub : {w : List Bool | w.length = n ∧ decWalkEnd 0 w = 0 ∧ decWordProd 0 w = D_n ∧
        (∀ j ≤ n, 0 ≤ decWordSurplus 0 (w.take j)) ∧ decWordSurplus 0 w ≤ B} ⊆ (goodW : Set (List Bool)) := by
      intro w hw; rw [Finset.mem_coe]; dsimp only [goodW]
      refine Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
        ⟨fun i => w[i.val]'(hw.1.symm ▸ i.isLt), Finset.mem_univ _, ?_⟩, hw⟩
      apply List.ext_getElem (by simp [hw.1]); intro i hi1 hi2; simp
    have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have hnk : ((n + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ k + 1)
    have hpow_le : ((k + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hnk (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le hc_pos.le)
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (H_f * (n : ℝ))).le
    exact h2.trans (hDn.trans (by exact_mod_cast h1))
  have hY_ge_half : (2 : ℝ) ^ (k - 1) ≤ (Y : ℝ) := by
    have : 2 ^ (k - 1) ≤ Y := by
      have h2 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        obtain ⟨j, hj⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [hj, Nat.add_sub_cancel, pow_succ']
      have hge2 : 1 ≤ 2 ^ (k - 1) := Nat.two_pow_pos _
      dsimp only [Y, A]; omega
    exact_mod_cast this
  have hKXY_le : K * (X : ℝ) * (Y : ℝ) ^ (-h) ≤
      10 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ ((1 - h) * (k : ℝ)) := by
    have hh_pos : 0 < h := by linarith
    have hX_eq : (X : ℝ) = 10 * (2 : ℝ) ^ (k : ℝ) := by
      dsimp only [X]; rw [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat,
        pow_succ', Real.rpow_natCast]; ring
    have hY_pow : (Y : ℝ) ^ (-h) ≤ (2 : ℝ) ^ h * (2 : ℝ) ^ (-h * (k : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos (z := -h) (pow_pos (by norm_num) (k - 1)) hY_ge_half (by linarith)
      have h2 : ((2 : ℝ) ^ (k - 1)) ^ (-h) = (2 : ℝ) ^ h * (2 : ℝ) ^ (-h * (k : ℝ)) := by
        rw [← Real.rpow_natCast (2 : ℝ) (k - 1), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; rw [Nat.cast_sub (by omega : 1 ≤ k)]; push_cast; ring
      linarith
    calc K * (X : ℝ) * (Y : ℝ) ^ (-h)
        ≤ K * (10 * (2 : ℝ) ^ (k : ℝ)) * ((2 : ℝ) ^ h * (2 : ℝ) ^ (-h * (k : ℝ))) := by
          rw [hX_eq]; exact mul_le_mul_of_nonneg_left hY_pow (by positivity)
      _ = 10 * K * (2 : ℝ) ^ h * ((2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-h * (k : ℝ))) := by ring
      _ = 10 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ ((1 - h) * (k : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 2; ring
  have hHn_ge : (H_f - δ / 2) * (k : ℝ) - 2 * H_f ≤ H_f * (n : ℝ) := by
    have hr_le : (r : ℝ) ≤ 2 * ε * (k : ℝ) + 2 := by dsimp only [r, p_pre]; push_cast; linarith
    have h2εH : 2 * ε * H_f ≤ δ / 2 := by
      have h1 : ε ≤ δ / (4 * H_f) := min_le_right _ _
      have h2 := mul_le_mul_of_nonneg_right h1 hH_pos.le
      rw [div_mul_eq_mul_div] at h2
      have h3 : δ * H_f / (4 * H_f) = δ / 4 := by field_simp [hH_pos.ne']
      calc 2 * ε * H_f = 2 * (ε * H_f) := by ring
        _ ≤ 2 * (δ / 4) := by linarith
        _ = δ / 2 := by ring
    have hHr_le : H_f * (r : ℝ) ≤ (δ / 2) * (k : ℝ) + 2 * H_f := by
      calc H_f * (r : ℝ) ≤ H_f * (2 * ε * (k : ℝ) + 2) := mul_le_mul_of_nonneg_left hr_le hH_pos.le
        _ = (2 * ε * H_f) * (k : ℝ) + 2 * H_f := by ring
        _ ≤ (δ / 2) * (k : ℝ) + 2 * H_f := by
            linarith [mul_le_mul_of_nonneg_right h2εH (Nat.cast_nonneg (α := ℝ) k)]
    have hn_eq : (n : ℝ) = (k : ℝ) - (r : ℝ) := by dsimp only [n]; rw [Nat.cast_sub (by omega)]
    rw [hn_eq, mul_sub, sub_mul]; linarith
  have hstrict : 10 * K * (2 : ℝ) ^ h * (2 : ℝ) ^ ((1 - h) * (k : ℝ)) <
      c * ((k + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H_f * (n : ℝ)) :=
    dec_tilted_flow_part3_arith hK hc_pos hδ_pos ha_pos (by omega)
      (by dsimp only [a]; ring)
      (by dsimp only [Cbig]; field_simp [hc_pos.ne'])
      hk_gt_big hHn_ge rfl
  linarith

/-- **Theorem 14(a) Decimal Tilted-Flow Word Lower Bound, Multi-Block Concatenation, and `T_10` Deadline Wall
(Paper 4, Theorem 14(a), decimal — conditional ONLY on the atomic balanced zero-mean tilted flow):**
Given ANY positive balanced probability flow `(f0, f1 : Fin 5 → ℝ)` on the 5-chart decimal chain
with zero mean log-multiplier `∑_s (f0 s * (-1) + f1 s * log_2(d_s / 2)) = 0` and Markov entropy
`H_f = ∑_s (f0 s + f1 s) · H_2(f0 s / (f0 s + f1 s))`:
1. *Exact 6-cycle rounding, Eulerian count, rotation, and padding:* There exist `B, c > 0` and `N0`
   such that for all `n ≥ N0`, some multiplier product `D_n` is shared by at least
   `c · (n + 1)^{-10} · 2^{H_f n}` length-`n` words from chart `0` to chart `0` with all prefix
   surpluses `≥ 0` and final surplus `≤ B`.
2. *Multi-block concatenation:* For any finite tuple of block lengths `ns : Fin M → ℕ` (`∀ t, N0 ≤ ns t`),
   concatenating blocks yields at least `∏ t, c (ns t + 1)^{-10} 2^{H_f ns t}` words.
3. *One-sided `T_10` deadline-wall obstruction:* For every deadline `J : ℕ → ℕ` with
   `J(5 · 2^{k+1}) = k + o(k)`, every `h > 1 - H_f`, and every `K > 0`, there exist `X, Y : ℕ`
   (`Y ≥ 1`) with `K · X · Y^{-h} < #{1 ≤ n ≤ X : ∀ j ≤ J X, Y < T10^[j] n}` (a one-sided
   obstruction on the proved range `h > 1 - H_f`, without asserting optimality across all
   deadlines). -/
theorem decimal_tilted_flow_to_words_and_deadline_wall
    (f0 f1 : Fin 5 → ℝ)
    (hf_pos : ∀ s : Fin 5, 0 < f0 s ∧ 0 < f1 s)
    (hf_sum : ∑ s : Fin 5, (f0 s + f1 s) = 1)
    (hf_bal : ∀ u : Fin 5,
      f0 u + f1 u = ∑ s : Fin 5, ((if decEvenChart s = u then f0 s else 0) +
        (if decOddChart s = u then f1 s else 0)))
    (hf_mean : ∑ s : Fin 5,
      (f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2)) = 0) :
    let H_f : ℝ := ∑ s : Fin 5, (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s))
    ∃ (B c : ℝ) (N0 : ℕ), 0 < c ∧
      (∀ n : ℕ, N0 ≤ n → ∃ D_n : ℕ,
        c * ((n + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H_f * (n : ℝ)) ≤
          ({w : List Bool | w.length = n ∧ decWalkEnd 0 w = 0 ∧ decWordProd 0 w = D_n ∧
            (∀ j ≤ n, 0 ≤ decWordSurplus 0 (w.take j)) ∧ decWordSurplus 0 w ≤ B}.ncard : ℝ)) ∧
      (∀ (M : ℕ) (ns : Fin M → ℕ), (∀ t : Fin M, N0 ≤ ns t) →
        ∏ t : Fin M, (c * ((ns t + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H_f * (ns t : ℝ))) ≤
          ({w : List Bool | w.length = ∑ t : Fin M, ns t ∧ decWalkEnd 0 w = 0 ∧
            ∃ blocks : Fin M → List Bool,
              w = (List.ofFn blocks).flatten ∧
              ∀ t : Fin M, (blocks t).length = ns t ∧ decWalkEnd 0 (blocks t) = 0 ∧
                (∀ j ≤ ns t, 0 ≤ decWordSurplus 0 ((blocks t).take j)) ∧
                decWordSurplus 0 (blocks t) ≤ B}.ncard : ℝ)) ∧
      (∀ (J : ℕ → ℕ),
        (∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k ≥ k0, (J (5 * 2 ^ (k + 1)) : ℝ) ≤ (k : ℝ) + ε * (k : ℝ)) →
        ∀ {h K : ℝ}, 1 - H_f < h → 0 < K →
          ∃ X Y : ℕ, 1 ≤ Y ∧
            K * (X : ℝ) * (Y : ℝ) ^ (-h) <
              ({n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ j ≤ J X, Y < T10^[j] n}.ncard : ℝ)) := by
  intro H_f
  obtain ⟨_, _, hH_bounds, hlog154, _, _⟩ :=
    dec_tilted_flow_bal_and_entropy f0 f1 hf_pos hf_sum hf_bal
  let pOf : Fin 5 → ℝ := fun s => f0 s / (f0 s + f1 s)
  let errChart : Fin 5 → ℝ := fun s =>
    30 * (|Real.logb 2 (pOf s)| + |Real.logb 2 (1 - pOf s)|) +
      900 / (pOf s * (1 - pOf s) * Real.log 2)
  let totalErr : ℝ := ∑ s : Fin 5, errChart s
  let fmin : ℝ := (Finset.univ.image (fun s : Fin 5 => min (f0 s) (f1 s))).min'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  let N0 : ℕ := max 200 (⌈4 / fmin⌉₊ + 100)
  let c : ℝ := (1 / 5 : ℝ) * (2 : ℝ) ^ (-(totalErr + 100 * H_f))
  have hc_pos : 0 < c := by positivity
  have hpart1 := dec_tilted_flow_part1 f0 f1 hf_pos hf_sum hf_bal hf_mean
  refine ⟨130, c, N0, hc_pos, hpart1,
    fun M ns hns => dec_tilted_flow_part2 hc_pos hpart1 M ns hns,
    fun J hJ h K hh hK => dec_tilted_flow_part3 hH_bounds.1 hH_bounds.2 hc_pos hlog154.1 hpart1 J hJ hh hK⟩

/-- **Theorem 14(a) Perron-Tilted Decimal Flow, Exact Entropy Identity `H = 1 + log_2 ρ`,
and Composed Word-Count / Deadline Wall (Paper 4, Theorem 14(a)):**
From ONLY the atomic Perron–Frobenius left/right eigenvector and stationary-tilt datum
`(t_star, ρ, u, v)` for the primitive `5 × 5` decimal transfer matrix `N_t` (`u_s, v_s > 0`,
`∑_s u_s v_s = 1`, `N_{t_*} v = ρ v`, `u^T N_{t_*} = ρ u^T`, and `u^T N'_{t_*} v = 0`):
1. The tilted flow `f_0(s) = u_s 2^{-t_* - 1} v_{3s mod 5} / ρ`,
   `f_1(s) = u_s (d_s / 2)^{t_*} v_{3(d_s s + 1) mod 5} / (2 ρ)` is strictly positive,
   sums to `1`, satisfies exact chart balance (`inflow = outflow = u_s v_s`), and has zero
   mean log-multiplier `∑_s (f_0(s)(-1) + f_1(s) log_2(d_s / 2)) = 0`.
2. *Exact entropy identity:* `H_f = 1 + log_2 ρ` (equivalently `1 - H_f = -log_2 ρ = σ_{10}`).
3. *Composed word-count, multi-block, and one-sided `T_10` deadline-wall obstruction:* Yields the
   Theorem 14(a) word count (`≥ c (n + 1)^{-10} 2^{(1 + log_2 ρ) n}`), multi-block product bound,
   and one-sided `T_10` deadline-wall obstruction for every `J(5 · 2^{k+1}) = k + o(k)` and every
   `h > -log_2 ρ` (without asserting optimality across all deadlines). -/
theorem decimal_perron_tilt_to_words_and_deadline_wall
    (t_star ρ : ℝ) (hρ : 0 < ρ) (u v : Fin 5 → ℝ)
    (hu_pos : ∀ s : Fin 5, 0 < u s)
    (hv_pos : ∀ s : Fin 5, 0 < v s)
    (huv_norm : ∑ s : Fin 5, u s * v s = 1)
    (hRight : ∀ s : Fin 5,
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (-t_star) * v (decEvenChart s) +
        ((decDigit s : ℝ) / 2) ^ t_star * v (decOddChart s)) = ρ * v s)
    (hLeft : ∀ s_out : Fin 5,
      ∑ s : Fin 5,
        ((if decEvenChart s = s_out then u s * (2 : ℝ) ^ (-t_star) / 2 else 0) +
         (if decOddChart s = s_out then u s * ((decDigit s : ℝ) / 2) ^ t_star / 2 else 0)) =
        ρ * u s_out)
    (hStat : ∑ s : Fin 5,
      u s * ((2 : ℝ) ^ (-t_star) * (-1) * v (decEvenChart s) +
        ((decDigit s : ℝ) / 2) ^ t_star * Real.logb 2 ((decDigit s : ℝ) / 2) *
          v (decOddChart s)) = 0) :
    let f0 : Fin 5 → ℝ := fun s => u s * (2 : ℝ) ^ (-t_star) * v (decEvenChart s) / (2 * ρ)
    let f1 : Fin 5 → ℝ := fun s =>
      u s * ((decDigit s : ℝ) / 2) ^ t_star * v (decOddChart s) / (2 * ρ)
    let H : ℝ := 1 + Real.logb 2 ρ
    (∀ s : Fin 5, 0 < f0 s ∧ 0 < f1 s ∧ f0 s + f1 s = u s * v s) ∧
    (∑ s : Fin 5, (f0 s + f1 s) = 1) ∧
    (∑ s : Fin 5, (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s)) = H) ∧
    (∃ (B c : ℝ) (N0 : ℕ), 0 < c ∧
      (∀ n : ℕ, N0 ≤ n → ∃ D_n : ℕ,
        c * ((n + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H * (n : ℝ)) ≤
          ({w : List Bool | w.length = n ∧ decWalkEnd 0 w = 0 ∧ decWordProd 0 w = D_n ∧
            (∀ j ≤ n, 0 ≤ decWordSurplus 0 (w.take j)) ∧ decWordSurplus 0 w ≤ B}.ncard : ℝ)) ∧
      (∀ (M : ℕ) (ns : Fin M → ℕ), (∀ t : Fin M, N0 ≤ ns t) →
        ∏ t : Fin M, (c * ((ns t + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H * (ns t : ℝ))) ≤
          ({w : List Bool | w.length = ∑ t : Fin M, ns t ∧ decWalkEnd 0 w = 0 ∧
            ∃ blocks : Fin M → List Bool,
              w = (List.ofFn blocks).flatten ∧
              ∀ t : Fin M, (blocks t).length = ns t ∧ decWalkEnd 0 (blocks t) = 0 ∧
                (∀ j ≤ ns t, 0 ≤ decWordSurplus 0 ((blocks t).take j)) ∧
                decWordSurplus 0 (blocks t) ≤ B}.ncard : ℝ)) ∧
      (∀ (J : ℕ → ℕ),
        (∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k ≥ k0, (J (5 * 2 ^ (k + 1)) : ℝ) ≤ (k : ℝ) + ε * (k : ℝ)) →
        ∀ {h K : ℝ}, -Real.logb 2 ρ < h → 0 < K →
          ∃ X Y : ℕ, 1 ≤ Y ∧
            K * (X : ℝ) * (Y : ℝ) ^ (-h) <
              ({n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ j ≤ J X, Y < T10^[j] n}.ncard : ℝ))) := by
  intro f0 f1 H
  have hdig_pos : ∀ s : Fin 5, (0 : ℝ) < (decDigit s : ℝ) / 2 := by
    intro s; fin_cases s <;> norm_num [decDigit]
  have hf_pos : ∀ s : Fin 5, 0 < f0 s ∧ 0 < f1 s := by
    intro s
    refine ⟨?_, ?_⟩
    · dsimp only [f0]
      exact div_pos (mul_pos (mul_pos (hu_pos s) (Real.rpow_pos_of_pos (by norm_num) _))
        (hv_pos _)) (by linarith)
    · dsimp only [f1]
      exact div_pos (mul_pos (mul_pos (hu_pos s) (Real.rpow_pos_of_pos (hdig_pos s) _))
        (hv_pos _)) (by linarith)
  have hf_row : ∀ s : Fin 5, f0 s + f1 s = u s * v s := by
    intro s
    have hR := hRight s
    dsimp only [f0, f1]
    have h2ρ : (2 * ρ : ℝ) ≠ 0 := by positivity
    calc u s * (2 : ℝ) ^ (-t_star) * v (decEvenChart s) / (2 * ρ) +
          u s * ((decDigit s : ℝ) / 2) ^ t_star * v (decOddChart s) / (2 * ρ)
        = (u s / ρ) * ((1 / 2 : ℝ) * ((2 : ℝ) ^ (-t_star) * v (decEvenChart s) +
            ((decDigit s : ℝ) / 2) ^ t_star * v (decOddChart s))) := by ring
      _ = (u s / ρ) * (ρ * v s) := by rw [hR]
      _ = u s * v s := by field_simp [hρ.ne']
  have hf_sum : ∑ s : Fin 5, (f0 s + f1 s) = 1 := by
    calc ∑ s : Fin 5, (f0 s + f1 s) = ∑ s : Fin 5, u s * v s :=
          Finset.sum_congr rfl fun s _ => hf_row s
      _ = 1 := huv_norm
  have hf_bal : ∀ s_out : Fin 5,
      f0 s_out + f1 s_out = ∑ s : Fin 5, ((if decEvenChart s = s_out then f0 s else 0) +
        (if decOddChart s = s_out then f1 s else 0)) := by
    intro s_out
    have hL := hLeft s_out
    have hterm : ∀ s : Fin 5,
        (if decEvenChart s = s_out then f0 s else 0) +
          (if decOddChart s = s_out then f1 s else 0) =
        (v s_out / ρ) *
          ((if decEvenChart s = s_out then u s * (2 : ℝ) ^ (-t_star) / 2 else 0) +
           (if decOddChart s = s_out then u s * ((decDigit s : ℝ) / 2) ^ t_star / 2 else 0)) := by
      intro s
      have h1 : (if decEvenChart s = s_out then f0 s else 0) =
          (v s_out / ρ) * (if decEvenChart s = s_out then u s * (2 : ℝ) ^ (-t_star) / 2 else 0) := by
        split_ifs with h
        · dsimp only [f0]; rw [h]; ring
        · ring
      have h2 : (if decOddChart s = s_out then f1 s else 0) =
          (v s_out / ρ) * (if decOddChart s = s_out then u s * ((decDigit s : ℝ) / 2) ^ t_star / 2 else 0) := by
        split_ifs with h
        · dsimp only [f1]; rw [h]; ring
        · ring
      rw [h1, h2, mul_add]
    calc f0 s_out + f1 s_out = u s_out * v s_out := hf_row s_out
      _ = (v s_out / ρ) * (ρ * u s_out) := by field_simp [hρ.ne']
      _ = (v s_out / ρ) * ∑ s : Fin 5,
            ((if decEvenChart s = s_out then u s * (2 : ℝ) ^ (-t_star) / 2 else 0) +
             (if decOddChart s = s_out then u s * ((decDigit s : ℝ) / 2) ^ t_star / 2 else 0)) := by
            rw [hL]
      _ = ∑ s : Fin 5, ((if decEvenChart s = s_out then f0 s else 0) +
            (if decOddChart s = s_out then f1 s else 0)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => (hterm s).symm
  have hf_mean : ∑ s : Fin 5,
      (f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2)) = 0 := by
    have hfactor : ∀ s : Fin 5,
        f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2) =
          (1 / (2 * ρ)) * (u s * ((2 : ℝ) ^ (-t_star) * (-1) * v (decEvenChart s) +
            ((decDigit s : ℝ) / 2) ^ t_star * Real.logb 2 ((decDigit s : ℝ) / 2) *
              v (decOddChart s))) := by
      intro s; dsimp only [f0, f1]; ring
    calc ∑ s : Fin 5, (f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2))
        = (1 / (2 * ρ)) * ∑ s : Fin 5,
            u s * ((2 : ℝ) ^ (-t_star) * (-1) * v (decEvenChart s) +
              ((decDigit s : ℝ) / 2) ^ t_star * Real.logb 2 ((decDigit s : ℝ) / 2) *
                v (decOddChart s)) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ => hfactor s
      _ = 0 := by rw [hStat, mul_zero]
  have hH_eq : ∑ s : Fin 5, (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s)) = H := by
    have hlog2_2 : Real.logb 2 2 = 1 := Real.logb_self_eq_one (by norm_num)
    have hterm_ent : ∀ s : Fin 5,
        (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s)) =
          -t_star * (f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2)) +
            H * (f0 s + f1 s) +
            ((f0 s + f1 s) * Real.logb 2 (v s) -
              f0 s * Real.logb 2 (v (decEvenChart s)) -
              f1 s * Real.logb 2 (v (decOddChart s))) := by
      intro s
      have hs_pos : 0 < f0 s + f1 s := add_pos (hf_pos s).1 (hf_pos s).2
      have h1mp : 1 - f0 s / (f0 s + f1 s) = f1 s / (f0 s + f1 s) := by
        field_simp [hs_pos.ne']; ring
      have hr0 : f0 s / (f0 s + f1 s) =
          (2 : ℝ) ^ (-t_star) * v (decEvenChart s) / (2 * ρ * v s) := by
        rw [hf_row s]; dsimp only [f0]; field_simp [(hu_pos s).ne', (hv_pos s).ne', hρ.ne']
      have hr1 : f1 s / (f0 s + f1 s) =
          ((decDigit s : ℝ) / 2) ^ t_star * v (decOddChart s) / (2 * ρ * v s) := by
        rw [hf_row s]; dsimp only [f1]; field_simp [(hu_pos s).ne', (hv_pos s).ne', hρ.ne']
      have hlog_r0 : Real.logb 2 (f0 s / (f0 s + f1 s)) =
          -t_star + Real.logb 2 (v (decEvenChart s)) - (1 + Real.logb 2 ρ + Real.logb 2 (v s)) := by
        rw [hr0, Real.logb_div (mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (hv_pos _)).ne'
            (mul_pos (mul_pos (by norm_num) hρ) (hv_pos s)).ne',
          Real.logb_mul (Real.rpow_pos_of_pos (by norm_num) _).ne' (hv_pos _).ne',
          Real.logb_mul (mul_pos (by norm_num) hρ).ne' (hv_pos s).ne',
          Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hρ.ne',
          Real.logb_rpow (by norm_num) (by norm_num), hlog2_2]
      have hlog_r1 : Real.logb 2 (f1 s / (f0 s + f1 s)) =
          t_star * Real.logb 2 ((decDigit s : ℝ) / 2) + Real.logb 2 (v (decOddChart s)) -
            (1 + Real.logb 2 ρ + Real.logb 2 (v s)) := by
        rw [hr1, Real.logb_div (mul_pos (Real.rpow_pos_of_pos (hdig_pos s) _) (hv_pos _)).ne'
            (mul_pos (mul_pos (by norm_num) hρ) (hv_pos s)).ne',
          Real.logb_mul (Real.rpow_pos_of_pos (hdig_pos s) _).ne' (hv_pos _).ne',
          Real.logb_mul (mul_pos (by norm_num) hρ).ne' (hv_pos s).ne',
          Real.logb_mul (by norm_num : (2 : ℝ) ≠ 0) hρ.ne',
          Real.logb_rpow_eq_mul_logb_of_pos (hdig_pos s), hlog2_2]
      unfold binaryEntropy
      rw [h1mp]
      have hsimp : (f0 s + f1 s) * -(f0 s / (f0 s + f1 s) * Real.logb 2 (f0 s / (f0 s + f1 s)) +
            f1 s / (f0 s + f1 s) * Real.logb 2 (f1 s / (f0 s + f1 s))) =
          -(f0 s * Real.logb 2 (f0 s / (f0 s + f1 s)) +
            f1 s * Real.logb 2 (f1 s / (f0 s + f1 s))) := by
        field_simp [hs_pos.ne']
      rw [hsimp, hlog_r0, hlog_r1]
      dsimp only [H]; ring
    have htele : ∑ s : Fin 5, ((f0 s + f1 s) * Real.logb 2 (v s) -
          f0 s * Real.logb 2 (v (decEvenChart s)) -
          f1 s * Real.logb 2 (v (decOddChart s))) = 0 := by
      have hswap : ∑ s : Fin 5,
            (f0 s * Real.logb 2 (v (decEvenChart s)) + f1 s * Real.logb 2 (v (decOddChart s))) =
          ∑ s_out : Fin 5, (f0 s_out + f1 s_out) * Real.logb 2 (v s_out) := by
        have h1 : ∑ s : Fin 5, f0 s * Real.logb 2 (v (decEvenChart s)) =
            ∑ s_out : Fin 5, (∑ s : Fin 5, if decEvenChart s = s_out then f0 s else 0) *
              Real.logb 2 (v s_out) := by
          calc ∑ s : Fin 5, f0 s * Real.logb 2 (v (decEvenChart s))
              = ∑ s : Fin 5, ∑ s_out : Fin 5,
                  if decEvenChart s = s_out then f0 s * Real.logb 2 (v s_out) else 0 := by
                  refine Finset.sum_congr rfl fun s _ => ?_
                  simp
            _ = ∑ s_out : Fin 5, ∑ s : Fin 5,
                  if decEvenChart s = s_out then f0 s * Real.logb 2 (v s_out) else 0 :=
                  Finset.sum_comm
            _ = ∑ s_out : Fin 5, (∑ s : Fin 5, if decEvenChart s = s_out then f0 s else 0) *
                  Real.logb 2 (v s_out) := by
                  refine Finset.sum_congr rfl fun s_out _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
        have h2 : ∑ s : Fin 5, f1 s * Real.logb 2 (v (decOddChart s)) =
            ∑ s_out : Fin 5, (∑ s : Fin 5, if decOddChart s = s_out then f1 s else 0) *
              Real.logb 2 (v s_out) := by
          calc ∑ s : Fin 5, f1 s * Real.logb 2 (v (decOddChart s))
              = ∑ s : Fin 5, ∑ s_out : Fin 5,
                  if decOddChart s = s_out then f1 s * Real.logb 2 (v s_out) else 0 := by
                  refine Finset.sum_congr rfl fun s _ => ?_
                  simp
            _ = ∑ s_out : Fin 5, ∑ s : Fin 5,
                  if decOddChart s = s_out then f1 s * Real.logb 2 (v s_out) else 0 :=
                  Finset.sum_comm
            _ = ∑ s_out : Fin 5, (∑ s : Fin 5, if decOddChart s = s_out then f1 s else 0) *
                  Real.logb 2 (v s_out) := by
                  refine Finset.sum_congr rfl fun s_out _ => ?_
                  rw [Finset.sum_mul]
                  refine Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
        rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s_out _ => ?_
        rw [← add_mul, ← Finset.sum_add_distrib, ← hf_bal s_out]
      calc ∑ s : Fin 5, ((f0 s + f1 s) * Real.logb 2 (v s) -
            f0 s * Real.logb 2 (v (decEvenChart s)) -
            f1 s * Real.logb 2 (v (decOddChart s)))
          = ∑ s : Fin 5, (f0 s + f1 s) * Real.logb 2 (v s) -
              ∑ s : Fin 5, (f0 s * Real.logb 2 (v (decEvenChart s)) +
                f1 s * Real.logb 2 (v (decOddChart s))) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun s _ => by ring
        _ = 0 := by rw [hswap, sub_self]
    calc ∑ s : Fin 5, (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s))
        = ∑ s : Fin 5, (-t_star * (f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2)) +
            H * (f0 s + f1 s) +
            ((f0 s + f1 s) * Real.logb 2 (v s) -
              f0 s * Real.logb 2 (v (decEvenChart s)) -
              f1 s * Real.logb 2 (v (decOddChart s)))) :=
            Finset.sum_congr rfl fun s _ => hterm_ent s
      _ = -t_star * ∑ s : Fin 5, (f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2)) +
            H * ∑ s : Fin 5, (f0 s + f1 s) +
            ∑ s : Fin 5, ((f0 s + f1 s) * Real.logb 2 (v s) -
              f0 s * Real.logb 2 (v (decEvenChart s)) -
              f1 s * Real.logb 2 (v (decOddChart s))) := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = H := by rw [hf_mean, hf_sum, htele]; ring
  have hmain := decimal_tilted_flow_to_words_and_deadline_wall f0 f1 hf_pos hf_sum hf_bal hf_mean
  rw [hH_eq] at hmain
  refine ⟨fun s => ⟨(hf_pos s).1, (hf_pos s).2, hf_row s⟩, hf_sum, hH_eq, ?_⟩
  obtain ⟨B, c, N0, hc, hp1, hp2, hp3⟩ := hmain
  refine ⟨B, c, N0, hc, hp1, hp2, fun J hJ h K hh hK => hp3 J hJ ?_ hK⟩
  dsimp only [H]; linarith

/-! ## 17. Unconditional Decimal Perron–Frobenius Stationary Tilt, Global Pressure Minimum, and Deadline Wall (Discharging the Tilted-Flow Input; Bounded SAT Reports Remain Outside Lean in `U5`) -/

private noncomputable def decPerronE (t : ℝ) : ℝ := (2 : ℝ) ^ (-t)

private noncomputable def decPerronA (s : Fin 5) (t : ℝ) : ℝ := ((decDigit s : ℝ) / 2) ^ t

private noncomputable def decPerronPoly (t x : ℝ) : ℝ :=
  x ^ 4 - decPerronE t * x ^ 3 - decPerronA 0 t * decPerronA 3 t * x ^ 2 -
    (decPerronE t) ^ 2 * decPerronA 4 t * x -
    (decPerronE t) ^ 2 * ((decPerronE t) ^ 2 + decPerronA 0 t * decPerronA 2 t)

private noncomputable def decPerronQ (t x : ℝ) : ℝ :=
  x ^ 2 - decPerronE t * x - decPerronA 0 t * decPerronA 3 t -
    (decPerronE t) ^ 2 * decPerronA 4 t / x -
    (decPerronE t) ^ 2 * ((decPerronE t) ^ 2 + decPerronA 0 t * decPerronA 2 t) / x ^ 2

private lemma decPerronE_pos (t : ℝ) : 0 < decPerronE t :=
  Real.rpow_pos_of_pos (by norm_num) _

private lemma decPerronA_pos (s : Fin 5) (t : ℝ) : 0 < decPerronA s t := by
  have hd : (0 : ℝ) < (decDigit s : ℝ) / 2 := by
    fin_cases s <;> unfold decDigit <;> norm_num
  exact Real.rpow_pos_of_pos hd t

private lemma decPerronPoly_eq_mul_Q {t x : ℝ} (hx : x ≠ 0) :
    decPerronPoly t x = x ^ 2 * decPerronQ t x := by
  unfold decPerronPoly decPerronQ
  field_simp [hx]

private lemma decPerronQ_strictMono {t x1 x2 : ℝ} (hx1 : decPerronE t < x1) (hx12 : x1 < x2) :
    decPerronQ t x1 < decPerronQ t x2 := by
  have he_pos : 0 < decPerronE t := decPerronE_pos t
  have hx1_pos : 0 < x1 := lt_trans he_pos hx1
  have hx2_pos : 0 < x2 := lt_trans hx1_pos hx12
  have h1 : x1 ^ 2 - decPerronE t * x1 < x2 ^ 2 - decPerronE t * x2 := by
    have : (x2 - x1) * (x1 + x2 - decPerronE t) > 0 := by nlinarith
    linarith
  have hc1 : 0 < (decPerronE t) ^ 2 * decPerronA 4 t :=
    mul_pos (sq_pos_of_pos he_pos) (decPerronA_pos 4 t)
  have hc2 : 0 < (decPerronE t) ^ 2 * ((decPerronE t) ^ 2 + decPerronA 0 t * decPerronA 2 t) :=
    mul_pos (sq_pos_of_pos he_pos) (add_pos (sq_pos_of_pos he_pos)
      (mul_pos (decPerronA_pos 0 t) (decPerronA_pos 2 t)))
  have h2 : (decPerronE t) ^ 2 * decPerronA 4 t / x2 <
      (decPerronE t) ^ 2 * decPerronA 4 t / x1 :=
    div_lt_div_of_pos_left hc1 hx1_pos hx12
  have hxsq : x1 ^ 2 < x2 ^ 2 := by nlinarith
  have h3 : (decPerronE t) ^ 2 * ((decPerronE t) ^ 2 + decPerronA 0 t * decPerronA 2 t) / x2 ^ 2 <
      (decPerronE t) ^ 2 * ((decPerronE t) ^ 2 + decPerronA 0 t * decPerronA 2 t) / x1 ^ 2 :=
    div_lt_div_of_pos_left hc2 (sq_pos_of_pos hx1_pos) hxsq
  unfold decPerronQ
  linarith

private lemma decPerronPoly_neg_at_E (t : ℝ) : decPerronPoly t (decPerronE t) < 0 := by
  have he := decPerronE_pos t
  have ha0 := decPerronA_pos 0 t
  have ha2 := decPerronA_pos 2 t
  have ha3 := decPerronA_pos 3 t
  have ha4 := decPerronA_pos 4 t
  unfold decPerronPoly
  have h1 : 0 < decPerronA 0 t * decPerronA 3 t * (decPerronE t) ^ 2 := by positivity
  have h2 : 0 < (decPerronE t) ^ 2 * decPerronA 4 t * decPerronE t := by positivity
  have h3 : 0 < (decPerronE t) ^ 2 * ((decPerronE t) ^ 2 + decPerronA 0 t * decPerronA 2 t) := by
    positivity
  linarith

private lemma decPerronPoly_pos_at_four {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    0 < decPerronPoly t 4 := by
  have he_le : decPerronE t ≤ 1 := by
    unfold decPerronE
    calc (2 : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero _
  have ha0_le : decPerronA 0 t ≤ 5 / 2 := by
    unfold decPerronA decDigit
    calc ((5 : ℝ) / 2) ^ t ≤ ((5 : ℝ) / 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ht1
      _ = 5 / 2 := Real.rpow_one _
  have ha2_le : decPerronA 2 t ≤ 7 / 2 := by
    unfold decPerronA decDigit
    calc ((7 : ℝ) / 2) ^ t ≤ ((7 : ℝ) / 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ht1
      _ = 7 / 2 := Real.rpow_one _
  have ha3_le : decPerronA 3 t ≤ 3 / 2 := by
    unfold decPerronA decDigit
    calc ((3 : ℝ) / 2) ^ t ≤ ((3 : ℝ) / 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ht1
      _ = 3 / 2 := Real.rpow_one _
  have ha4_le : decPerronA 4 t ≤ 9 / 2 := by
    unfold decPerronA decDigit
    calc ((9 : ℝ) / 2) ^ t ≤ ((9 : ℝ) / 2) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) ht1
      _ = 9 / 2 := Real.rpow_one _
  have he_pos := decPerronE_pos t
  have ha0_pos := decPerronA_pos 0 t
  have ha2_pos := decPerronA_pos 2 t
  have ha3_pos := decPerronA_pos 3 t
  have ha4_pos := decPerronA_pos 4 t
  have he2_le : (decPerronE t) ^ 2 ≤ 1 := by nlinarith
  have h03 : decPerronA 0 t * decPerronA 3 t ≤ 15 / 4 := by nlinarith
  have h02 : decPerronA 0 t * decPerronA 2 t ≤ 35 / 4 := by nlinarith
  have he4 : (decPerronE t) ^ 2 * decPerronA 4 t ≤ 9 / 2 := by nlinarith
  have hconst : (decPerronE t) ^ 2 * ((decPerronE t) ^ 2 + decPerronA 0 t * decPerronA 2 t) ≤ 10 := by
    nlinarith
  unfold decPerronPoly
  nlinarith

private lemma decPerronX_exists {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ x : ℝ, decPerronE t < x ∧ x < 4 ∧ decPerronPoly t x = 0 := by
  have he_le1 : decPerronE t ≤ 1 := by
    unfold decPerronE
    calc (2 : ℝ) ^ (-t) ≤ (2 : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 := Real.rpow_zero _
  have hcont : ContinuousOn (fun x : ℝ => decPerronPoly t x) (Set.Icc (decPerronE t) 4) := by
    unfold decPerronPoly; fun_prop
  have h0_mem : (0 : ℝ) ∈ Set.Icc (decPerronPoly t (decPerronE t)) (decPerronPoly t 4) :=
    ⟨(decPerronPoly_neg_at_E t).le, (decPerronPoly_pos_at_four ht0 ht1).le⟩
  obtain ⟨x, ⟨hx_lo, hx_hi⟩, hpx⟩ := intermediate_value_Icc (by linarith : decPerronE t ≤ 4) hcont h0_mem
  have hx_gt : decPerronE t < x := by
    rcases eq_or_lt_of_le hx_lo with rfl | hlt
    · linarith [decPerronPoly_neg_at_E t]
    · exact hlt
  have hx_lt : x < 4 := by
    rcases eq_or_lt_of_le hx_hi with rfl | hlt
    · linarith [decPerronPoly_pos_at_four ht0 ht1]
    · exact hlt
  exact ⟨x, hx_gt, hx_lt, hpx⟩

private noncomputable def decPerronX (t : ℝ) : ℝ :=
  if h : 0 ≤ t ∧ t ≤ 1 then Classical.choose (decPerronX_exists h.1 h.2) else 2

private lemma decPerronX_spec {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    decPerronE t < decPerronX t ∧ decPerronX t < 4 ∧ decPerronPoly t (decPerronX t) = 0 := by
  unfold decPerronX
  rw [dite_eq_left ⟨ht0, ht1⟩]
  exact Classical.choose_spec (decPerronX_exists ht0 ht1)

private lemma decPerronX_unique {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hxe : decPerronE t < x) (hpx : decPerronPoly t x = 0) :
    x = decPerronX t := by
  obtain ⟨hX_gt, _, hPX⟩ := decPerronX_spec ht0 ht1
  have hx_pos : 0 < x := lt_trans (decPerronE_pos t) hxe
  have hX_pos : 0 < decPerronX t := lt_trans (decPerronE_pos t) hX_gt
  have hQx : decPerronQ t x = 0 := by
    have := decPerronPoly_eq_mul_Q (t := t) hx_pos.ne'
    rw [hpx] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 2 hx_pos.ne')
  have hQX : decPerronQ t (decPerronX t) = 0 := by
    have := decPerronPoly_eq_mul_Q (t := t) hX_pos.ne'
    rw [hPX] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 2 hX_pos.ne')
  rcases lt_trichotomy x (decPerronX t) with hlt | heq | hgt
  · linarith [decPerronQ_strictMono hxe hlt]
  · exact heq
  · linarith [decPerronQ_strictMono hX_gt hgt]

private lemma decPerronPoly_sign_iff {t x : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hxe : decPerronE t < x) :
    (decPerronPoly t x < 0 ↔ x < decPerronX t) ∧
    (0 < decPerronPoly t x ↔ decPerronX t < x) := by
  obtain ⟨hX_gt, _, hPX⟩ := decPerronX_spec ht0 ht1
  have hx_pos : 0 < x := lt_trans (decPerronE_pos t) hxe
  have hX_pos : 0 < decPerronX t := lt_trans (decPerronE_pos t) hX_gt
  have hQX : decPerronQ t (decPerronX t) = 0 := by
    have := decPerronPoly_eq_mul_Q (t := t) hX_pos.ne'
    rw [hPX] at this
    exact (mul_eq_zero.mp this.symm).resolve_left (pow_ne_zero 2 hX_pos.ne')
  have hQ_eq := decPerronPoly_eq_mul_Q (t := t) hx_pos.ne'
  constructor
  · constructor
    · intro hneg
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hgt
      · linarith
      · have hQpos : 0 < decPerronQ t x := hQX ▸ decPerronQ_strictMono hX_gt hgt
        have : 0 < decPerronPoly t x := by rw [hQ_eq]; exact mul_pos (sq_pos_of_pos hx_pos) hQpos
        linarith
    · intro hlt
      have hQneg : decPerronQ t x < 0 := hQX ▸ decPerronQ_strictMono hxe hlt
      rw [hQ_eq]
      exact mul_neg_of_pos_of_neg (sq_pos_of_pos hx_pos) hQneg
  · constructor
    · intro hpos
      by_contra hle
      push Not at hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · linarith
      · have hQneg : decPerronQ t x < 0 := hQX ▸ decPerronQ_strictMono hxe hlt
        have : decPerronPoly t x < 0 := by
          rw [hQ_eq]; exact mul_neg_of_pos_of_neg (sq_pos_of_pos hx_pos) hQneg
        linarith
    · intro hgt
      have hQpos : 0 < decPerronQ t x := hQX ▸ decPerronQ_strictMono hX_gt hgt
      rw [hQ_eq]
      exact mul_pos (sq_pos_of_pos hx_pos) hQpos

private lemma continuous_decPerronE : Continuous decPerronE := by
  unfold decPerronE
  exact continuous_const.rpow continuous_neg (fun _ => Or.inl (by norm_num))

private lemma continuous_decPerronA (s : Fin 5) : Continuous (decPerronA s) := by
  unfold decPerronA
  have hne : ((decDigit s : ℝ) / 2) ≠ 0 := by fin_cases s <;> unfold decDigit <;> norm_num
  exact continuous_const.rpow continuous_id (fun _ => Or.inl hne)

private lemma continuous_decPerronPoly_left (x : ℝ) : Continuous (fun t : ℝ => decPerronPoly t x) := by
  unfold decPerronPoly
  have he := continuous_decPerronE
  have ha0 := continuous_decPerronA 0
  have ha2 := continuous_decPerronA 2
  have ha3 := continuous_decPerronA 3
  have ha4 := continuous_decPerronA 4
  fun_prop

private lemma continuousOn_decPerronX : ContinuousOn decPerronX (Set.Icc 0 1) := by
  rw [Metric.continuousOn_iff]
  intro t0 ⟨ht0_0, ht0_1⟩ ε hε
  obtain ⟨hX0_gt, _, _⟩ := decPerronX_spec ht0_0 ht0_1
  let δx : ℝ := min (ε / 2) ((decPerronX t0 - decPerronE t0) / 2)
  have hδx_pos : 0 < δx := lt_min (by linarith) (by linarith)
  let xlo : ℝ := decPerronX t0 - δx
  let xhi : ℝ := decPerronX t0 + δx
  have hxlo_gt : decPerronE t0 < xlo := by
    have : δx ≤ (decPerronX t0 - decPerronE t0) / 2 := min_le_right _ _
    dsimp only [xlo]; linarith
  have hxlo_lt : xlo < decPerronX t0 := by dsimp only [xlo]; linarith
  have hxhi_gt : decPerronX t0 < xhi := by dsimp only [xhi]; linarith
  have hp_lo_neg : decPerronPoly t0 xlo < 0 :=
    (decPerronPoly_sign_iff ht0_0 ht0_1 hxlo_gt).1.mpr hxlo_lt
  have hp_hi_pos : 0 < decPerronPoly t0 xhi :=
    (decPerronPoly_sign_iff ht0_0 ht0_1 (lt_trans hX0_gt hxhi_gt)).2.mpr hxhi_gt
  obtain ⟨d1, hd1_pos, hd1⟩ := Metric.continuous_iff.mp continuous_decPerronE t0
    (xlo - decPerronE t0) (by linarith)
  obtain ⟨d2, hd2_pos, hd2⟩ := Metric.continuous_iff.mp (continuous_decPerronPoly_left xlo) t0
    (-decPerronPoly t0 xlo) (by linarith)
  obtain ⟨d3, hd3_pos, hd3⟩ := Metric.continuous_iff.mp (continuous_decPerronPoly_left xhi) t0
    (decPerronPoly t0 xhi) hp_hi_pos
  refine ⟨min d1 (min d2 d3), lt_min hd1_pos (lt_min hd2_pos hd3_pos), ?_⟩
  intro t ⟨ht0, ht1⟩ hdist
  have hd1' : dist t t0 < d1 := lt_of_lt_of_le hdist (min_le_left _ _)
  have hd2' : dist t t0 < d2 := lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_left _ _))
  have hd3' : dist t t0 < d3 := lt_of_lt_of_le hdist (le_trans (min_le_right _ _) (min_le_right _ _))
  have he_lt_xlo : decPerronE t < xlo := by
    have h := hd1 t hd1'
    rw [Real.dist_eq, abs_lt] at h; linarith
  have hplo : decPerronPoly t xlo < 0 := by
    have h := hd2 t hd2'
    rw [Real.dist_eq, abs_lt] at h; linarith
  have hphi : 0 < decPerronPoly t xhi := by
    have h := hd3 t hd3'
    rw [Real.dist_eq, abs_lt] at h; linarith
  have hX_gt_lo : xlo < decPerronX t :=
    (decPerronPoly_sign_iff ht0 ht1 he_lt_xlo).1.mp hplo
  have hX_lt_hi : decPerronX t < xhi :=
    (decPerronPoly_sign_iff ht0 ht1 (lt_trans he_lt_xlo (by dsimp only [xlo, xhi]; linarith))).2.mp hphi
  rw [Real.dist_eq, abs_lt]
  have hδx_le : δx ≤ ε / 2 := min_le_left _ _
  dsimp only [xlo, xhi] at hX_gt_lo hX_lt_hi
  constructor <;> linarith

private noncomputable def decPerronV (t x : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => decPerronE t / decPerronA 0 t
  | ⟨2, _⟩ => (decPerronE t * (decPerronE t / decPerronA 0 t) + decPerronA 2 t) / x
  | ⟨3, _⟩ => (x - decPerronE t) / decPerronA 0 t
  | ⟨4, _⟩ =>
      (decPerronE t * ((decPerronE t * (decPerronE t / decPerronA 0 t) + decPerronA 2 t) / x) +
        decPerronA 4 t * (decPerronE t / decPerronA 0 t)) / x

private noncomputable def decPerronU (t x : ℝ) : Fin 5 → ℝ
  | ⟨0, _⟩ => (decPerronA 3 t * x ^ 2 + (decPerronE t) ^ 2 * decPerronA 2 t) /
      (x ^ 2 * (x - decPerronE t))
  | ⟨1, _⟩ => ((decPerronE t) ^ 3 / x ^ 2 + decPerronA 4 t * decPerronE t / x) /
      (x - decPerronE t)
  | ⟨2, _⟩ => (decPerronE t / x) ^ 2
  | ⟨3, _⟩ => 1
  | ⟨4, _⟩ => decPerronE t / x

private lemma decPerronV_pos {t x : ℝ} (hxe : decPerronE t < x) (s : Fin 5) :
    0 < decPerronV t x s := by
  have he := decPerronE_pos t
  have hx : 0 < x := lt_trans he hxe
  have hxme : 0 < x - decPerronE t := sub_pos.mpr hxe
  have ha0 := decPerronA_pos 0 t
  have ha2 := decPerronA_pos 2 t
  have ha4 := decPerronA_pos 4 t
  fin_cases s <;> dsimp only [decPerronV] <;> positivity

private lemma decPerronU_pos {t x : ℝ} (hxe : decPerronE t < x) (s : Fin 5) :
    0 < decPerronU t x s := by
  have he := decPerronE_pos t
  have hx : 0 < x := lt_trans he hxe
  have hxme : 0 < x - decPerronE t := sub_pos.mpr hxe
  have ha2 := decPerronA_pos 2 t
  have ha3 := decPerronA_pos 3 t
  have ha4 := decPerronA_pos 4 t
  fin_cases s <;> dsimp only [decPerronU] <;> positivity

private lemma decPerron_right_eig {t x : ℝ} (hxe : decPerronE t < x)
    (hpoly : decPerronPoly t x = 0) (s : Fin 5) :
    (1 / 2 : ℝ) * ((2 : ℝ) ^ (-t) * decPerronV t x (decEvenChart s) +
      ((decDigit s : ℝ) / 2) ^ t * decPerronV t x (decOddChart s)) =
    (x / 2) * decPerronV t x s := by
  have he := decPerronE_pos t
  have hx : 0 < x := lt_trans he hxe
  have ha0 := decPerronA_pos 0 t
  have h1a : ((decDigit ⟨1, by decide⟩ : ℝ) / 2) ^ t = decPerronE t := by
    have hd1 : decDigit ⟨1, by decide⟩ = 1 := rfl
    rw [hd1, Nat.cast_one]; unfold decPerronE
    rw [show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℝ) by
        rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div],
      ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  fin_cases s
  · change (1 / 2 : ℝ) * (decPerronE t * 1 + decPerronA 0 t * ((x - decPerronE t) / decPerronA 0 t)) =
      (x / 2) * 1
    field_simp [ha0.ne']; ring
  · change (1 / 2 : ℝ) * (decPerronE t * ((x - decPerronE t) / decPerronA 0 t) +
      ((decDigit ⟨1, by decide⟩ : ℝ) / 2) ^ t * (decPerronE t / decPerronA 0 t)) =
      (x / 2) * (decPerronE t / decPerronA 0 t)
    rw [h1a]; field_simp [ha0.ne']; ring
  · change (1 / 2 : ℝ) * (decPerronE t * (decPerronE t / decPerronA 0 t) +
      decPerronA 2 t * 1) =
      (x / 2) * ((decPerronE t * (decPerronE t / decPerronA 0 t) + decPerronA 2 t) / x)
    field_simp [hx.ne', ha0.ne']
  · change (1 / 2 : ℝ) * (decPerronE t * ((decPerronE t * ((decPerronE t * (decPerronE t / decPerronA 0 t) +
      decPerronA 2 t) / x) + decPerronA 4 t * (decPerronE t / decPerronA 0 t)) / x) +
      decPerronA 3 t * 1) = (x / 2) * ((x - decPerronE t) / decPerronA 0 t)
    have hp : decPerronPoly t x = 0 := hpoly
    unfold decPerronPoly at hp
    field_simp [hx.ne', ha0.ne']
    linarith
  · change (1 / 2 : ℝ) * (decPerronE t * ((decPerronE t * (decPerronE t / decPerronA 0 t) +
      decPerronA 2 t) / x) + decPerronA 4 t * (decPerronE t / decPerronA 0 t)) =
      (x / 2) * ((decPerronE t * ((decPerronE t * (decPerronE t / decPerronA 0 t) +
      decPerronA 2 t) / x) + decPerronA 4 t * (decPerronE t / decPerronA 0 t)) / x)
    field_simp [hx.ne', ha0.ne']

private lemma decPerron_left_eig {t x : ℝ} (hxe : decPerronE t < x)
    (hpoly : decPerronPoly t x = 0) (s_out : Fin 5) :
    ∑ s : Fin 5,
      ((if decEvenChart s = s_out then decPerronU t x s * (2 : ℝ) ^ (-t) / 2 else 0) +
       (if decOddChart s = s_out then decPerronU t x s * ((decDigit s : ℝ) / 2) ^ t / 2 else 0)) =
    (x / 2) * decPerronU t x s_out := by
  have he := decPerronE_pos t
  have hx : 0 < x := lt_trans he hxe
  have hxme : x - decPerronE t ≠ 0 := (sub_pos.mpr hxe).ne'
  have h1a : ((decDigit ⟨1, by decide⟩ : ℝ) / 2) ^ t = decPerronE t := by
    have hd1 : decDigit ⟨1, by decide⟩ = 1 := rfl
    rw [hd1, Nat.cast_one]; unfold decPerronE
    rw [show (1 : ℝ) / 2 = (2 : ℝ) ^ (-1 : ℝ) by
        rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div],
      ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [Fin.sum_univ_five]
  have hev : decEvenChart 0 = 0 ∧ decEvenChart 1 = 3 ∧ decEvenChart 2 = 1 ∧
      decEvenChart 3 = 4 ∧ decEvenChart 4 = 2 := by decide
  have hodd : decOddChart 0 = 3 ∧ decOddChart 1 = 1 ∧ decOddChart 2 = 0 ∧
      decOddChart 3 = 0 ∧ decOddChart 4 = 1 := by decide
  fin_cases s_out <;> simp [hev, hodd]
  · change decPerronU t x 0 * decPerronE t / 2 + decPerronU t x 2 * decPerronA 2 t / 2 +
      decPerronU t x 3 * decPerronA 3 t / 2 = (x / 2) * decPerronU t x 0
    dsimp only [decPerronU]
    field_simp [hx.ne', hxme]; ring
  · change decPerronU t x 1 * ((decDigit ⟨1, by decide⟩ : ℝ) / 2) ^ t / 2 +
      decPerronU t x 2 * decPerronE t / 2 + decPerronU t x 4 * decPerronA 4 t / 2 =
      (x / 2) * decPerronU t x 1
    rw [h1a]; dsimp only [decPerronU]
    field_simp [hx.ne', hxme]; ring
  · change decPerronU t x 4 * decPerronE t / 2 = (x / 2) * decPerronU t x 2
    dsimp only [decPerronU]
    field_simp [hx.ne']
  · change decPerronU t x 0 * decPerronA 0 t / 2 + decPerronU t x 1 * decPerronE t / 2 =
      (x / 2) * decPerronU t x 3
    dsimp only [decPerronU]
    have hp : decPerronPoly t x = 0 := hpoly
    unfold decPerronPoly at hp
    field_simp [hx.ne', hxme]
    linarith
  · change decPerronU t x 3 * decPerronE t / 2 = (x / 2) * decPerronU t x 4
    dsimp only [decPerronU]
    field_simp [hx.ne']

private noncomputable def decPerronStat (t : ℝ) : ℝ :=
  ∑ s : Fin 5,
    decPerronU t (decPerronX t) s *
      (decPerronE t * (-1) * decPerronV t (decPerronX t) (decEvenChart s) +
        decPerronA s t * Real.logb 2 ((decDigit s : ℝ) / 2) *
          decPerronV t (decPerronX t) (decOddChart s))

private lemma continuousOn_decPerronV (s : Fin 5) :
    ContinuousOn (fun t : ℝ => decPerronV t (decPerronX t) s) (Set.Icc 0 1) := by
  have hX := continuousOn_decPerronX
  have he : ContinuousOn decPerronE (Set.Icc 0 1) := continuous_decPerronE.continuousOn
  have ha0 : ContinuousOn (decPerronA 0) (Set.Icc 0 1) := (continuous_decPerronA 0).continuousOn
  have ha2 : ContinuousOn (decPerronA 2) (Set.Icc 0 1) := (continuous_decPerronA 2).continuousOn
  have ha4 : ContinuousOn (decPerronA 4) (Set.Icc 0 1) := (continuous_decPerronA 4).continuousOn
  have hX_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, decPerronX t ≠ 0 := fun t ht =>
    (lt_trans (decPerronE_pos t) (decPerronX_spec ht.1 ht.2).1).ne'
  have ha0_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, decPerronA 0 t ≠ 0 := fun t _ => (decPerronA_pos 0 t).ne'
  fin_cases s <;> unfold decPerronV <;> dsimp only
  · exact continuousOn_const
  · exact he.div ha0 ha0_ne
  · exact ((he.mul (he.div ha0 ha0_ne)).add ha2).div hX hX_ne
  · exact (hX.sub he).div ha0 ha0_ne
  · exact ((he.mul (((he.mul (he.div ha0 ha0_ne)).add ha2).div hX hX_ne)).add
      (ha4.mul (he.div ha0 ha0_ne))).div hX hX_ne

private lemma continuousOn_decPerronU (s : Fin 5) :
    ContinuousOn (fun t : ℝ => decPerronU t (decPerronX t) s) (Set.Icc 0 1) := by
  have hX := continuousOn_decPerronX
  have he : ContinuousOn decPerronE (Set.Icc 0 1) := continuous_decPerronE.continuousOn
  have ha2 : ContinuousOn (decPerronA 2) (Set.Icc 0 1) := (continuous_decPerronA 2).continuousOn
  have ha3 : ContinuousOn (decPerronA 3) (Set.Icc 0 1) := (continuous_decPerronA 3).continuousOn
  have ha4 : ContinuousOn (decPerronA 4) (Set.Icc 0 1) := (continuous_decPerronA 4).continuousOn
  have hX_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, decPerronX t ≠ 0 := fun t ht =>
    (lt_trans (decPerronE_pos t) (decPerronX_spec ht.1 ht.2).1).ne'
  have hXme_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, decPerronX t - decPerronE t ≠ 0 := fun t ht =>
    (sub_pos.mpr (decPerronX_spec ht.1 ht.2).1).ne'
  fin_cases s <;> unfold decPerronU <;> dsimp only
  · exact ((ha3.mul (hX.pow 2)).add ((he.pow 2).mul ha2)).div
      ((hX.pow 2).mul (hX.sub he)) (fun t ht => mul_ne_zero (pow_ne_zero 2 (hX_ne t ht)) (hXme_ne t ht))
  · exact (((he.pow 3).div (hX.pow 2) (fun t ht => pow_ne_zero 2 (hX_ne t ht))).add
      ((ha4.mul he).div hX hX_ne)).div (hX.sub he) hXme_ne
  · exact (he.div hX hX_ne).pow 2
  · exact continuousOn_const
  · exact he.div hX hX_ne

private lemma continuousOn_decPerronStat : ContinuousOn decPerronStat (Set.Icc 0 1) := by
  unfold decPerronStat
  refine continuousOn_finsetSum Finset.univ fun s _ => ?_
  have hU := continuousOn_decPerronU s
  have hVe := continuousOn_decPerronV (decEvenChart s)
  have hVo := continuousOn_decPerronV (decOddChart s)
  have he : ContinuousOn decPerronE (Set.Icc 0 1) := continuous_decPerronE.continuousOn
  have ha : ContinuousOn (decPerronA s) (Set.Icc 0 1) := (continuous_decPerronA s).continuousOn
  exact hU.mul (((he.mul continuousOn_const).mul hVe).add ((ha.mul continuousOn_const).mul hVo))

private lemma decPerronStat_zero_neg : decPerronStat 0 < 0 := by
  have he0 : decPerronE 0 = 1 := by unfold decPerronE; simp
  have ha0 : ∀ s : Fin 5, decPerronA s 0 = 1 := fun s => by unfold decPerronA; simp
  have hX0 : decPerronX 0 = 2 := by
    refine (decPerronX_unique (t := 0) (x := 2) le_rfl (by norm_num) ?_ ?_).symm
    · rw [he0]; norm_num
    · unfold decPerronPoly; rw [he0, ha0 0, ha0 2, ha0 3, ha0 4]; norm_num
  have hV0 : ∀ s : Fin 5, decPerronV 0 2 s = 1 := by
    intro s; fin_cases s <;> dsimp only [decPerronV] <;>
      simp only [he0, ha0] <;> norm_num
  have hU0 : decPerronU 0 2 0 = 5 / 4 ∧ decPerronU 0 2 1 = 3 / 4 ∧
      decPerronU 0 2 2 = 1 / 4 ∧ decPerronU 0 2 3 = 1 ∧ decPerronU 0 2 4 = 1 / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold decPerronU <;> dsimp only <;>
      simp only [he0, ha0] <;> norm_num
  unfold decPerronStat
  rw [hX0, Fin.sum_univ_five]
  have hev : decEvenChart 0 = 0 ∧ decEvenChart 1 = 3 ∧ decEvenChart 2 = 1 ∧
      decEvenChart 3 = 4 ∧ decEvenChart 4 = 2 := by decide
  have hodd : decOddChart 0 = 3 ∧ decOddChart 1 = 1 ∧ decOddChart 2 = 0 ∧
      decOddChart 3 = 0 ∧ decOddChart 4 = 1 := by decide
  have hd : (decDigit 0 : ℝ) / 2 = 5 / 2 ∧ (decDigit 1 : ℝ) / 2 = 1 / 2 ∧
      (decDigit 2 : ℝ) / 2 = 7 / 2 ∧ (decDigit 3 : ℝ) / 2 = 3 / 2 ∧
      (decDigit 4 : ℝ) / 2 = 9 / 2 := by unfold decDigit; norm_num
  simp only [hev, hodd, hV0, hU0, he0, ha0, hd]
  have hl_12 : Real.logb 2 (1 / 2) = -1 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div],
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hlog_neg : Real.logb 2 ((3 ^ 8 * 5 ^ 5 * 7 : ℝ) / (2 ^ 30 : ℝ)) < 0 :=
    Real.logb_neg (by norm_num) (by norm_num) (by norm_num)
  have hlog_expand :
      5 * Real.logb 2 (5 / 2) + 3 * (-1) + Real.logb 2 (7 / 2) +
        4 * Real.logb 2 (3 / 2) + 2 * Real.logb 2 (9 / 2) - 15 =
      Real.logb 2 ((3 ^ 8 * 5 ^ 5 * 7 : ℝ) / (2 ^ 30 : ℝ)) := by
    have hsplit : ∀ a : ℝ, 0 < a → Real.logb 2 (a / 2) = Real.logb 2 a - 1 := fun a ha => by
      rw [Real.logb_div ha.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)]
    have h9 : Real.logb 2 9 = 2 * Real.logb 2 3 := by
      rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.logb_pow]; norm_num
    rw [hsplit 5 (by norm_num), hsplit 7 (by norm_num), hsplit 3 (by norm_num),
      hsplit 9 (by norm_num), h9,
      Real.logb_div (by norm_num) (by norm_num),
      Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_mul (by norm_num) (by norm_num),
      Real.logb_pow, Real.logb_pow, Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)]
    push_cast; ring
  rw [hl_12]
  linarith

private lemma decPerronStat_one_pos : 0 < decPerronStat 1 := by
  have he1 : decPerronE 1 = 1 / 2 := by
    unfold decPerronE; rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
  have ha1 : decPerronA 0 1 = 5 / 2 ∧ decPerronA 1 1 = 1 / 2 ∧
      decPerronA 2 1 = 7 / 2 ∧ decPerronA 3 1 = 3 / 2 ∧ decPerronA 4 1 = 9 / 2 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold decPerronA decDigit <;>
      rw [Real.rpow_one] <;> norm_num
  have hX1_gt2 : 2 < decPerronX 1 := by
    apply (decPerronPoly_sign_iff (t := 1) (x := 2) (by norm_num) le_rfl (by rw [he1]; norm_num)).1.mp
    unfold decPerronPoly; rw [he1, ha1.1, ha1.2.2.1, ha1.2.2.2.1, ha1.2.2.2.2]; norm_num
  have hX1_lt : decPerronX 1 < 5 / 2 := by
    apply (decPerronPoly_sign_iff (t := 1) (x := 5 / 2) (by norm_num) le_rfl (by rw [he1]; norm_num)).2.mp
    unfold decPerronPoly; rw [he1, ha1.1, ha1.2.2.1, ha1.2.2.2.1, ha1.2.2.2.2]; norm_num
  unfold decPerronStat
  generalize decPerronX 1 = x at hX1_gt2 hX1_lt ⊢
  have hx_pos : 0 < x := by linarith
  have hxme_lo : 3 / 2 < x - 1 / 2 := by linarith
  have hxme_hi : x - 1 / 2 < 2 := by linarith
  have hxe1 : decPerronE 1 < x := by rw [he1]; linarith
  have hU_pos : ∀ s : Fin 5, 0 < decPerronU 1 x s := decPerronU_pos hxe1
  have hv0 : decPerronV 1 x 0 = 1 := rfl
  have hv1 : decPerronV 1 x 1 = 1 / 5 := by
    change decPerronE 1 / decPerronA 0 1 = 1 / 5
    rw [he1, ha1.1]; norm_num
  have hv3_lo : 3 / 5 < decPerronV 1 x 3 := by
    change 3 / 5 < (x - decPerronE 1) / decPerronA 0 1
    rw [he1, ha1.1]; linarith
  have hv3_hi : decPerronV 1 x 3 < 4 / 5 := by
    change (x - decPerronE 1) / decPerronA 0 1 < 4 / 5
    rw [he1, ha1.1]; linarith
  have hv2_hi : decPerronV 1 x 2 < 9 / 5 := by
    change (decPerronE 1 * (decPerronE 1 / decPerronA 0 1) + decPerronA 2 1) / x < 9 / 5
    rw [he1, ha1.1, ha1.2.2.1, div_lt_iff₀ hx_pos]; linarith
  have hv4_hi : decPerronV 1 x 4 < 9 / 10 := by
    change (decPerronE 1 * ((decPerronE 1 * (decPerronE 1 / decPerronA 0 1) + decPerronA 2 1) / x) +
      decPerronA 4 1 * (decPerronE 1 / decPerronA 0 1)) / x < 9 / 10
    rw [he1, ha1.1, ha1.2.2.1, ha1.2.2.2.2]
    have hnum : (1 / 2 : ℝ) * (((1 / 2) * (1 / 2 / (5 / 2)) + 7 / 2) / x) + 9 / 2 * (1 / 2 / (5 / 2)) < 9 / 5 := by
      have h1 : ((1 / 2 : ℝ) * (1 / 2 / (5 / 2)) + 7 / 2) / x < 9 / 5 := by
        rw [div_lt_iff₀ hx_pos]; linarith
      linarith
    rw [div_lt_iff₀ hx_pos]; linarith
  have hu0_ge : 3 / 4 < decPerronU 1 x 0 := by
    change 3 / 4 < (decPerronA 3 1 * x ^ 2 + (decPerronE 1) ^ 2 * decPerronA 2 1) /
      (x ^ 2 * (x - decPerronE 1))
    rw [he1, ha1.2.2.1, ha1.2.2.2.1, lt_div_iff₀ (by positivity : 0 < x ^ 2 * (x - 1 / 2))]
    nlinarith
  have hu1_le : decPerronU 1 x 1 < 1 := by
    change ((decPerronE 1) ^ 3 / x ^ 2 + decPerronA 4 1 * decPerronE 1 / x) /
      (x - decPerronE 1) < 1
    rw [he1, ha1.2.2.2.2, div_lt_iff₀ (by linarith : 0 < x - 1 / 2)]
    have h1 : (1 / 2 : ℝ) ^ 3 / x ^ 2 < 1 / 32 := by
      rw [div_lt_iff₀ (sq_pos_of_pos hx_pos)]; nlinarith
    have h2 : 9 / 2 * (1 / 2 : ℝ) / x < 9 / 8 := by
      rw [div_lt_iff₀ hx_pos]; linarith
    linarith
  have hl52 : (1 : ℝ) < Real.logb 2 (5 / 2) := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) (by norm_num : (2 : ℝ) < 5 / 2)
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  have hl72 : (1 : ℝ) < Real.logb 2 (7 / 2) := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) (by norm_num : (2 : ℝ) < 7 / 2)
    rwa [Real.logb_self_eq_one (by norm_num)] at h
  have hl92 : (2 : ℝ) < Real.logb 2 (9 / 2) := by
    have h := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num)
      (by norm_num : (2 : ℝ) ^ (2 : ℝ) < 9 / 2)
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  have hl32 : (1 / 2 : ℝ) < Real.logb 2 (3 / 2) := by
    have hsq : (2 : ℝ) < (3 / 2 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (by norm_num) hsq
    rw [Real.logb_self_eq_one (by norm_num), Real.logb_pow] at hlog
    push_cast at hlog; linarith
  have hl12 : Real.logb 2 (1 / 2) = -1 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div],
      Real.logb_rpow (by norm_num) (by norm_num)]
  rw [Fin.sum_univ_five]
  have hev : decEvenChart 0 = 0 ∧ decEvenChart 1 = 3 ∧ decEvenChart 2 = 1 ∧
      decEvenChart 3 = 4 ∧ decEvenChart 4 = 2 := by decide
  have hodd : decOddChart 0 = 3 ∧ decOddChart 1 = 1 ∧ decOddChart 2 = 0 ∧
      decOddChart 3 = 0 ∧ decOddChart 4 = 1 := by decide
  have hd : (decDigit 0 : ℝ) / 2 = 5 / 2 ∧ (decDigit 1 : ℝ) / 2 = 1 / 2 ∧
      (decDigit 2 : ℝ) / 2 = 7 / 2 ∧ (decDigit 3 : ℝ) / 2 = 3 / 2 ∧
      (decDigit 4 : ℝ) / 2 = 9 / 2 := by unfold decDigit; norm_num
  simp only [hev, hodd, he1, ha1, hd, hl12]
  have ht0 : 3 / 4 < decPerronU 1 x 0 *
      (1 / 2 * -1 * decPerronV 1 x 0 + 5 / 2 * Real.logb 2 (5 / 2) * decPerronV 1 x 3) := by
    have hb : 1 < 1 / 2 * -1 * decPerronV 1 x 0 + 5 / 2 * Real.logb 2 (5 / 2) * decPerronV 1 x 3 := by
      rw [hv0]; nlinarith
    nlinarith [hU_pos 0]
  have ht1 : -(1 / 2 : ℝ) < decPerronU 1 x 1 *
      (1 / 2 * -1 * decPerronV 1 x 3 + 1 / 2 * -1 * decPerronV 1 x 1) := by
    have hb : -(1 / 2 : ℝ) < 1 / 2 * -1 * decPerronV 1 x 3 + 1 / 2 * -1 * decPerronV 1 x 1 := by
      rw [hv1]; linarith
    nlinarith [hU_pos 1]
  have ht2 : 0 < decPerronU 1 x 2 *
      (1 / 2 * -1 * decPerronV 1 x 1 + 7 / 2 * Real.logb 2 (7 / 2) * decPerronV 1 x 0) := by
    have hb : 0 < 1 / 2 * -1 * decPerronV 1 x 1 + 7 / 2 * Real.logb 2 (7 / 2) * decPerronV 1 x 0 := by
      rw [hv0, hv1]; linarith
    exact mul_pos (hU_pos 2) hb
  have ht3 : 0 < decPerronU 1 x 3 *
      (1 / 2 * -1 * decPerronV 1 x 4 + 3 / 2 * Real.logb 2 (3 / 2) * decPerronV 1 x 0) := by
    have hb : 0 < 1 / 2 * -1 * decPerronV 1 x 4 + 3 / 2 * Real.logb 2 (3 / 2) * decPerronV 1 x 0 := by
      rw [hv0]; linarith
    exact mul_pos (hU_pos 3) hb
  have ht4 : 0 < decPerronU 1 x 4 *
      (1 / 2 * -1 * decPerronV 1 x 2 + 9 / 2 * Real.logb 2 (9 / 2) * decPerronV 1 x 1) := by
    have hb : 0 < 1 / 2 * -1 * decPerronV 1 x 2 + 9 / 2 * Real.logb 2 (9 / 2) * decPerronV 1 x 1 := by
      rw [hv1]; linarith
    exact mul_pos (hU_pos 4) hb
  linarith

/-- **Unconditional Decimal Perron–Frobenius Stationary Tilt, Global Spectral Pressure Minimum,
and One-Sided `T_10` Deadline-Wall Obstruction (Paper 4, Theorem 14(a) & Proposition 3 — Discharges the Tilted-Flow Input; Bounded SAT Reports for `AF` Remain Outside Lean in `U5`):**
Without ANY external Perron–Frobenius or spectral-tilting hypothesis, proves directly in Lean 4:
1. Existence of the stationary Perron–Frobenius tilt `t_star ∈ (0, 1)`, eigenvalue `ρ ∈ (0, 1)`,
   and strictly positive biorthogonal eigenvectors `(u, v)` (`∑ u_s v_s = 1`, `M(t_star) v = ρ v`,
   `u^T M(t_star) = ρ u^T`, `u^T M'(t_star) v = 0`).
2. *Global spectral-pressure minimization (Proposition 3):* For EVERY real tilt `t`, EVERY `R > 0`,
   and EVERY strictly positive vector `w : Fin 5 → ℝ` satisfying `(M(t) w)_s ≤ R · w_s` for all
   `s : Fin 5`, we have `ρ ≤ R`. In particular, `ρ ≤ barrierRNum / barrierRDen`, so
   `517263 / 10^8 < -log_2 ρ` and `3 / 580 < -log_2 ρ`.
3. *Unconditional Theorem 14(a) word count, multi-block concatenation, and one-sided `T_10`
   deadline-wall obstruction* at entropy `H = 1 + log_2 ρ = 1 - σ_{10}` for every deadline
   `J(5 · 2^{k+1}) = k + o(k)`, every `h > -log_2 ρ`, and every `K > 0` (a one-sided obstruction
   without asserting optimality across all deadlines). -/
theorem decimal_unconditional_perron_deadline_wall :
    ∃ (t_star ρ : ℝ) (u v : Fin 5 → ℝ),
      0 < t_star ∧ t_star < 1 ∧ 0 < ρ ∧ ρ < 1 ∧
      (∀ s : Fin 5, 0 < u s) ∧ (∀ s : Fin 5, 0 < v s) ∧ (∑ s : Fin 5, u s * v s = 1) ∧
      (∀ s : Fin 5,
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (-t_star) * v (decEvenChart s) +
          ((decDigit s : ℝ) / 2) ^ t_star * v (decOddChart s)) = ρ * v s) ∧
      (∀ s_out : Fin 5,
        ∑ s : Fin 5,
          ((if decEvenChart s = s_out then u s * (2 : ℝ) ^ (-t_star) / 2 else 0) +
           (if decOddChart s = s_out then u s * ((decDigit s : ℝ) / 2) ^ t_star / 2 else 0)) =
          ρ * u s_out) ∧
      (∑ s : Fin 5,
        u s * ((2 : ℝ) ^ (-t_star) * (-1) * v (decEvenChart s) +
          ((decDigit s : ℝ) / 2) ^ t_star * Real.logb 2 ((decDigit s : ℝ) / 2) *
            v (decOddChart s)) = 0) ∧
      (∀ (t R : ℝ) (w : Fin 5 → ℝ), 0 < R → (∀ s : Fin 5, 0 < w s) →
        (∀ s : Fin 5,
          (1 / 2 : ℝ) * ((2 : ℝ) ^ (-t) * w (decEvenChart s) +
            ((decDigit s : ℝ) / 2) ^ t * w (decOddChart s)) ≤ R * w s) →
        ρ ≤ R) ∧
      (ρ ≤ (barrierRNum : ℝ) / (barrierRDen : ℝ) ∧
        (517263 : ℝ) / 10 ^ 8 < -Real.logb 2 ρ ∧
        (3 : ℝ) / 580 < -Real.logb 2 ρ) ∧
      (let f0 : Fin 5 → ℝ := fun s => u s * (2 : ℝ) ^ (-t_star) * v (decEvenChart s) / (2 * ρ)
       let f1 : Fin 5 → ℝ := fun s =>
         u s * ((decDigit s : ℝ) / 2) ^ t_star * v (decOddChart s) / (2 * ρ)
       ∑ s : Fin 5, (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s)) = 1 + Real.logb 2 ρ) ∧
      (let H : ℝ := 1 + Real.logb 2 ρ
       ∃ (B c : ℝ) (N0 : ℕ), 0 < c ∧
        (∀ n : ℕ, N0 ≤ n → ∃ D_n : ℕ,
          c * ((n + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H * (n : ℝ)) ≤
            ({w : List Bool | w.length = n ∧ decWalkEnd 0 w = 0 ∧ decWordProd 0 w = D_n ∧
              (∀ j ≤ n, 0 ≤ decWordSurplus 0 (w.take j)) ∧ decWordSurplus 0 w ≤ B}.ncard : ℝ)) ∧
        (∀ (M : ℕ) (ns : Fin M → ℕ), (∀ t : Fin M, N0 ≤ ns t) →
          ∏ t : Fin M, (c * ((ns t + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H * (ns t : ℝ))) ≤
            ({w : List Bool | w.length = ∑ t : Fin M, ns t ∧ decWalkEnd 0 w = 0 ∧
              ∃ blocks : Fin M → List Bool,
                w = (List.ofFn blocks).flatten ∧
                ∀ t : Fin M, (blocks t).length = ns t ∧ decWalkEnd 0 (blocks t) = 0 ∧
                  (∀ j ≤ ns t, 0 ≤ decWordSurplus 0 ((blocks t).take j)) ∧
                  decWordSurplus 0 (blocks t) ≤ B}.ncard : ℝ)) ∧
        (∀ (J : ℕ → ℕ),
          (∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k ≥ k0, (J (5 * 2 ^ (k + 1)) : ℝ) ≤ (k : ℝ) + ε * (k : ℝ)) →
          ∀ {h K : ℝ}, -Real.logb 2 ρ < h → 0 < K →
            ∃ X Y : ℕ, 1 ≤ Y ∧
              K * (X : ℝ) * (Y : ℝ) ^ (-h) <
                ({n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ j ≤ J X, Y < T10^[j] n}.ncard : ℝ))) := by
  have h0_mem : (0 : ℝ) ∈ Set.Icc (decPerronStat 0) (decPerronStat 1) :=
    ⟨decPerronStat_zero_neg.le, decPerronStat_one_pos.le⟩
  obtain ⟨t_star, ⟨ht0, ht1⟩, hstat_raw⟩ :=
    intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) continuousOn_decPerronStat h0_mem
  have ht_pos : 0 < t_star := by
    rcases eq_or_lt_of_le ht0 with rfl | hlt
    · linarith [decPerronStat_zero_neg]
    · exact hlt
  have ht_lt1 : t_star < 1 := by
    rcases eq_or_lt_of_le ht1 with rfl | hlt
    · linarith [decPerronStat_one_pos]
    · exact hlt
  obtain ⟨hxe, _, hpoly⟩ := decPerronX_spec ht0 ht1
  let x : ℝ := decPerronX t_star
  let ρ : ℝ := x / 2
  have hρ_pos : 0 < ρ := by dsimp only [ρ, x]; linarith [decPerronE_pos t_star]
  let u0 : Fin 5 → ℝ := decPerronU t_star x
  let v : Fin 5 → ℝ := decPerronV t_star x
  have hu0_pos : ∀ s : Fin 5, 0 < u0 s := decPerronU_pos hxe
  have hv_pos : ∀ s : Fin 5, 0 < v s := decPerronV_pos hxe
  let Z : ℝ := ∑ s : Fin 5, u0 s * v s
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun s _ => mul_pos (hu0_pos s) (hv_pos s)) Finset.univ_nonempty
  let u : Fin 5 → ℝ := fun s => u0 s / Z
  have hu_pos : ∀ s : Fin 5, 0 < u s := fun s => div_pos (hu0_pos s) hZ_pos
  have hsum_div : ∀ (g : Fin 5 → ℝ) (c : ℝ), (∑ s : Fin 5, g s) / c = ∑ s : Fin 5, g s / c :=
    fun g c => by simp only [div_eq_mul_inv, Finset.sum_mul]
  have huv_norm : ∑ s : Fin 5, u s * v s = 1 := by
    have h1 : ∑ s : Fin 5, u s * v s = (∑ s : Fin 5, u0 s * v s) / Z := by
      dsimp only [u]; rw [hsum_div]
      refine Finset.sum_congr rfl fun s _ => by ring
    rw [h1]; exact div_self hZ_pos.ne'
  have hRight : ∀ s : Fin 5,
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (-t_star) * v (decEvenChart s) +
        ((decDigit s : ℝ) / 2) ^ t_star * v (decOddChart s)) = ρ * v s :=
    decPerron_right_eig hxe hpoly
  have hLeft : ∀ s_out : Fin 5,
      ∑ s : Fin 5,
        ((if decEvenChart s = s_out then u s * (2 : ℝ) ^ (-t_star) / 2 else 0) +
         (if decOddChart s = s_out then u s * ((decDigit s : ℝ) / 2) ^ t_star / 2 else 0)) =
      ρ * u s_out := by
    intro s_out
    have hraw := decPerron_left_eig hxe hpoly s_out
    have h1 : ∑ s : Fin 5,
          ((if decEvenChart s = s_out then u s * (2 : ℝ) ^ (-t_star) / 2 else 0) +
           (if decOddChart s = s_out then u s * ((decDigit s : ℝ) / 2) ^ t_star / 2 else 0)) =
        (∑ s : Fin 5,
          ((if decEvenChart s = s_out then u0 s * (2 : ℝ) ^ (-t_star) / 2 else 0) +
           (if decOddChart s = s_out then u0 s * ((decDigit s : ℝ) / 2) ^ t_star / 2 else 0))) / Z := by
      rw [hsum_div]
      refine Finset.sum_congr rfl fun s _ => by
        dsimp only [u]; split_ifs <;> ring
    rw [h1, hraw]; dsimp only [u, ρ, u0]; ring
  have hStat : ∑ s : Fin 5,
      u s * ((2 : ℝ) ^ (-t_star) * (-1) * v (decEvenChart s) +
        ((decDigit s : ℝ) / 2) ^ t_star * Real.logb 2 ((decDigit s : ℝ) / 2) *
          v (decOddChart s)) = 0 := by
    have h1 : ∑ s : Fin 5,
          u s * ((2 : ℝ) ^ (-t_star) * (-1) * v (decEvenChart s) +
            ((decDigit s : ℝ) / 2) ^ t_star * Real.logb 2 ((decDigit s : ℝ) / 2) *
              v (decOddChart s)) =
        decPerronStat t_star / Z := by
      unfold decPerronStat; rw [hsum_div]
      refine Finset.sum_congr rfl fun s _ => by
        dsimp only [u, u0, v, x, decPerronE, decPerronA]; ring
    rw [h1, hstat_raw, zero_div]
  have hTilt := decimal_perron_tilt_to_words_and_deadline_wall t_star ρ hρ_pos u v
    hu_pos hv_pos huv_norm hRight hLeft hStat
  let f0 : Fin 5 → ℝ := fun s => u s * (2 : ℝ) ^ (-t_star) * v (decEvenChart s) / (2 * ρ)
  let f1 : Fin 5 → ℝ := fun s =>
    u s * ((decDigit s : ℝ) / 2) ^ t_star * v (decOddChart s) / (2 * ρ)
  have hf_row : ∀ s : Fin 5, 0 < f0 s ∧ 0 < f1 s ∧ f0 s + f1 s = u s * v s := hTilt.1
  have hf_sum : ∑ s : Fin 5, (f0 s + f1 s) = 1 := hTilt.2.1
  have hf_ent : ∑ s : Fin 5, (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s)) =
      1 + Real.logb 2 ρ := hTilt.2.2.1
  have hf_bal : ∀ s_out : Fin 5,
      f0 s_out + f1 s_out =
        ∑ s : Fin 5, ((if decEvenChart s = s_out then f0 s else 0) +
          (if decOddChart s = s_out then f1 s else 0)) := by
    intro s_out
    have h1 := hLeft s_out
    have h2 : ∑ s : Fin 5, ((if decEvenChart s = s_out then f0 s else 0) +
          (if decOddChart s = s_out then f1 s else 0)) =
        (∑ s : Fin 5,
          ((if decEvenChart s = s_out then u s * (2 : ℝ) ^ (-t_star) / 2 else 0) +
           (if decOddChart s = s_out then u s * ((decDigit s : ℝ) / 2) ^ t_star / 2 else 0))) *
          v s_out / ρ := by
      rw [Finset.sum_mul, hsum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      dsimp only [f0, f1]
      by_cases he : decEvenChart s = s_out <;> by_cases ho : decOddChart s = s_out <;>
        simp only [he, ho, ↓reduceIte] <;> ring
    rw [h2, h1, (hf_row s_out).2.2]; field_simp [hρ_pos.ne']
  have hf_mean : ∑ s : Fin 5,
      (f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2)) = 0 := by
    have h1 : ∑ s : Fin 5, (f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2)) =
        (∑ s : Fin 5,
          u s * ((2 : ℝ) ^ (-t_star) * (-1) * v (decEvenChart s) +
            ((decDigit s : ℝ) / 2) ^ t_star * Real.logb 2 ((decDigit s : ℝ) / 2) *
              v (decOddChart s))) / (2 * ρ) := by
      rw [hsum_div]
      refine Finset.sum_congr rfl fun s _ => by dsimp only [f0, f1]; ring
    rw [h1, hStat, zero_div]
  have hmin_global : ∀ (t R : ℝ) (w : Fin 5 → ℝ), 0 < R → (∀ s : Fin 5, 0 < w s) →
      (∀ s : Fin 5,
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (-t) * w (decEvenChart s) +
          ((decDigit s : ℝ) / 2) ^ t * w (decOddChart s)) ≤ R * w s) →
      ρ ≤ R := by
    intro t R w hR hw_pos hMw
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hterm_le : ∀ s : Fin 5,
        f0 s * Real.logb 2 ((1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * w (decEvenChart s) /
          (w s * (f0 s / (f0 s + f1 s)) * R)) +
        f1 s * Real.logb 2 ((1 / 2 : ℝ) * ((decDigit s : ℝ) / 2) ^ t * w (decOddChart s) /
          (w s * (f1 s / (f0 s + f1 s)) * R)) ≤ 0 := by
      intro s
      have hf0s := (hf_row s).1
      have hf1s := (hf_row s).2.1
      have htot : 0 < f0 s + f1 s := add_pos hf0s hf1s
      let p : ℝ := f0 s / (f0 s + f1 s)
      let q : ℝ := f1 s / (f0 s + f1 s)
      have hp : 0 < p := div_pos hf0s htot
      have hq : 0 < q := div_pos hf1s htot
      have hpq : p + q = 1 := by dsimp only [p, q]; rw [← add_div, div_self htot.ne']
      let A : ℝ := (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * w (decEvenChart s) / w s
      let B : ℝ := (1 / 2 : ℝ) * ((decDigit s : ℝ) / 2) ^ t * w (decOddChart s) / w s
      have hd_pos : 0 < (decDigit s : ℝ) / 2 := by fin_cases s <;> unfold decDigit <;> norm_num
      have hA : 0 < A := by dsimp only [A]; exact div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos (by norm_num) _)) (hw_pos _)) (hw_pos s)
      have hB : 0 < B := by dsimp only [B]; exact div_pos (mul_pos (mul_pos (by norm_num) (Real.rpow_pos_of_pos hd_pos _)) (hw_pos _)) (hw_pos s)
      have hAB_le : A + B ≤ R := by
        dsimp only [A, B]
        rw [← add_div, div_le_iff₀ (hw_pos s)]
        have := hMw s
        linarith
      have h1 := Real.log_le_sub_one_of_pos (div_pos hA (mul_pos hp hR))
      have h2 := Real.log_le_sub_one_of_pos (div_pos hB (mul_pos hq hR))
      have hcomb : p * Real.log (A / (p * R)) + q * Real.log (B / (q * R)) ≤ 0 := by
        have hm1 := mul_le_mul_of_nonneg_left h1 hp.le
        have hm2 := mul_le_mul_of_nonneg_left h2 hq.le
        have hcancel1 : p * (A / (p * R) - 1) = A / R - p := by field_simp [hp.ne', hR.ne']
        have hcancel2 : q * (B / (q * R) - 1) = B / R - q := by field_simp [hq.ne', hR.ne']
        have hAB_R : A / R + B / R ≤ 1 := by rw [← add_div, div_le_one hR]; exact hAB_le
        linarith
      have hdiv_ln2 : p * Real.logb 2 (A / (p * R)) + q * Real.logb 2 (B / (q * R)) ≤ 0 := by
        unfold Real.logb
        have : p * (Real.log (A / (p * R)) / Real.log 2) +
            q * (Real.log (B / (q * R)) / Real.log 2) =
            (p * Real.log (A / (p * R)) + q * Real.log (B / (q * R))) / Real.log 2 := by ring
        rw [this]
        exact div_nonpos_of_nonpos_of_nonneg hcomb hln2_pos.le
      have hmul := mul_nonpos_of_nonneg_of_nonpos htot.le hdiv_ln2
      have heq1 : (f0 s + f1 s) * p = f0 s := mul_div_cancel₀ _ htot.ne'
      have heq2 : (f0 s + f1 s) * q = f1 s := mul_div_cancel₀ _ htot.ne'
      have hA_eq : A / (p * R) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * w (decEvenChart s) /
          (w s * (f0 s / (f0 s + f1 s)) * R) := by
        dsimp only [A, p]; field_simp [(hw_pos s).ne', htot.ne', hR.ne']
      have hB_eq : B / (q * R) = (1 / 2 : ℝ) * ((decDigit s : ℝ) / 2) ^ t * w (decOddChart s) /
          (w s * (f1 s / (f0 s + f1 s)) * R) := by
        dsimp only [B, q]; field_simp [(hw_pos s).ne', htot.ne', hR.ne']
      rw [mul_add, ← mul_assoc, ← mul_assoc, heq1, heq2, hA_eq, hB_eq] at hmul
      exact hmul
    have hsum_le : ∑ s : Fin 5,
        (f0 s * Real.logb 2 ((1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * w (decEvenChart s) /
          (w s * (f0 s / (f0 s + f1 s)) * R)) +
         f1 s * Real.logb 2 ((1 / 2 : ℝ) * ((decDigit s : ℝ) / 2) ^ t * w (decOddChart s) /
          (w s * (f1 s / (f0 s + f1 s)) * R))) ≤ 0 :=
      Finset.sum_nonpos fun s _ => hterm_le s
    have hterm_expand : ∀ s : Fin 5,
        f0 s * Real.logb 2 ((1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * w (decEvenChart s) /
          (w s * (f0 s / (f0 s + f1 s)) * R)) +
        f1 s * Real.logb 2 ((1 / 2 : ℝ) * ((decDigit s : ℝ) / 2) ^ t * w (decOddChart s) /
          (w s * (f1 s / (f0 s + f1 s)) * R)) =
        -(1 + Real.logb 2 R) * (f0 s + f1 s) +
        t * (f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2)) +
        (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s)) +
        (f0 s * Real.logb 2 (w (decEvenChart s)) + f1 s * Real.logb 2 (w (decOddChart s)) -
          (f0 s + f1 s) * Real.logb 2 (w s)) := by
      intro s
      have hf0s := (hf_row s).1
      have hf1s := (hf_row s).2.1
      have htot : 0 < f0 s + f1 s := add_pos hf0s hf1s
      have hd_pos : 0 < (decDigit s : ℝ) / 2 := by fin_cases s <;> unfold decDigit <;> norm_num
      have hp : 0 < f0 s / (f0 s + f1 s) := div_pos hf0s htot
      have hq : 0 < f1 s / (f0 s + f1 s) := div_pos hf1s htot
      have h1mp : 1 - f0 s / (f0 s + f1 s) = f1 s / (f0 s + f1 s) := by
        field_simp [htot.ne']; ring
      have hlog_half : Real.logb 2 (1 / 2) = -1 := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by
          rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div],
          Real.logb_rpow (by norm_num) (by norm_num)]
      have h2t_pos : (0 : ℝ) < (2 : ℝ) ^ (-t) := Real.rpow_pos_of_pos (by norm_num) _
      have hdt_pos : (0 : ℝ) < ((decDigit s : ℝ) / 2) ^ t := Real.rpow_pos_of_pos hd_pos _
      have hlogA : Real.logb 2 ((1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * w (decEvenChart s) /
          (w s * (f0 s / (f0 s + f1 s)) * R)) =
          -1 - t + Real.logb 2 (w (decEvenChart s)) - Real.logb 2 (w s) -
            Real.logb 2 (f0 s / (f0 s + f1 s)) - Real.logb 2 R := by
        rw [Real.logb_div (mul_pos (mul_pos (by norm_num) h2t_pos) (hw_pos _)).ne'
            (mul_pos (mul_pos (hw_pos s) hp) hR).ne',
          Real.logb_mul (mul_pos (by norm_num) h2t_pos).ne' (hw_pos _).ne',
          Real.logb_mul (by norm_num) h2t_pos.ne',
          Real.logb_mul (mul_pos (hw_pos s) hp).ne' hR.ne',
          Real.logb_mul (hw_pos s).ne' hp.ne',
          hlog_half, Real.logb_rpow (by norm_num) (by norm_num)]
        ring
      have hlogB : Real.logb 2 ((1 / 2 : ℝ) * ((decDigit s : ℝ) / 2) ^ t * w (decOddChart s) /
          (w s * (f1 s / (f0 s + f1 s)) * R)) =
          -1 + t * Real.logb 2 ((decDigit s : ℝ) / 2) + Real.logb 2 (w (decOddChart s)) -
            Real.logb 2 (w s) - Real.logb 2 (f1 s / (f0 s + f1 s)) - Real.logb 2 R := by
        rw [Real.logb_div (mul_pos (mul_pos (by norm_num) hdt_pos) (hw_pos _)).ne'
            (mul_pos (mul_pos (hw_pos s) hq) hR).ne',
          Real.logb_mul (mul_pos (by norm_num) hdt_pos).ne' (hw_pos _).ne',
          Real.logb_mul (by norm_num) hdt_pos.ne',
          Real.logb_mul (mul_pos (hw_pos s) hq).ne' hR.ne',
          Real.logb_mul (hw_pos s).ne' hq.ne',
          hlog_half, Real.logb_rpow_eq_mul_logb_of_pos hd_pos]
        ring
      rw [hlogA, hlogB]
      unfold binaryEntropy
      rw [h1mp]
      have hmul1 : (f0 s + f1 s) * (f0 s / (f0 s + f1 s)) = f0 s := mul_div_cancel₀ _ htot.ne'
      have hmul2 : (f0 s + f1 s) * (f1 s / (f0 s + f1 s)) = f1 s := mul_div_cancel₀ _ htot.ne'
      calc f0 s * (-1 - t + Real.logb 2 (w (decEvenChart s)) - Real.logb 2 (w s) -
              Real.logb 2 (f0 s / (f0 s + f1 s)) - Real.logb 2 R) +
            f1 s * (-1 + t * Real.logb 2 ((decDigit s : ℝ) / 2) + Real.logb 2 (w (decOddChart s)) -
              Real.logb 2 (w s) - Real.logb 2 (f1 s / (f0 s + f1 s)) - Real.logb 2 R)
          = -(1 + Real.logb 2 R) * (f0 s + f1 s) +
              t * (f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2)) +
              (-((f0 s + f1 s) * (f0 s / (f0 s + f1 s))) * Real.logb 2 (f0 s / (f0 s + f1 s)) -
                ((f0 s + f1 s) * (f1 s / (f0 s + f1 s))) * Real.logb 2 (f1 s / (f0 s + f1 s))) +
              (f0 s * Real.logb 2 (w (decEvenChart s)) + f1 s * Real.logb 2 (w (decOddChart s)) -
                (f0 s + f1 s) * Real.logb 2 (w s)) := by rw [hmul1, hmul2]; ring
        _ = _ := by ring
    have htele_w : ∑ s : Fin 5,
        (f0 s * Real.logb 2 (w (decEvenChart s)) + f1 s * Real.logb 2 (w (decOddChart s)) -
          (f0 s + f1 s) * Real.logb 2 (w s)) = 0 := by
      have hswap : ∑ s : Fin 5,
          (f0 s * Real.logb 2 (w (decEvenChart s)) + f1 s * Real.logb 2 (w (decOddChart s))) =
          ∑ s_out : Fin 5, (f0 s_out + f1 s_out) * Real.logb 2 (w s_out) := by
        have h1 : ∑ s : Fin 5, f0 s * Real.logb 2 (w (decEvenChart s)) =
            ∑ s_out : Fin 5, (∑ s : Fin 5, if decEvenChart s = s_out then f0 s else 0) *
              Real.logb 2 (w s_out) := by
          calc ∑ s : Fin 5, f0 s * Real.logb 2 (w (decEvenChart s))
              = ∑ s : Fin 5, ∑ s_out : Fin 5,
                  if decEvenChart s = s_out then f0 s * Real.logb 2 (w s_out) else 0 :=
                Finset.sum_congr rfl fun s _ => by simp
            _ = ∑ s_out : Fin 5, ∑ s : Fin 5,
                  if decEvenChart s = s_out then f0 s * Real.logb 2 (w s_out) else 0 := Finset.sum_comm
            _ = ∑ s_out : Fin 5, (∑ s : Fin 5, if decEvenChart s = s_out then f0 s else 0) *
                  Real.logb 2 (w s_out) := by
                refine Finset.sum_congr rfl fun s_out _ => ?_
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
        have h2 : ∑ s : Fin 5, f1 s * Real.logb 2 (w (decOddChart s)) =
            ∑ s_out : Fin 5, (∑ s : Fin 5, if decOddChart s = s_out then f1 s else 0) *
              Real.logb 2 (w s_out) := by
          calc ∑ s : Fin 5, f1 s * Real.logb 2 (w (decOddChart s))
              = ∑ s : Fin 5, ∑ s_out : Fin 5,
                  if decOddChart s = s_out then f1 s * Real.logb 2 (w s_out) else 0 :=
                Finset.sum_congr rfl fun s _ => by simp
            _ = ∑ s_out : Fin 5, ∑ s : Fin 5,
                  if decOddChart s = s_out then f1 s * Real.logb 2 (w s_out) else 0 := Finset.sum_comm
            _ = ∑ s_out : Fin 5, (∑ s : Fin 5, if decOddChart s = s_out then f1 s else 0) *
                  Real.logb 2 (w s_out) := by
                refine Finset.sum_congr rfl fun s_out _ => ?_
                rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by split_ifs <;> ring
        rw [Finset.sum_add_distrib, h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s_out _ => ?_
        rw [← add_mul, ← Finset.sum_add_distrib, ← hf_bal s_out]
      rw [Finset.sum_sub_distrib, hswap, sub_self]
    have hlog_le : Real.logb 2 ρ - Real.logb 2 R ≤ 0 := by
      have hsum_eq : ∑ s : Fin 5,
          (f0 s * Real.logb 2 ((1 / 2 : ℝ) * (2 : ℝ) ^ (-t) * w (decEvenChart s) /
            (w s * (f0 s / (f0 s + f1 s)) * R)) +
           f1 s * Real.logb 2 ((1 / 2 : ℝ) * ((decDigit s : ℝ) / 2) ^ t * w (decOddChart s) /
            (w s * (f1 s / (f0 s + f1 s)) * R))) = Real.logb 2 ρ - Real.logb 2 R := by
        calc _ = ∑ s : Fin 5, (-(1 + Real.logb 2 R) * (f0 s + f1 s) +
              t * (f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2)) +
              (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s)) +
              (f0 s * Real.logb 2 (w (decEvenChart s)) + f1 s * Real.logb 2 (w (decOddChart s)) -
                (f0 s + f1 s) * Real.logb 2 (w s))) := Finset.sum_congr rfl fun s _ => hterm_expand s
          _ = -(1 + Real.logb 2 R) * ∑ s : Fin 5, (f0 s + f1 s) +
              t * ∑ s : Fin 5, (f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2)) +
              ∑ s : Fin 5, (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s)) +
              ∑ s : Fin 5, (f0 s * Real.logb 2 (w (decEvenChart s)) +
                f1 s * Real.logb 2 (w (decOddChart s)) - (f0 s + f1 s) * Real.logb 2 (w s)) := by
              rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
                ← Finset.mul_sum, ← Finset.mul_sum]
          _ = Real.logb 2 ρ - Real.logb 2 R := by rw [hf_sum, hf_mean, hf_ent, htele_w]; ring
      linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show Real.logb 2 ρ ≤ Real.logb 2 R by linarith)
    rwa [Real.rpow_logb (by norm_num) (by norm_num) hρ_pos,
      Real.rpow_logb (by norm_num) (by norm_num) hR] at hpow
  have hR_pos : (0 : ℝ) < (barrierRNum : ℝ) / (barrierRDen : ℝ) := by
    unfold barrierRNum barrierRDen; norm_num
  have hR_lt1 : (barrierRNum : ℝ) / (barrierRDen : ℝ) < 1 := by
    unfold barrierRNum barrierRDen; norm_num
  have hρ_le_R : ρ ≤ (barrierRNum : ℝ) / (barrierRDen : ℝ) := by
    refine hmin_global (27 / 250 : ℝ) ((barrierRNum : ℝ) / (barrierRDen : ℝ))
      (fun s => (barrierVec s : ℝ)) hR_pos
      (fun s => by fin_cases s <;> unfold barrierVec <;> norm_num) ?_
    intro s
    have hw_pos : (0 : ℝ) < (barrierVec s : ℝ) := by fin_cases s <;> unfold barrierVec <;> norm_num
    have hrow := decimal_perron_rows_and_scaled_log_R_bounds.1 s
    exact (div_le_iff₀ hw_pos).mp hrow
  have hρ_lt1 : ρ < 1 := lt_of_le_of_lt hρ_le_R hR_lt1
  have hlog_ge_R : -Real.logb 2 ((barrierRNum : ℝ) / (barrierRDen : ℝ)) ≤ -Real.logb 2 ρ := by
    have := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hρ_pos hρ_le_R
    linarith
  have h3_580 : (3 : ℝ) / 580 < -Real.logb 2 ρ :=
    lt_of_lt_of_le decimal_perron_rows_and_scaled_log_R_bounds.2.1 hlog_ge_R
  have h517 : (517263 : ℝ) / 10 ^ 8 < -Real.logb 2 ρ :=
    lt_of_lt_of_le decimal_stationary_rates_and_log_R_bounds.2.2.2.2.2 hlog_ge_R
  exact ⟨t_star, ρ, u, v, ht_pos, ht_lt1, hρ_pos, hρ_lt1, hu_pos, hv_pos, huv_norm,
    hRight, hLeft, hStat, hmin_global, ⟨hρ_le_R, h517, h3_580⟩, hf_ent, hTilt.2.2.2⟩

end CollatzBarriers

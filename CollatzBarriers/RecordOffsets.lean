/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Record-Time Geometric Offset Bound and Fiber Interval Estimates

This module formalizes the exact record-time offset and fiber-counting inequalities for
generalized Collatz maps (Paper 4: *Uniform First-Landing Transport, Quantitative Band Transfer,
and Structural Obstructions Beyond Two Windows*, Theorem 1(a), Proposition 2, and Theorem 7):

1. **Exact `j`-step affine trajectory expansion (`affine_orbit_expansion`):**
   For any real sequence obeying `x_{i+1} = (a_i / b) * x_i + c_i / b`,
   `x_j = x_0 * ∏_{i < j} (a_i / b) + ∑_{i < j} (c_i / b) * ∏_{k ∈ Ico (i+1) j} (a_k / b)`
   (ordinary real division for `b ≠ 0`; at `b = 0`, Lean's totalized real division `r / 0 = 0`
   gives `x_j = 0` for every `j ≥ 1` without reciprocal cancellation).
2. **Record-time geometric offset bound (`record_time_geometric_offset_bound`):**
   For the recurrence of item 1 with `b > 0`, `λ > 0`, `C ≥ 0` and `|c_i| ≤ C`: if
   `∏_{k ∈ Ico (i+1) j} (|a_k| / b) ≤ exp(-λ · (j - i - 1))` for all `i < j` (true when `j` is a record
   time of `U_k = S_k + λ k`, a stronger condition), then, uniformly in `j`:
   `|x_j - x_0 * ∏_{i < j} (a_i / b)| ≤ (C / b) / (1 - exp(-λ))`.
3. **Record-time fiber bounds (`record_fiber_power_bracket`, `record_fiber_exponent_gap_le_two`,
   `record_fiber_start_interval_width`):**
   If `b, X > 0`, `H ≥ 0`, `x_0 ∈ [X, 2X)`, `A = |∏_{i < j} a_i| > 0`, `|m - x_0 (∏ a_i) / b^j| ≤ H`, `|m| ≥ 2H + 2`:
   - `X · A / (|m| + H) ≤ b^j ≤ 2 · X · A / (|m| - H)`;
   - The upper/lower bracket ratio is `< 6`, forcing `b^{j_2 - j_1} < 6` (hence `j_2 - j_1 ≤ 2`
     whenever `b ≥ 2`, allowing at most 3 record times `j` for each fixed `(m, A)`!);
   - For fixed `(m, A, j)`, any two starting values `x_0, x_0'` lie within `2 H b^j / A ≤ 8 H X / |m|`.
4. **Exponent-1 passage threshold (`passage_exponent_gt_one_bounds_minima`):**
   If an upper tail estimate `E(X, Y) ≤ K · X · Y^{-θ}` holds with `θ > 1`, then every attained
   orbit minimum `a ≥ 2` satisfies `(a - 1)^{θ - 1} ≤ 2 K` and `a ≤ 1 + (2 K)^{1 / (θ - 1)}`,
   forcing a finite global attractor.

Generated and checked by AI systems.
-/

@[expose] public section

namespace CollatzBarriers

/-! ## 1. Exact Affine Orbit Expansion and Record-Time Geometric Offset Bound -/

/-- Exact `j`-step affine expansion of an orbit `x_{i+1} = (a_i / b) * x_i + c_i / b`
(ordinary real division for `b ≠ 0`; for `b = 0`, Lean's totalized real division `r / 0 = 0`
gives `x_j = 0` for all `j ≥ 1` without reciprocal cancellation). -/
theorem affine_orbit_expansion (b : ℝ) (a c x : ℕ → ℝ)
    (hstep : ∀ i : ℕ, x (i + 1) = (a i / b) * x i + c i / b) (j : ℕ) :
    x j = x 0 * (∏ i ∈ Finset.range j, (a i / b)) +
      ∑ i ∈ Finset.range j, (c i / b) * (∏ k ∈ Finset.Ico (i + 1) j, (a k / b)) := by
  induction j with
  | zero => simp
  | succ j ih =>
      rw [hstep j, ih]
      rw [Finset.prod_range_succ, Finset.sum_range_succ]
      have hIco_self : ∏ k ∈ Finset.Ico (j + 1) (j + 1), (a k / b) = 1 := by simp
      rw [hIco_self, mul_one]
      have hsum_mul : (a j / b) *
          (∑ i ∈ Finset.range j, (c i / b) * ∏ k ∈ Finset.Ico (i + 1) j, (a k / b)) =
          ∑ i ∈ Finset.range j, (c i / b) * ∏ k ∈ Finset.Ico (i + 1) (j + 1), (a k / b) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i hi
        have hij : i + 1 ≤ j := Finset.mem_range.mp hi
        have hprod : ∏ k ∈ Finset.Ico (i + 1) (j + 1), (a k / b) =
            (∏ k ∈ Finset.Ico (i + 1) j, (a k / b)) * (a j / b) :=
          Finset.prod_Ico_succ_top hij _
        rw [hprod]; ring
      calc (a j / b) * (x 0 * (∏ i ∈ Finset.range j, (a i / b)) +
              ∑ i ∈ Finset.range j, (c i / b) * ∏ k ∈ Finset.Ico (i + 1) j, (a k / b)) + c j / b
          = x 0 * ((∏ i ∈ Finset.range j, (a i / b)) * (a j / b)) +
            (a j / b) * (∑ i ∈ Finset.range j, (c i / b) * ∏ k ∈ Finset.Ico (i + 1) j, (a k / b)) +
            c j / b := by ring
        _ = x 0 * ((∏ i ∈ Finset.range j, (a i / b)) * (a j / b)) +
            (∑ i ∈ Finset.range j, (c i / b) * ∏ k ∈ Finset.Ico (i + 1) (j + 1), (a k / b) +
              c j / b) := by rw [hsum_mul]; ring

/-- Finite geometric series upper bound: for `0 ≤ r < 1`, `∑_{i < j} r^{j - 1 - i} ≤ 1 / (1 - r)`. -/
theorem geom_reverse_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (j : ℕ) :
    ∑ i ∈ Finset.range j, r ^ (j - 1 - i) ≤ 1 / (1 - r) := by
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have hind : ∀ n : ℕ, (1 - r) * (∑ i ∈ Finset.range n, r ^ (n - 1 - i)) = 1 - r ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ]
        have hshift : ∑ i ∈ Finset.range n, r ^ (n + 1 - 1 - i) =
            r * ∑ i ∈ Finset.range n, r ^ (n - 1 - i) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro i hi
          have hlt : i < n := Finset.mem_range.mp hi
          have hexp : n + 1 - 1 - i = (n - 1 - i) + 1 := by omega
          rw [hexp, pow_succ']
        rw [hshift, show n + 1 - 1 - n = 0 by omega, pow_zero]
        calc (1 - r) * (r * ∑ i ∈ Finset.range n, r ^ (n - 1 - i) + 1)
            = r * ((1 - r) * ∑ i ∈ Finset.range n, r ^ (n - 1 - i)) + (1 - r) := by ring
          _ = r * (1 - r ^ n) + (1 - r) := by rw [ih]
          _ = 1 - r ^ (n + 1) := by rw [pow_succ']; ring
  rw [le_div_iff₀ h1mr, mul_comm, hind j]
  have hrn : 0 ≤ r ^ j := pow_nonneg hr0 j
  linarith only [hrn]

/-- **Record-Time Geometric Offset Bound (`beyond-parity/records.tex`, Lemma 2):**
At any record time `j` where every suffix slope product satisfies
`|∏_{k ∈ Ico (i+1) j} (a_k / b)| ≤ exp(-λ · (j - 1 - i))` (`λ > 0`), and `|c_i| ≤ C`, `b > 0`,
the affine translation error is uniformly bounded independently of `j`:
`|x_j - x_0 · ∏_{i < j} (a_i / b)| ≤ (C / b) / (1 - exp(-λ))`. -/
theorem record_time_geometric_offset_bound {b C lam : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hlam : 0 < lam)
    (a c x : ℕ → ℝ)
    (hstep : ∀ i : ℕ, x (i + 1) = (a i / b) * x i + c i / b)
    (hc : ∀ i : ℕ, |c i| ≤ C)
    (j : ℕ)
    (hrec : ∀ i < j, |∏ k ∈ Finset.Ico (i + 1) j, (a k / b)| ≤ Real.exp (-lam * (j - 1 - i : ℕ))) :
    |x j - x 0 * (∏ i ∈ Finset.range j, (a i / b))| ≤ (C / b) / (1 - Real.exp (-lam)) := by
  have hexp := affine_orbit_expansion b a c x hstep j
  have hsub : x j - x 0 * (∏ i ∈ Finset.range j, (a i / b)) =
      ∑ i ∈ Finset.range j, (c i / b) * (∏ k ∈ Finset.Ico (i + 1) j, (a k / b)) := by
    linarith only [hexp]
  rw [hsub]
  have htri : |∑ i ∈ Finset.range j, (c i / b) * (∏ k ∈ Finset.Ico (i + 1) j, (a k / b))| ≤
      ∑ i ∈ Finset.range j, |(c i / b) * (∏ k ∈ Finset.Ico (i + 1) j, (a k / b))| :=
    Finset.abs_sum_le_sum_abs _ _
  have hterm : ∑ i ∈ Finset.range j, |(c i / b) * (∏ k ∈ Finset.Ico (i + 1) j, (a k / b))| ≤
      ∑ i ∈ Finset.range j, (C / b) * (Real.exp (-lam)) ^ (j - 1 - i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hij : i < j := Finset.mem_range.mp hi
    rw [abs_mul, abs_div, abs_of_pos hb]
    have hci : |c i| / b ≤ C / b := div_le_div_of_nonneg_right (hc i) hb.le
    have hri := hrec i hij
    have hpow : Real.exp (-lam * ((j - 1 - i : ℕ) : ℝ)) = (Real.exp (-lam)) ^ (j - 1 - i) := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [hpow] at hri
    exact mul_le_mul hci hri (abs_nonneg _) (div_nonneg hC hb.le)
  have hpull : ∑ i ∈ Finset.range j, (C / b) * (Real.exp (-lam)) ^ (j - 1 - i) =
      (C / b) * ∑ i ∈ Finset.range j, (Real.exp (-lam)) ^ (j - 1 - i) :=
    (Finset.mul_sum _ _ _).symm
  have hr0 : 0 ≤ Real.exp (-lam) := (Real.exp_pos _).le
  have hr1 : Real.exp (-lam) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom := geom_reverse_sum_le hr0 hr1 j
  have hbound : (C / b) * ∑ i ∈ Finset.range j, (Real.exp (-lam)) ^ (j - 1 - i) ≤
      (C / b) * (1 / (1 - Real.exp (-lam))) :=
    mul_le_mul_of_nonneg_left hgeom (div_nonneg hC hb.le)
  have hclean : (C / b) * (1 / (1 - Real.exp (-lam))) = (C / b) / (1 - Real.exp (-lam)) := by ring
  exact htri.trans (hterm.trans (by rw [hpull, ← hclean]; exact hbound))

/-! ## 2. Record-Time Fiber Bracket, Exponent Gap, and Start Interval Width -/

/-- **Record-Time Fiber Power Bracket (`beyond-parity/records.tex`, Lemma 2):**
Given `|m - n · (A_signed / b^j)| ≤ H` with `A = |A_signed| > 0`, `b > 0`, `X ≤ n ≤ 2X`,
and `|m| ≥ 2H + 2` (`H ≥ 0`):
1. `X · A / (|m| + H) ≤ b^j ≤ 2 · X · A / (|m| - H)`;
2. The upper-to-lower ratio satisfies `(2 X A / (|m| - H)) / (X A / (|m| + H)) < 6`. -/
theorem record_fiber_power_bracket {m n A_signed b H X : ℝ} {j : ℕ}
    (hb : 0 < b) (hH : 0 ≤ H) (hX : 0 < X) (hA : 0 < |A_signed|)
    (hn_lo : X ≤ n) (hn_hi : n ≤ 2 * X)
    (hm : 2 * H + 2 ≤ |m|)
    (hoff : |m - n * (A_signed / b ^ j)| ≤ H) :
    X * |A_signed| / (|m| + H) ≤ b ^ j ∧
    b ^ j ≤ 2 * X * |A_signed| / (|m| - H) ∧
    (2 * X * |A_signed| / (|m| - H)) / (X * |A_signed| / (|m| + H)) < 6 := by
  have hbj : 0 < b ^ j := pow_pos hb j
  have hmH_pos : 0 < |m| - H := by linarith
  have hmHp_pos : 0 < |m| + H := by linarith
  have hn_pos : 0 < n := lt_of_lt_of_le hX hn_lo
  have hprod_abs : |n * (A_signed / b ^ j)| = n * |A_signed| / b ^ j := by
    rw [abs_mul, abs_div, abs_of_pos hn_pos, abs_of_pos hbj]; ring
  have htri_lo : |m| - H ≤ n * |A_signed| / b ^ j := by
    have h1 := abs_sub_abs_le_abs_sub m (n * (A_signed / b ^ j))
    rw [hprod_abs] at h1
    linarith only [h1, hoff]
  have htri_hi : n * |A_signed| / b ^ j ≤ |m| + H := by
    have h1 := abs_sub_abs_le_abs_sub (n * (A_signed / b ^ j)) m
    rw [abs_sub_comm, hprod_abs] at h1
    linarith only [h1, hoff]
  have hlo : X * |A_signed| / (|m| + H) ≤ b ^ j := by
    rw [div_le_iff₀ hmHp_pos]
    have h1 : X * |A_signed| ≤ n * |A_signed| := mul_le_mul_of_nonneg_right hn_lo hA.le
    have h2 : n * |A_signed| ≤ (|m| + H) * b ^ j := by
      rwa [div_le_iff₀ hbj] at htri_hi
    linarith only [h1, h2]
  have hhi : b ^ j ≤ 2 * X * |A_signed| / (|m| - H) := by
    rw [le_div_iff₀ hmH_pos]
    have h1 : (|m| - H) * b ^ j ≤ n * |A_signed| := by
      rwa [le_div_iff₀ hbj] at htri_lo
    have h2 : n * |A_signed| ≤ 2 * X * |A_signed| := mul_le_mul_of_nonneg_right hn_hi hA.le
    linarith only [h1, h2]
  have hrat : (2 * X * |A_signed| / (|m| - H)) / (X * |A_signed| / (|m| + H)) < 6 := by
    have hXA : 0 < X * |A_signed| := mul_pos hX hA
    have hsimp : (2 * X * |A_signed| / (|m| - H)) / (X * |A_signed| / (|m| + H)) =
        2 * (|m| + H) / (|m| - H) := by
      field_simp [hmH_pos.ne', hmHp_pos.ne', hX.ne', hA.ne']
    rw [hsimp, div_lt_iff₀ hmH_pos]
    linarith only [hm, hH]
  exact ⟨hlo, hhi, hrat⟩

/-- Because the power bracket ratio is `< 6` and `b ≥ 2`, two record times `j_1 ≤ j_2` sharing
`(m, |A_signed|)` satisfy `b^{j_2 - j_1} < 6`, hence `j_2 - j_1 ≤ 2` (at most 3 possible times!). -/
theorem record_fiber_exponent_gap_le_two {b L U : ℝ} {j1 j2 : ℕ}
    (hb : 2 ≤ b) (hL : 0 < L) (hj : j1 ≤ j2)
    (h1 : L ≤ b ^ j1) (h2 : b ^ j2 ≤ U) (hrat : U / L < 6) :
    j2 - j1 ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ j2 - j1 := by omega
  have hb_pos : 0 < b := by linarith
  have hpow_ge : (8 : ℝ) ≤ b ^ (j2 - j1) := by
    calc (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) := by norm_num
      _ ≤ b ^ (3 : ℕ) := pow_le_pow_left₀ (by norm_num) hb 3
      _ ≤ b ^ (j2 - j1) := pow_le_pow_right₀ (by linarith) h3
  have hpow_split : b ^ j2 = b ^ j1 * b ^ (j2 - j1) := by
    rw [← pow_add]; congr 1; omega
  have hmul : 8 * L ≤ U := by
    calc 8 * L ≤ b ^ (j2 - j1) * L := mul_le_mul_of_nonneg_right hpow_ge hL.le
      _ ≤ b ^ (j2 - j1) * b ^ j1 := mul_le_mul_of_nonneg_left h1 (by linarith)
      _ = b ^ j2 := by rw [hpow_split, mul_comm]
      _ ≤ U := h2
  have hU_lt : U < 6 * L := (div_lt_iff₀ hL).mp hrat
  linarith only [hmul, hU_lt, hL]

/-- For fixed `(m, A_signed, j)`, `|m| ≥ 2H + 2` and `b^j ≤ 2 X |A_signed| / (|m| - H)`, any two starting values
`n_1, n_2` satisfying the record offset bound lie within distance `|n_1 - n_2| ≤ 2 H b^j / |A_signed| ≤ 8 H X / |m|`. -/
theorem record_fiber_start_interval_width {m n1 n2 A_signed b H X : ℝ} {j : ℕ}
    (hb : 0 < b) (hH : 0 ≤ H) (hA : 0 < |A_signed|) (hm : 2 * H + 2 ≤ |m|)
    (hbj_hi : b ^ j ≤ 2 * X * |A_signed| / (|m| - H))
    (h1 : |m - n1 * (A_signed / b ^ j)| ≤ H)
    (h2 : |m - n2 * (A_signed / b ^ j)| ≤ H) :
    |n1 - n2| ≤ 2 * H * b ^ j / |A_signed| ∧
    2 * H * b ^ j / |A_signed| ≤ 8 * H * X / |m| := by
  have hbj : 0 < b ^ j := pow_pos hb j
  have hdiff : |(n2 - n1) * (A_signed / b ^ j)| ≤ 2 * H := by
    have heq : (n2 - n1) * (A_signed / b ^ j) =
        (m - n1 * (A_signed / b ^ j)) - (m - n2 * (A_signed / b ^ j)) := by ring
    rw [heq]
    calc |(m - n1 * (A_signed / b ^ j)) - (m - n2 * (A_signed / b ^ j))|
        ≤ |m - n1 * (A_signed / b ^ j)| + |m - n2 * (A_signed / b ^ j)| := abs_sub _ _
      _ ≤ H + H := add_le_add h1 h2
      _ = 2 * H := by ring
  have hwidth : |n1 - n2| ≤ 2 * H * b ^ j / |A_signed| := by
    rw [abs_mul, abs_div, abs_of_pos hbj, abs_sub_comm] at hdiff
    rw [le_div_iff₀ hA]
    have hmul : |n1 - n2| * |A_signed| / b ^ j ≤ 2 * H := by
      simpa only [mul_div_assoc] using hdiff
    rwa [div_le_iff₀ hbj] at hmul
  have hX_bound : 2 * H * b ^ j / |A_signed| ≤ 8 * H * X / |m| := by
    have hm_pos : 0 < |m| := by linarith
    have hmH_pos : 0 < |m| - H := by linarith
    have hX_nonneg : 0 ≤ X := by
      have : 0 < 2 * X * |A_signed| / (|m| - H) := lt_of_lt_of_le hbj hbj_hi
      have hnum : 0 < 2 * X * |A_signed| := (div_pos_iff_of_pos_right hmH_pos).mp this
      nlinarith
    have hstep1 : 2 * H * b ^ j / |A_signed| ≤ 4 * H * X / (|m| - H) := by
      calc 2 * H * b ^ j / |A_signed|
          ≤ 2 * H * (2 * X * |A_signed| / (|m| - H)) / |A_signed| :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hbj_hi (by linarith)) hA.le
        _ = 4 * H * X / (|m| - H) := by field_simp [hA.ne', hmH_pos.ne']; ring
    have hstep2 : 4 * H * X / (|m| - H) ≤ 8 * H * X / |m| := by
      rw [div_le_div_iff₀ hmH_pos hm_pos]
      have h4HX : 0 ≤ 4 * H * X := by positivity
      have hlin : |m| ≤ 2 * (|m| - H) := by linarith
      calc 4 * H * X * |m| ≤ 4 * H * X * (2 * (|m| - H)) := mul_le_mul_of_nonneg_left hlin h4HX
        _ = 8 * H * X * (|m| - H) := by ring
    exact hstep1.trans hstep2
  exact ⟨hwidth, hX_bound⟩

/-! ## 3. Exponent-One Passage Threshold (`exceptional-start-wall.md`) -/

/-- **Why the Passage Exponent Is Compared With One (Paper 4, Theorem 7):**
Suppose `E(X, Y) ≤ K · X / Y^θ` with `θ > 1` and `K > 0`. Any attained orbit minimum `a ≥ 2`
satisfies `1 ≤ E(a, a - 1) ≤ K · a / (a - 1)^θ`. Because `a ≤ 2(a - 1)`, this forces
`(a - 1)^{θ - 1} ≤ 2 K`, hence `a ≤ 1 + (2 K)^{1 / (θ - 1)}`, bounding all attained orbit
minima uniformly! -/
theorem passage_exponent_gt_one_bounds_minima {a K θ : ℝ}
    (ha : 2 ≤ a) (hK : 0 < K) (hθ : 1 < θ)
    (htail : 1 ≤ K * a / (a - 1) ^ θ) :
    (a - 1) ^ (θ - 1) ≤ 2 * K ∧ a ≤ 1 + (2 * K) ^ (1 / (θ - 1)) := by
  have ham1 : 0 < a - 1 := by linarith
  have ha_le : a ≤ 2 * (a - 1) := by linarith
  have hpow_pos : 0 < (a - 1) ^ θ := Real.rpow_pos_of_pos ham1 θ
  have h1 : (a - 1) ^ θ ≤ K * a := (one_le_div hpow_pos).mp htail
  have h2 : (a - 1) ^ θ ≤ 2 * K * (a - 1) := by
    calc (a - 1) ^ θ ≤ K * a := h1
      _ ≤ K * (2 * (a - 1)) := mul_le_mul_of_nonneg_left ha_le hK.le
      _ = 2 * K * (a - 1) := by ring
  have hsplit : (a - 1) ^ θ = (a - 1) ^ (θ - 1) * (a - 1) := by
    have : θ = (θ - 1) + 1 := by ring
    conv_lhs => rw [this, Real.rpow_add ham1, Real.rpow_one]
  rw [hsplit] at h2
  have hbase : (a - 1) ^ (θ - 1) ≤ 2 * K := le_of_mul_le_mul_right h2 ham1
  have hθm1 : 0 < θ - 1 := sub_pos.mpr hθ
  have hroot : a - 1 ≤ (2 * K) ^ (1 / (θ - 1)) := by
    have hr := Real.rpow_le_rpow (Real.rpow_nonneg ham1.le _) hbase (by positivity : (0 : ℝ) ≤ 1 / (θ - 1))
    rw [← Real.rpow_mul ham1.le, mul_one_div_cancel hθm1.ne', Real.rpow_one] at hr
    exact hr
  exact ⟨hbase, by linarith only [hroot]⟩

end CollatzBarriers

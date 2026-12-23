/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers.Defs
public import CollatzBarriers.Thm5Bridge
public import CollatzBarriers.Thm5BridgeExt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 5(b) Concrete `(s, s_r)` Slice Construction, High-Product Tail, 8-Corner Bound, and Composition

Pure-kernel Lean 4 formalization of the concrete classical `T_3` slice construction, high-product tail, one-window bad-shell bound, and 8-corner composition for Theorem 5(b) (`U3`):

1. `logb_3_2_bounds`: certified enclosure `63092975 / 10^8 ≤ log_3 2 ≤ 63092976 / 10^8`.
2. `classical_high_product_tail_bound`: unconditional proof via the `T_3` mod-`2^k` parity-vector
   bijection and Chernoff tilt `z = 23 / 36` that the high-product tail
   `S_tail(k) = {n ∈ [2^k, 2^{k+1}) : s_k(n) ≥ 1.012 · (log_3 2) · k}` satisfies
   `|S_tail(k)| ≤ 2^{(943928 / 10^6) · k}` for every `k : ℕ`.
3. `coord_multiaffine_le_eight_corners` and `coord_max_multiaffine_le_eight_corners`:
   3D coordinatewise-convexity reduction bounding `U`, `(N + M_2) / 2`, and `(F + M_2) / 2`
   on every certified box `[d_0, d_1] × [e_0, e_1] × [p_0, p_1]` by its 8 corners.
4. `thm5b_concrete_slice_to_cumulative_composition`: full concrete Theorem 5(b) composition
   for classical `T_3`. Unconditionally, it constructs concrete `S_diag(k)`, `A_{12}(k)`,
   `S_tail(k)`, and `(s, s_r)` slices, proves the high-product tail bound
   `|S_tail(k)| ≤ 2^{(943928 / 10^6) k}`, the one-window bad-shell bound
   `|S_diag(k)| ≤ 2^{(94995558 / 10^8) k}` (`k ≥ 2^{40}`), and, also for `k ≥ 2^{40}`, the inclusion
   `S_diag(k) ⊆ A_{12}(k) ⊆ S_tail(k) ∪ ⋃_{s, s_r ≤ k} Slice(k, s, s_r)` (so `A_{12}(k)` is
   covered by the high-product tail together with the slices); for every nonempty low-product
   slice (`s < 1.012 · (log_3 2) · k`), it proves coordinate coverage inside the box
   `[-ε, 0.012] × [-ε, 1] × [0.63092975, 0.63092976]`, constructs the concrete second-window
   parity map `f_k : ℕ → (Fin m → Bool)`, transfers the menu cutoff
   `s' ≥ m_2 k - p(1 - ε) v_m`, and proves the unconditional direct-slice and menu-image caps.
   For `0 < σ ≤ 1/1000`, `V ≥ 0.943928` and `max(7/8, 0.94476, V + 4 · 10^{-9}) ≤ a ≤ 0.94995558`, conditionally
   on an externally supplied 14-bit rectangle cover `Rects` of that box (preserving `2^{13} ≤ mz2 < 2^{14}`,
   i.e. `z_2 ≥ 1/2`, numerators of `x, y, w1, w0, q` in `[1, 2^{14})`, `0 < χ < 1`, and the non-strict `14` and
   `2^7` shifts) where in each box either all eight corners have direct exponent `U ≤ V`, or all eight have
   `(N + M_2)/2 ≤ V` and `(F + M_2)/2 ≤ V`, together with a single finite set `Ks : Finset ℕ` of exceptional
   band starts and an external finite-sample collision estimate holding on every eligible shell `k ≥ 2^{40}`
   outside `⋃_{K_i ∈ Ks} [K_i, (150801/49597) K_i]` (so every sufficiently large shell satisfies the estimate;
   an unbounded family of exceptional bands cannot be substituted directly), it deduces the improved good-shell
   bound `|S_diag(k)| ≤ 2^{a k}` and cumulative bound `#{1 ≤ n ≤ ⌊X⌋ : ∀ j ≥ 1, n ≤ T_3^[j] n} < 5 X^a` for all
   `X ≥ 2^{2^{41}}` outside every closed band `[2^{K_i}, 2^{3.06 K_i}]` (`K_i ∈ Ks`, as in the unrefereed
   companion Zenodo preprint *Two-Window Ineffective Upper Bound for Classical 3x+1 Collatz Infinite Stopping
   Times: N_T(X) = O(X^0.94476)*, v4, `doi:10.5281/zenodo.24758733`, Sec. 3, Proof of Theorems 1–2, parts
   (ii)–(iii), and Lemmas 13–14; referred to as Paper 1).

Generated and checked by AI systems.
-/

@[expose] public section

namespace CollatzBarriers

/-! ## 1. Certified `log_3 2` Enclosure and High-Product Tail Entropy Bound -/

private lemma log_one_sub_bounds_t5 {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - |x| ^ (n + 1) / (1 - |x|) ≤
      Real.log (1 - x) ∧
    Real.log (1 - x) ≤
      -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + |x| ^ (n + 1) / (1 - |x|) := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le hx n)
  constructor <;> linarith [h.1, h.2]

private lemma log_three_bounds_t5 :
    (1098612288 : ℝ) / 10 ^ 9 ≤ Real.log 3 ∧ Real.log 3 ≤ (1098612290 : ℝ) / 10 ^ 9 := by
  have hln2 := abs_le.mp Real.log_two_near_10
  rw [show (10 ^ 10 : ℝ) = 10000000000 by norm_num] at hln2
  have hln2_lo : (287209 : ℝ) / 414355 - 1 / 10000000000 ≤ Real.log 2 := by linarith [hln2.1]
  have hln2_hi : Real.log 2 ≤ (287209 : ℝ) / 414355 + 1 / 10000000000 := by linarith [hln2.2]
  have hbx := log_one_sub_bounds_t5 (x := (1 / 9 : ℝ)) (by norm_num) 10
  have hsum10 : ∑ i ∈ Finset.range 10, (1 / 9 : ℝ) ^ (i + 1) / (i + 1) =
      (1 / 9 : ℝ) + (1 / 9) ^ 2 / 2 + (1 / 9) ^ 3 / 3 + (1 / 9) ^ 4 / 4 + (1 / 9) ^ 5 / 5 +
      (1 / 9) ^ 6 / 6 + (1 / 9) ^ 7 / 7 + (1 / 9) ^ 8 / 8 + (1 / 9) ^ 9 / 9 + (1 / 9) ^ 10 / 10 := by
    simp [Finset.sum_range_succ]; ring
  rw [hsum10, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 9)] at hbx
  have hlog3_eq : Real.log 3 = (3 * Real.log 2 - Real.log (1 - (1 / 9 : ℝ))) / 2 := by
    have h1 : (1 - (1 / 9 : ℝ)) = (2 : ℝ) ^ (3 : ℕ) / (3 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h1, Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast; ring
  rw [hlog3_eq]
  constructor <;> norm_num at hbx ⊢ <;> linarith [hbx.1, hbx.2, hln2_lo, hln2_hi]

/-- Certified enclosure `63092975 / 10^8 ≤ log_3 2 ≤ 63092976 / 10^8`. -/
theorem logb_3_2_bounds :
    (63092975 : ℝ) / 10 ^ 8 ≤ Real.logb 3 2 ∧ Real.logb 3 2 ≤ (63092976 : ℝ) / 10 ^ 8 := by
  have hln2 := abs_le.mp Real.log_two_near_10
  rw [show (10 ^ 10 : ℝ) = 10000000000 by norm_num] at hln2
  have hln2_lo : (287209 : ℝ) / 414355 - 1 / 10000000000 ≤ Real.log 2 := by linarith [hln2.1]
  have hln2_hi : Real.log 2 ≤ (287209 : ℝ) / 414355 + 1 / 10000000000 := by linarith [hln2.2]
  have hln3 := log_three_bounds_t5
  have hln3_pos : 0 < Real.log 3 := by linarith [hln3.1]
  unfold Real.logb
  constructor
  · rw [le_div_iff₀ hln3_pos]; norm_num at hln3 ⊢; nlinarith [hln2_lo, hln3.2]
  · rw [div_le_iff₀ hln3_pos]; norm_num at hln3 ⊢; nlinarith [hln2_hi, hln3.1]

private lemma tail_tilt_ent_le :
    binaryTiltEnt 1 (1277 / 2000 : ℝ) (23 / 36 : ℝ) ≤ (943928 : ℝ) / 10 ^ 6 := by
  have hln2 := abs_le.mp Real.log_two_near_10
  rw [show (10 ^ 10 : ℝ) = 10000000000 by norm_num] at hln2
  have hln2_lo : (287209 : ℝ) / 414355 - 1 / 10000000000 ≤ Real.log 2 := by linarith [hln2.1]
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln3 := log_three_bounds_t5
  have hb24 := (log_one_sub_bounds_t5 (x := (1 / 24 : ℝ)) (by norm_num) 5).1
  have hsum5 : ∑ i ∈ Finset.range 5, (1 / 24 : ℝ) ^ (i + 1) / (i + 1) =
      (1 / 24 : ℝ) + (1 / 24) ^ 2 / 2 + (1 / 24) ^ 3 / 3 + (1 / 24) ^ 4 / 4 + (1 / 24) ^ 5 / 5 := by
    simp [Finset.sum_range_succ]; ring
  rw [hsum5, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 24)] at hb24
  have hb13 := (log_one_sub_bounds_t5 (x := (1 / 13 : ℝ)) (by norm_num) 6).2
  have hsum6 : ∑ i ∈ Finset.range 6, (1 / 13 : ℝ) ^ (i + 1) / (i + 1) =
      (1 / 13 : ℝ) + (1 / 13) ^ 2 / 2 + (1 / 13) ^ 3 / 3 + (1 / 13) ^ 4 / 4 +
      (1 / 13) ^ 5 / 5 + (1 / 13) ^ 6 / 6 := by
    simp [Finset.sum_range_succ]; ring
  rw [hsum6, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 13)] at hb13
  have hlog_z : Real.log (23 / 36 : ℝ) = Real.log (1 - (1 / 24 : ℝ)) + Real.log 2 - Real.log 3 := by
    have h1 : (23 / 36 : ℝ) = (1 - (1 / 24 : ℝ)) * 2 / 3 := by norm_num
    rw [h1, Real.log_div (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have hlog_1mz : Real.log (1 - (23 / 36 : ℝ)) = -Real.log (1 - (1 / 13 : ℝ)) - Real.log 3 := by
    have h1 : (1 - (23 / 36 : ℝ)) = ((1 - (1 / 13 : ℝ)) * 3)⁻¹ := by norm_num
    rw [h1, Real.log_inv, Real.log_mul (by norm_num) (by norm_num)]; ring
  unfold binaryTiltEnt Real.logb
  have hrew : -((1277 / 2000 : ℝ) * (Real.log (23 / 36) / Real.log 2)) -
        (1 - 1277 / 2000) * (Real.log (1 - 23 / 36) / Real.log 2) =
      (-(1277 / 2000 : ℝ) * Real.log (23 / 36) - (723 / 2000 : ℝ) * Real.log (1 - 23 / 36)) / Real.log 2 := by
    ring
  rw [show -(1277 / 2000 : ℝ) * (Real.log (23 / 36) / Real.log 2) -
      (1 - 1277 / 2000) * (Real.log (1 - 23 / 36) / Real.log 2) =
      (-(1277 / 2000 : ℝ) * Real.log (23 / 36) - (723 / 2000 : ℝ) * Real.log (1 - 23 / 36)) / Real.log 2 by ring]
  rw [div_le_iff₀ hln2_pos, hlog_z, hlog_1mz]
  norm_num at hb24 hb13 hln3 ⊢
  linarith [hb24, hb13, hln2_lo, hln3.2]

/-! ## 2. Unconditional `T_3` Parity Bijection and High-Product Tail Count `|S_tail(k)| ≤ 2^{0.943928 k}` -/

private def T3ParityVec (k n : ℕ) : Fin k → Bool :=
  fun j => decide (T3^[j.val] n % 2 = 1)

private lemma T3_mod_step (k n1 n2 : ℕ) (hmod : n1 % (2 ^ (k + 1)) = n2 % (2 ^ (k + 1))) :
    T3 n1 % (2 ^ k) = T3 n2 % (2 ^ k) := by
  have h2dvd : 2 ∣ 2 ^ (k + 1) := dvd_pow_self 2 (Nat.succ_ne_zero k)
  have h2 : n1 % 2 = n2 % 2 := by
    have h1 := congrArg (· % 2) hmod
    simpa [Nat.mod_mod_of_dvd _ h2dvd] using h1
  unfold T3
  by_cases hev : n1 % 2 = 0
  · have hev2 : n2 % 2 = 0 := by omega
    simp only [hev, hev2, ↓reduceIte]
    have hq1 : n1 = 2 * ((n1 / 2 ^ (k + 1)) * 2 ^ k) + n1 % 2 ^ (k + 1) := by
      have h1 := (Nat.div_add_mod n1 (2 ^ (k + 1))).symm
      have h2 : 2 ^ (k + 1) * (n1 / 2 ^ (k + 1)) = 2 * ((n1 / 2 ^ (k + 1)) * 2 ^ k) := by
        rw [pow_succ']; ring
      omega
    have hq2 : n2 = 2 * ((n2 / 2 ^ (k + 1)) * 2 ^ k) + n2 % 2 ^ (k + 1) := by
      have h1 := (Nat.div_add_mod n2 (2 ^ (k + 1))).symm
      have h2 : 2 ^ (k + 1) * (n2 / 2 ^ (k + 1)) = 2 * ((n2 / 2 ^ (k + 1)) * 2 ^ k) := by
        rw [pow_succ']; ring
      omega
    have hd1 : n1 / 2 = (n1 / 2 ^ (k + 1)) * 2 ^ k + (n1 % 2 ^ (k + 1)) / 2 := by
      conv_lhs => rw [hq1]
      exact Nat.mul_add_div (by decide : 0 < 2) _ _
    have hd2 : n2 / 2 = (n2 / 2 ^ (k + 1)) * 2 ^ k + (n2 % 2 ^ (k + 1)) / 2 := by
      conv_lhs => rw [hq2]
      exact Nat.mul_add_div (by decide : 0 < 2) _ _
    rw [hd1, hd2, hmod, Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right]
  · have ho2 : ¬ n2 % 2 = 0 := by omega
    simp only [hev, ho2, ↓reduceIte]
    have hq1 : 3 * n1 + 1 = 2 * ((3 * (n1 / 2 ^ (k + 1))) * 2 ^ k) + (3 * (n1 % 2 ^ (k + 1)) + 1) := by
      have h2 : 3 * (2 ^ (k + 1) * (n1 / 2 ^ (k + 1))) = 2 * ((3 * (n1 / 2 ^ (k + 1))) * 2 ^ k) := by
        rw [pow_succ']; ring
      calc 3 * n1 + 1
          = 3 * (2 ^ (k + 1) * (n1 / 2 ^ (k + 1)) + n1 % 2 ^ (k + 1)) + 1 := by rw [Nat.div_add_mod]
        _ = 2 * ((3 * (n1 / 2 ^ (k + 1))) * 2 ^ k) + (3 * (n1 % 2 ^ (k + 1)) + 1) := by rw [mul_add, h2]; ring
    have hq2 : 3 * n2 + 1 = 2 * ((3 * (n2 / 2 ^ (k + 1))) * 2 ^ k) + (3 * (n2 % 2 ^ (k + 1)) + 1) := by
      have h2 : 3 * (2 ^ (k + 1) * (n2 / 2 ^ (k + 1))) = 2 * ((3 * (n2 / 2 ^ (k + 1))) * 2 ^ k) := by
        rw [pow_succ']; ring
      calc 3 * n2 + 1
          = 3 * (2 ^ (k + 1) * (n2 / 2 ^ (k + 1)) + n2 % 2 ^ (k + 1)) + 1 := by rw [Nat.div_add_mod]
        _ = 2 * ((3 * (n2 / 2 ^ (k + 1))) * 2 ^ k) + (3 * (n2 % 2 ^ (k + 1)) + 1) := by rw [mul_add, h2]; ring
    have hd1 : (3 * n1 + 1) / 2 =
        (3 * (n1 / 2 ^ (k + 1))) * 2 ^ k + (3 * (n1 % 2 ^ (k + 1)) + 1) / 2 := by
      conv_lhs => rw [hq1]
      exact Nat.mul_add_div (by decide : 0 < 2) _ _
    have hd2 : (3 * n2 + 1) / 2 =
        (3 * (n2 / 2 ^ (k + 1))) * 2 ^ k + (3 * (n2 % 2 ^ (k + 1)) + 1) / 2 := by
      conv_lhs => rw [hq2]
      exact Nat.mul_add_div (by decide : 0 < 2) _ _
    rw [hd1, hd2, hmod, Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right]

private lemma T3_iter_mod (j : ℕ) : ∀ (k n1 n2 : ℕ), j ≤ k →
    n1 % (2 ^ k) = n2 % (2 ^ k) →
    T3^[j] n1 % (2 ^ (k - j)) = T3^[j] n2 % (2 ^ (k - j)) := by
  induction j with
  | zero => intro k n1 n2 _ hmod; simpa using hmod
  | succ j ih =>
    intro k n1 n2 hjk hmod
    have hk1 : k = (k - 1) + 1 := by omega
    have hstep := T3_mod_step (k - 1) n1 n2 (hk1 ▸ hmod)
    have hih := ih (k - 1) (T3 n1) (T3 n2) (by omega) hstep
    have hsub : k - 1 - j = k - (j + 1) := by omega
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← hsub]
    exact hih

private lemma T3_parity_mod_eq (k n1 n2 : ℕ) (hmod : n1 % (2 ^ k) = n2 % (2 ^ k)) :
    T3ParityVec k n1 = T3ParityVec k n2 := by
  ext j
  unfold T3ParityVec
  have hlt : j.val < k := j.isLt
  have hm := T3_iter_mod j.val k n1 n2 (by omega) hmod
  have h2dvd : 2 ∣ 2 ^ (k - j.val) := dvd_pow_self 2 (by omega)
  have hmod2 : T3^[j.val] n1 % 2 = T3^[j.val] n2 % 2 := by
    have h1 := congrArg (· % 2) hm
    simpa [Nat.mod_mod_of_dvd _ h2dvd] using h1
  rw [hmod2]

private lemma T3_step_mod_inj (k r1 r2 : ℕ)
    (hr1 : r1 < 2 ^ (k + 1)) (hr2 : r2 < 2 ^ (k + 1))
    (h2 : r1 % 2 = r2 % 2) (hT : T3 r1 % (2 ^ k) = T3 r2 % (2 ^ k)) : r1 = r2 := by
  have hdiff : ∀ a b : ℕ, b ≤ a → a < 2 ^ (k + 1) → a % 2 = b % 2 →
      T3 a % (2 ^ k) = T3 b % (2 ^ k) → a = b := by
    intro a b hba ha ha2 haT
    unfold T3 at haT
    by_cases hev : a % 2 = 0
    · have hevb : b % 2 = 0 := by omega
      simp only [hev, hevb, ↓reduceIte] at haT
      have hdvd : 2 ^ k ∣ a / 2 - b / 2 := (Nat.modEq_iff_dvd' (Nat.div_le_div_right hba)).mp haT.symm
      obtain ⟨q, hq⟩ := hdvd
      have hab : a - b = 2 ^ (k + 1) * q := by
        calc a - b = 2 * (a / 2 - b / 2) := by omega
          _ = 2 * (2 ^ k * q) := by rw [hq]
          _ = 2 ^ (k + 1) * q := by rw [pow_succ']; ring
      have hq0 : q = 0 := by
        by_contra hne
        have : 2 ^ (k + 1) ≤ a - b := by rw [hab]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [hq0, mul_zero] at hab; omega
    · have hob : ¬ b % 2 = 0 := by omega
      simp only [hev, hob, ↓reduceIte] at haT
      have hle : (3 * b + 1) / 2 ≤ (3 * a + 1) / 2 := Nat.div_le_div_right (by omega)
      have hdvd : 2 ^ k ∣ (3 * a + 1) / 2 - (3 * b + 1) / 2 := (Nat.modEq_iff_dvd' hle).mp haT.symm
      obtain ⟨q, hq⟩ := hdvd
      have h2k1_dvd_mul : 2 ^ (k + 1) ∣ 3 * (a - b) := by
        refine ⟨q, ?_⟩
        have hsub : 3 * (a - b) = 2 * ((3 * a + 1) / 2 - (3 * b + 1) / 2) := by omega
        calc 3 * (a - b) = 2 * ((3 * a + 1) / 2 - (3 * b + 1) / 2) := hsub
          _ = 2 * (2 ^ k * q) := by rw [hq]
          _ = 2 ^ (k + 1) * q := by rw [pow_succ']; ring
      have hcop : Nat.Coprime (2 ^ (k + 1)) 3 := (by decide : Nat.Coprime 2 3).pow_left (k + 1)
      have h2k1_dvd : 2 ^ (k + 1) ∣ a - b := hcop.dvd_of_dvd_mul_left h2k1_dvd_mul
      obtain ⟨q', hq'⟩ := h2k1_dvd
      have hq'0 : q' = 0 := by
        by_contra hne
        have : 2 ^ (k + 1) ≤ a - b := by rw [hq']; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [hq'0, mul_zero] at hq'; omega
  by_cases hle : r2 ≤ r1
  · exact hdiff r1 r2 hle hr1 h2 hT
  · exact (hdiff r2 r1 (by omega) hr2 h2.symm hT.symm).symm

private lemma T3_parity_bijective (k : ℕ) :
    Function.Bijective (fun r : Fin (2 ^ k) => T3ParityVec k r.val) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_bool]⟩
  induction k with
  | zero =>
    intro r1 r2 _
    ext; have := r1.isLt; have := r2.isLt; simp at *
  | succ k ih =>
    intro r1 r2 hpar
    have h2 : r1.val % 2 = r2.val % 2 := by
      have h0 := congrFun hpar 0
      simp only [T3ParityVec, Fin.val_zero, Function.iterate_zero, id_eq] at h0
      by_cases h1 : r1.val % 2 = 1 <;> by_cases h2' : r2.val % 2 = 1 <;>
        simp [h1, h2'] at h0 <;> omega
    let t1 : Fin (2 ^ k) := ⟨T3 r1.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
    let t2 : Fin (2 ^ k) := ⟨T3 r2.val % 2 ^ k, Nat.mod_lt _ (by positivity)⟩
    have ht_par : T3ParityVec k t1.val = T3ParityVec k t2.val := by
      rw [T3_parity_mod_eq k t1.val (T3 r1.val) (Nat.mod_mod _ _),
          T3_parity_mod_eq k t2.val (T3 r2.val) (Nat.mod_mod _ _)]
      ext j
      have hs := congrFun hpar j.succ
      simp only [T3ParityVec, Fin.val_succ, Function.iterate_succ_apply] at hs ⊢
      exact hs
    have ht_eq : t1 = t2 := ih ht_par
    have hT : T3 r1.val % 2 ^ k = T3 r2.val % 2 ^ k := congrArg Fin.val ht_eq
    ext
    exact T3_step_mod_inj k r1.val r2.val r1.isLt r2.isLt h2 hT

private lemma T3OddCount_eq_parity_weight (k n : ℕ) :
    T3OddCount k n = (Finset.univ.filter (fun j : Fin k => T3ParityVec k n j = true)).card := by
  unfold T3OddCount T3ParityVec
  refine Finset.card_bij (fun t ht => ⟨t, Finset.mem_range.mp (Finset.mem_filter.mp ht).1⟩) ?_ ?_ ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq]
    exact (Finset.mem_filter.mp ht).2
  · intro t1 _ t2 _ h; exact congrArg Fin.val h
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj
    exact ⟨j.val, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr j.isLt, hj⟩, rfl⟩

private lemma binary_weight_tilt_sum (z : ℝ) : ∀ k : ℕ,
    ∑ w : Fin k → Bool,
      z ^ (Finset.univ.filter (fun j : Fin k => w j = true)).card *
      (1 - z) ^ (k - (Finset.univ.filter (fun j : Fin k => w j = true)).card) = 1 := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    let e : Bool × (Fin k → Bool) ≃ (Fin (k + 1) → Bool) :=
      { toFun := fun p => Fin.cons (α := fun _ => Bool) p.1 p.2
        invFun := fun w => (w 0, fun j => w j.succ)
        left_inv := fun ⟨b, w'⟩ => by ext <;> simp
        right_inv := fun w => by ext j; refine Fin.cases ?_ ?_ j <;> simp }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    have hcard_cons : ∀ (b : Bool) (w' : Fin k → Bool),
        (Finset.univ.filter (fun j : Fin (k + 1) => Fin.cons (α := fun _ => Bool) b w' j = true)).card =
        (if b then 1 else 0) + (Finset.univ.filter (fun j : Fin k => w' j = true)).card := by
      intro b w'
      let Sf := (Finset.univ.filter (fun j : Fin k => w' j = true)).image Fin.succ
      have hcard_Sf : Sf.card = (Finset.univ.filter (fun j : Fin k => w' j = true)).card :=
        Finset.card_image_of_injective _ (Fin.succ_injective k)
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
        rw [← hcard_Sf]
        congr 1; ext j
        refine Fin.cases ?_ ?_ j
        · simp [Sf]
        · intro i; simp [Sf]
      · simp only [↓reduceIte]
        have hnot : (0 : Fin (k + 1)) ∉ Sf := by simp [Sf]
        rw [← hcard_Sf, add_comm 1 Sf.card, ← Finset.card_insert_of_notMem hnot]
        congr 1; ext j
        refine Fin.cases ?_ ?_ j
        · simp [Sf]
        · intro i; simp [Sf]
    have hle_k : ∀ w' : Fin k → Bool,
        (Finset.univ.filter (fun j : Fin k => w' j = true)).card ≤ k := fun w' =>
      (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
    have htrue : ∑ w' : Fin k → Bool,
          z ^ (Finset.univ.filter (fun j : Fin (k + 1) => e (true, w') j = true)).card *
          (1 - z) ^ (k + 1 - (Finset.univ.filter (fun j : Fin (k + 1) => e (true, w') j = true)).card) =
        z * ∑ w' : Fin k → Bool,
          z ^ (Finset.univ.filter (fun j : Fin k => w' j = true)).card *
          (1 - z) ^ (k - (Finset.univ.filter (fun j : Fin k => w' j = true)).card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w' _ => ?_
      change z ^ (Finset.univ.filter (fun j : Fin (k + 1) => Fin.cons (α := fun _ => Bool) true w' j = true)).card *
        (1 - z) ^ (k + 1 - (Finset.univ.filter (fun j : Fin (k + 1) => Fin.cons (α := fun _ => Bool) true w' j = true)).card) = _
      rw [hcard_cons true w']; simp only [↓reduceIte, pow_add, pow_one]
      have hsub : k + 1 - (1 + (Finset.univ.filter (fun j : Fin k => w' j = true)).card) =
          k - (Finset.univ.filter (fun j : Fin k => w' j = true)).card := by omega
      rw [hsub]; ring
    have hfalse : ∑ w' : Fin k → Bool,
          z ^ (Finset.univ.filter (fun j : Fin (k + 1) => e (false, w') j = true)).card *
          (1 - z) ^ (k + 1 - (Finset.univ.filter (fun j : Fin (k + 1) => e (false, w') j = true)).card) =
        (1 - z) * ∑ w' : Fin k → Bool,
          z ^ (Finset.univ.filter (fun j : Fin k => w' j = true)).card *
          (1 - z) ^ (k - (Finset.univ.filter (fun j : Fin k => w' j = true)).card) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w' _ => ?_
      change z ^ (Finset.univ.filter (fun j : Fin (k + 1) => Fin.cons (α := fun _ => Bool) false w' j = true)).card *
        (1 - z) ^ (k + 1 - (Finset.univ.filter (fun j : Fin (k + 1) => Fin.cons (α := fun _ => Bool) false w' j = true)).card) = _
      rw [hcard_cons false w']; simp only [Bool.false_eq_true, ↓reduceIte, zero_add]
      have hsub : k + 1 - (Finset.univ.filter (fun j : Fin k => w' j = true)).card =
          (k - (Finset.univ.filter (fun j : Fin k => w' j = true)).card) + 1 := by
        have := hle_k w'; omega
      rw [hsub, pow_succ]; ring
    rw [htrue, hfalse, ih]; ring

private lemma T3_parity_injOn_Ico (k : ℕ) :
    Set.InjOn (T3ParityVec k) (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Set ℕ) := by
  intro n1 hn1 n2 hn2 heq
  rw [Finset.mem_coe, Finset.mem_Ico] at hn1 hn2
  let r1 : Fin (2 ^ k) := ⟨n1 - 2 ^ k, by rw [pow_succ'] at hn1; omega⟩
  let r2 : Fin (2 ^ k) := ⟨n2 - 2 ^ k, by rw [pow_succ'] at hn2; omega⟩
  have hm1 : n1 % 2 ^ k = r1.val % 2 ^ k := by
    have : n1 = 2 ^ k + r1.val := by dsimp only [r1]; omega
    rw [this, Nat.add_mod_left]
  have hm2 : n2 % 2 ^ k = r2.val % 2 ^ k := by
    have : n2 = 2 ^ k + r2.val := by dsimp only [r2]; omega
    rw [this, Nat.add_mod_left]
  have hpar : T3ParityVec k r1.val = T3ParityVec k r2.val := by
    rw [← T3_parity_mod_eq k n1 r1.val hm1, ← T3_parity_mod_eq k n2 r2.val hm2]; exact heq
  have hr_eq : r1 = r2 := (T3_parity_bijective k).1 hpar
  have hval : n1 - 2 ^ k = n2 - 2 ^ k := congrArg Fin.val hr_eq
  omega

private lemma bool_vec_heavy_card_le (m : ℕ) {z s_lo : ℝ} (hz : (1 / 2 : ℝ) ≤ z) (hz1 : z < 1)
    (W : Finset (Fin m → Bool))
    (hW : ∀ w ∈ W, s_lo ≤ ((Finset.univ.filter (fun j : Fin m => w j = true)).card : ℝ)) :
    (W.card : ℝ) ≤ (2 : ℝ) ^ binaryTiltEnt (m : ℝ) s_lo z := by
  have hz_pos : 0 < z := by linarith
  have h1mz_pos : 0 < 1 - z := by linarith
  have hratio_ge1 : (1 : ℝ) ≤ z / (1 - z) := (one_le_div h1mz_pos).mpr (by linarith)
  have hterm_ge : ∀ w ∈ W,
      z ^ s_lo * (1 - z) ^ ((m : ℝ) - s_lo) ≤
      z ^ (Finset.univ.filter (fun j : Fin m => w j = true)).card *
      (1 - z) ^ (m - (Finset.univ.filter (fun j : Fin m => w j = true)).card) := by
    intro w hw
    set s : ℕ := (Finset.univ.filter (fun j : Fin m => w j = true)).card
    have hs_le : s ≤ m := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
    have hratio_pow : (z / (1 - z)) ^ s_lo ≤ (z / (1 - z)) ^ (s : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hratio_ge1 (hW w hw)
    have hmul := mul_le_mul_of_nonneg_right hratio_pow (Real.rpow_pos_of_pos h1mz_pos (m : ℝ)).le
    have hlhs : (z / (1 - z)) ^ s_lo * (1 - z) ^ (m : ℝ) =
        z ^ s_lo * (1 - z) ^ ((m : ℝ) - s_lo) := by
      rw [Real.div_rpow hz_pos.le h1mz_pos.le, div_eq_mul_inv, mul_assoc,
        mul_comm ((1 - z) ^ s_lo)⁻¹, ← div_eq_mul_inv, ← Real.rpow_sub h1mz_pos]
    have hrhs : (z / (1 - z)) ^ (s : ℝ) * (1 - z) ^ (m : ℝ) = z ^ s * (1 - z) ^ (m - s) := by
      rw [Real.div_rpow hz_pos.le h1mz_pos.le, div_eq_mul_inv, mul_assoc,
        mul_comm ((1 - z) ^ (s : ℝ))⁻¹, ← div_eq_mul_inv, ← Real.rpow_sub h1mz_pos,
        Real.rpow_natCast, show (m : ℝ) - (s : ℝ) = ((m - s : ℕ) : ℝ) by rw [Nat.cast_sub hs_le],
        Real.rpow_natCast]
    rwa [hlhs, hrhs] at hmul
  have hsum : (W.card : ℝ) * (z ^ s_lo * (1 - z) ^ ((m : ℝ) - s_lo)) ≤ 1 := by
    calc (W.card : ℝ) * (z ^ s_lo * (1 - z) ^ ((m : ℝ) - s_lo))
        = ∑ _w ∈ W, (z ^ s_lo * (1 - z) ^ ((m : ℝ) - s_lo)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ W,
            (z ^ (Finset.univ.filter (fun j : Fin m => w j = true)).card *
             (1 - z) ^ (m - (Finset.univ.filter (fun j : Fin m => w j = true)).card)) :=
          Finset.sum_le_sum hterm_ge
      _ ≤ ∑ w : Fin m → Bool,
            (z ^ (Finset.univ.filter (fun j : Fin m => w j = true)).card *
             (1 - z) ^ (m - (Finset.univ.filter (fun j : Fin m => w j = true)).card)) :=
          Finset.sum_le_univ_sum_of_nonneg fun w => by positivity
      _ = 1 := binary_weight_tilt_sum z m
  have hpow_eq : (z ^ s_lo * (1 - z) ^ ((m : ℝ) - s_lo))⁻¹ = (2 : ℝ) ^ binaryTiltEnt (m : ℝ) s_lo z := by
    have hp1 : z ^ s_lo = (2 : ℝ) ^ (Real.logb 2 z * s_lo) := by
      have hz2 : z = (2 : ℝ) ^ (Real.logb 2 z) := (Real.rpow_logb (by norm_num) (by norm_num) hz_pos).symm
      conv_lhs => rw [hz2]
      rw [← Real.rpow_mul (by norm_num)]
    have hp2 : (1 - z) ^ ((m : ℝ) - s_lo) = (2 : ℝ) ^ (Real.logb 2 (1 - z) * ((m : ℝ) - s_lo)) := by
      have h1mz2 : 1 - z = (2 : ℝ) ^ (Real.logb 2 (1 - z)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) h1mz_pos).symm
      conv_lhs => rw [h1mz2]
      rw [← Real.rpow_mul (by norm_num)]
    rw [hp1, hp2, ← Real.rpow_add (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1; unfold binaryTiltEnt; ring
  have hpos_prod : 0 < z ^ s_lo * (1 - z) ^ ((m : ℝ) - s_lo) := by positivity
  have h1 : (W.card : ℝ) ≤ (z ^ s_lo * (1 - z) ^ ((m : ℝ) - s_lo))⁻¹ := by
    rw [← one_div, le_div_iff₀ hpos_prod]; exact hsum
  rwa [hpow_eq] at h1

private lemma bool_two_window_card_le (k r : ℕ) (hr : r ≤ k) (s sr : ℕ)
    (hsr : sr ≤ r) (hsr_le : sr ≤ s) (hs_le : s - sr ≤ k - r)
    {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1) (hy0 : 0 < y) (hy1 : y < 1)
    (W : Finset (Fin k → Bool))
    (hW : ∀ w ∈ W,
      (Finset.univ.filter (fun j : Fin k => w j = true)).card = s ∧
      (Finset.univ.filter (fun j : Fin k => j.val < r ∧ w j = true)).card = sr) :
    (W.card : ℝ) ≤ (2 : ℝ) ^ (binaryTiltEnt (r : ℝ) (sr : ℝ) x +
      binaryTiltEnt ((k : ℝ) - (r : ℝ)) ((s : ℝ) - (sr : ℝ)) y) := by
  have h1mx : 0 < 1 - x := by linarith
  have h1my : 0 < 1 - y := by linarith
  let e : (Fin k → Bool) ≃ (Fin r → Bool) × (Fin (k - r) → Bool) :=
    { toFun := fun w => (fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩,
        fun j => w ⟨r + j.val, by omega⟩)
      invFun := fun p idx => if h : idx.val < r then p.1 ⟨idx.val, h⟩ else p.2 ⟨idx.val - r, by omega⟩
      left_inv := fun w => by
        ext idx
        by_cases h : idx.val < r
        · simp [h]
        · simp only [h, ↓reduceDIte]
          congr 1; ext; dsimp; omega
      right_inv := fun ⟨u, v⟩ => by
        ext i
        · simp [i.isLt]
        · have hnot : ¬ (r + i.val < r) := by omega
          simp only [hnot, ↓reduceDIte]
          congr 1; ext; dsimp; omega }
  let c1 : (Fin k → Bool) → ℕ := fun w =>
    (Finset.univ.filter (fun i : Fin r => (e w).1 i = true)).card
  let c2 : (Fin k → Bool) → ℕ := fun w =>
    (Finset.univ.filter (fun j : Fin (k - r) => (e w).2 j = true)).card
  have hsum_all : ∑ w : Fin k → Bool,
      (x ^ c1 w * (1 - x) ^ (r - c1 w)) * (y ^ c2 w * (1 - y) ^ ((k - r) - c2 w)) = 1 := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hinner : ∀ u : Fin r → Bool, ∑ v : Fin (k - r) → Bool,
        (x ^ c1 (e.symm (u, v)) * (1 - x) ^ (r - c1 (e.symm (u, v)))) *
        (y ^ c2 (e.symm (u, v)) * (1 - y) ^ ((k - r) - c2 (e.symm (u, v)))) =
        (x ^ (Finset.univ.filter (fun i : Fin r => u i = true)).card *
         (1 - x) ^ (r - (Finset.univ.filter (fun i : Fin r => u i = true)).card)) * 1 := by
      intro u
      have hsimp : ∀ v : Fin (k - r) → Bool,
          c1 (e.symm (u, v)) = (Finset.univ.filter (fun i : Fin r => u i = true)).card ∧
          c2 (e.symm (u, v)) = (Finset.univ.filter (fun j : Fin (k - r) => v j = true)).card := by
        intro v
        dsimp only [c1, c2]; rw [e.apply_symm_apply]; exact ⟨rfl, rfl⟩
      conv_lhs =>
        arg 2; ext v
        rw [(hsimp v).1, (hsimp v).2]
      rw [← Finset.mul_sum, binary_weight_tilt_sum y (k - r)]
    simp_rw [hinner, mul_one]
    exact binary_weight_tilt_sum x r
  have hc12_eq : ∀ w ∈ W, c1 w = sr ∧ c2 w = s - sr := by
    intro w hw
    obtain ⟨hs_w, hsr_w⟩ := hW w hw
    have hc1 : c1 w = sr := by
      rw [← hsr_w]
      refine Finset.card_bij (fun i _ => ⟨i.val, Nat.lt_of_lt_of_le i.isLt hr⟩) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e] at hi ⊢
        exact ⟨i.isLt, hi⟩
      · intro i1 _ i2 _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        exact ⟨⟨j.val, hj.1⟩, by simp [e, hj.2], by ext; rfl⟩
    have hc2_bij : c2 w = (Finset.univ.filter (fun j : Fin k => ¬ j.val < r ∧ w j = true)).card := by
      refine Finset.card_bij (fun j _ => ⟨r + j.val, by omega⟩) ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, e] at hj ⊢
        exact ⟨by omega, hj⟩
      · intro j1 _ j2 _ h
        have hval := congrArg Fin.val h
        exact Fin.ext (by dsimp at hval; omega)
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
        refine ⟨⟨j.val - r, by omega⟩, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          change w ⟨r + (j.val - r), _⟩ = true
          have : (⟨r + (j.val - r), by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
          rw [this]; exact hj.2
        · exact Fin.ext (by dsimp; omega)
    have hsplit : Finset.univ.filter (fun j : Fin k => w j = true) =
        Finset.univ.filter (fun j : Fin k => j.val < r ∧ w j = true) ∪
        Finset.univ.filter (fun j : Fin k => ¬ j.val < r ∧ w j = true) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      by_cases h : j.val < r <;> simp [h]
    have hdisj : Disjoint (Finset.univ.filter (fun j : Fin k => j.val < r ∧ w j = true))
        (Finset.univ.filter (fun j : Fin k => ¬ j.val < r ∧ w j = true)) := by
      rw [Finset.disjoint_left]; intro j h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; exact h2.1 h1.1
    have hadd : sr + c2 w = s := by
      rw [← hsr_w, hc2_bij, ← Finset.card_union_of_disjoint hdisj, ← hsplit, hs_w]
    exact ⟨hc1, by omega⟩
  have hsum_W : (W.card : ℝ) *
      ((x ^ sr * (1 - x) ^ (r - sr)) * (y ^ (s - sr) * (1 - y) ^ ((k - r) - (s - sr)))) ≤ 1 := by
    calc (W.card : ℝ) *
          ((x ^ sr * (1 - x) ^ (r - sr)) * (y ^ (s - sr) * (1 - y) ^ ((k - r) - (s - sr))))
        = ∑ _w ∈ W, ((x ^ sr * (1 - x) ^ (r - sr)) * (y ^ (s - sr) * (1 - y) ^ ((k - r) - (s - sr)))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ w ∈ W, ((x ^ c1 w * (1 - x) ^ (r - c1 w)) * (y ^ c2 w * (1 - y) ^ ((k - r) - c2 w))) := by
          refine Finset.sum_congr rfl fun w hw => by rw [(hc12_eq w hw).1, (hc12_eq w hw).2]
      _ ≤ ∑ w : Fin k → Bool,
            ((x ^ c1 w * (1 - x) ^ (r - c1 w)) * (y ^ c2 w * (1 - y) ^ ((k - r) - c2 w))) :=
          Finset.sum_le_univ_sum_of_nonneg fun w => by positivity
      _ = 1 := hsum_all
  have hpow_eq : ((x ^ sr * (1 - x) ^ (r - sr)) * (y ^ (s - sr) * (1 - y) ^ ((k - r) - (s - sr))))⁻¹ =
      (2 : ℝ) ^ (binaryTiltEnt (r : ℝ) (sr : ℝ) x +
        binaryTiltEnt ((k : ℝ) - (r : ℝ)) ((s : ℝ) - (sr : ℝ)) y) := by
    have hpow_of : ∀ {z : ℝ} (hz : 0 < z) (n : ℕ), z ^ n = (2 : ℝ) ^ (Real.logb 2 z * (n : ℝ)) := by
      intro z hz n
      rw [← Real.rpow_natCast]
      have hz2 : z = (2 : ℝ) ^ (Real.logb 2 z) := (Real.rpow_logb (by norm_num) (by norm_num) hz).symm
      conv_lhs => rw [hz2]
      rw [← Real.rpow_mul (by norm_num)]
    rw [hpow_of hx0 sr, hpow_of h1mx (r - sr), hpow_of hy0 (s - sr), hpow_of h1my ((k - r) - (s - sr)),
      ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num),
      ← Real.rpow_neg (by norm_num)]
    congr 1
    rw [Nat.cast_sub hsr, Nat.cast_sub hs_le, Nat.cast_sub hr, Nat.cast_sub hsr_le]
    unfold binaryTiltEnt; ring
  have hpos_prod : 0 < (x ^ sr * (1 - x) ^ (r - sr)) * (y ^ (s - sr) * (1 - y) ^ ((k - r) - (s - sr))) := by
    positivity
  have h1 : (W.card : ℝ) ≤
      ((x ^ sr * (1 - x) ^ (r - sr)) * (y ^ (s - sr) * (1 - y) ^ ((k - r) - (s - sr))))⁻¹ := by
    rw [← one_div, le_div_iff₀ hpos_prod]; exact hsum_W
  rwa [hpow_eq] at h1

private lemma artanh_upper {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) ≤
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + u ^ 7 / 7 + u ^ 9 / (9 * (1 - u ^ 2))) := by
  let F : ℝ → ℝ := fun t =>
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7 + t ^ 9 / (9 * (1 - t ^ 2))) -
    (Real.log (1 + t) - Real.log (1 - t))
  have hF_deriv : ∀ t ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt F (4 * t ^ 10 / (9 * (1 - t ^ 2) ^ 2)) t := by
    intro t ⟨ht0, ht1⟩
    have h1pt : 0 < 1 + t := by linarith
    have h1mt : 0 < 1 - t := by linarith
    have h1mt2 : 0 < 1 - t ^ 2 := by nlinarith
    have h9 : 9 * (1 - t ^ 2) ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have hd3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).div_const (3 : ℝ) using 1; ring
    have hd5 : HasDerivAt (fun s : ℝ => s ^ 5 / 5) (t ^ 4) t := by
      convert (hasDerivAt_pow 5 t).div_const (5 : ℝ) using 1; ring
    have hd7 : HasDerivAt (fun s : ℝ => s ^ 7 / 7) (t ^ 6) t := by
      convert (hasDerivAt_pow 7 t).div_const (7 : ℝ) using 1; ring
    have hden : HasDerivAt (fun s : ℝ => 9 * (1 - s ^ 2)) (-(18 * t)) t := by
      convert ((hasDerivAt_pow 2 t).const_sub (1 : ℝ)).const_mul (9 : ℝ) using 1; ring
    have hd9 : HasDerivAt (fun s : ℝ => s ^ 9 / (9 * (1 - s ^ 2)))
        ((9 * t ^ 8 * (9 * (1 - t ^ 2)) - t ^ 9 * (-(18 * t))) / (9 * (1 - t ^ 2)) ^ 2) t := by
      convert (hasDerivAt_pow 9 t).div hden h9 using 1
    have hpoly := ((((hd1.add hd3).add hd5).add hd7).add hd9).const_mul (2 : ℝ)
    have hlp : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      convert ((hasDerivAt_id' t).const_add (1 : ℝ)).log h1pt.ne' using 1
    have hlm : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-(1 / (1 - t))) t := by
      convert ((hasDerivAt_id' t).const_sub (1 : ℝ)).log h1mt.ne' using 1; ring
    convert hpoly.sub (hlp.sub hlm) using 1
    field_simp [h1pt.ne', h1mt.ne', h1mt2.ne']; ring
  have hF_mono : MonotoneOn F (Set.Ico 0 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
    · exact fun t ht => (hF_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hF_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ico] at ht
      have hmem : t ∈ Set.Ico (0 : ℝ) 1 := ⟨ht.1.le, ht.2⟩
      rw [(hF_deriv t hmem).deriv]
      positivity
  have hF0 : F 0 = 0 := by dsimp only [F]; norm_num
  have hFu : 0 ≤ F u := by
    rw [← hF0]
    exact hF_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
  have hlog_eq : Real.log ((1 + u) / (1 - u)) = Real.log (1 + u) - Real.log (1 - u) :=
    Real.log_div (by linarith) (by linarith)
  dsimp only [F] at hFu
  linarith

/-- **Unconditional Classical One-Window Lagarias/Terras Bad-Shell Bound (`b1w = 0.94995558`):**
For every `k ≥ 2^{40}`, the diagonal dyadic shell
`S_diag(k) = {n ∈ [2^k, 2^{k+1}) : ∀ j ≥ 1, n ≤ T_3^[j] n}` has cardinality at most
`2^{(94995558 / 10^8) · k}`, proved unconditionally via the mod-`2^k` parity bijection and
Chernoff tilt `z = 53 / 84`. -/
theorem classical_one_window_badshell_bound (k : ℕ) (hk40 : 2 ^ 40 ≤ k) :
    let S_diag : Finset ℕ :=
      @Finset.filter ℕ (fun n => ∀ j : ℕ, 1 ≤ j → n ≤ T3^[j] n)
        (Classical.decPred _) (Finset.Ico (2 ^ k) (2 ^ (k + 1)))
    (S_diag.card : ℝ) ≤ (2 : ℝ) ^ (((94995558 : ℝ) / 10 ^ 8) * (k : ℝ)) := by
  intro S_diag
  let s0 : ℝ := (63092974 : ℝ) / 10 ^ 8
  let z : ℝ := (53 : ℝ) / 84
  -- Step 1: `binaryTiltEnt 1 s0 (53/84) ≤ 94995558 / 10^8` via `artanh_upper`
  have hB_le : binaryTiltEnt 1 s0 z ≤ (94995558 : ℝ) / 10 ^ 8 := by
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_z : Real.logb 2 z = -(Real.log (84 / 53 : ℝ) / Real.log 2) := by
      unfold Real.logb
      have h1 : Real.log z = -Real.log (84 / 53 : ℝ) := by
        dsimp only [z]; rw [← Real.log_inv]; norm_num
      rw [h1, neg_div]
    have hlog_1mz : Real.logb 2 (1 - z) = -(Real.log (84 / 31 : ℝ) / Real.log 2) := by
      unfold Real.logb
      have h1 : Real.log (1 - z) = -Real.log (84 / 31 : ℝ) := by
        dsimp only [z]; rw [← Real.log_inv]; norm_num
      rw [h1, neg_div]
    have h84_53 : Real.log (84 / 53 : ℝ) =
        Real.log ((1 + (5 / 37 : ℝ)) / (1 - (5 / 37 : ℝ))) +
        Real.log ((1 + (11 / 117 : ℝ)) / (1 - (11 / 117 : ℝ))) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h84_31 : Real.log (84 / 31 : ℝ) = Real.log 2 +
        Real.log ((1 + (5 / 37 : ℝ)) / (1 - (5 / 37 : ℝ))) +
        Real.log ((1 + (1 / 63 : ℝ)) / (1 - (1 / 63 : ℝ))) := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have ha1 := artanh_upper (u := (5 / 37 : ℝ)) (by norm_num) (by norm_num)
    have ha2 := artanh_upper (u := (11 / 117 : ℝ)) (by norm_num) (by norm_num)
    have ha3 := artanh_upper (u := (1 / 63 : ℝ)) (by norm_num) (by norm_num)
    have hnum_le : Real.log ((1 + (5 / 37 : ℝ)) / (1 - (5 / 37 : ℝ))) +
        s0 * Real.log ((1 + (11 / 117 : ℝ)) / (1 - (11 / 117 : ℝ))) +
        (1 - s0) * Real.log ((1 + (1 / 63 : ℝ)) / (1 - (1 / 63 : ℝ))) ≤
        ((94995558 : ℝ) / 10 ^ 8 - (1 - s0)) * Real.log 2 := by
      have hs0_nn : 0 ≤ s0 := by dsimp only [s0]; norm_num
      have h1ms0_nn : 0 ≤ 1 - s0 := by dsimp only [s0]; norm_num
      have hmul2 := mul_le_mul_of_nonneg_left ha2 hs0_nn
      have hmul3 := mul_le_mul_of_nonneg_left ha3 h1ms0_nn
      have hln2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      dsimp only [s0] at hmul2 hmul3 ⊢
      norm_num at ha1 hmul2 hmul3 ⊢
      linarith
    have hB_eq : binaryTiltEnt 1 s0 z = (1 - s0) +
        (Real.log ((1 + (5 / 37 : ℝ)) / (1 - (5 / 37 : ℝ))) +
         s0 * Real.log ((1 + (11 / 117 : ℝ)) / (1 - (11 / 117 : ℝ))) +
         (1 - s0) * Real.log ((1 + (1 / 63 : ℝ)) / (1 - (1 / 63 : ℝ)))) / Real.log 2 := by
      unfold binaryTiltEnt
      rw [hlog_z, hlog_1mz, h84_53, h84_31]
      field_simp [hln2_pos.ne']; ring
    rw [hB_eq]
    have hdiv := (div_le_iff₀ hln2_pos).mpr hnum_le
    linarith
  -- Step 2: For `k ≥ 2^{40}`, `Real.logb 2 (1 + 1 / (3 * 2^k)) ≤ 1 / 10^9`
  have hlog_le : Real.logb 2 (1 + 1 / (3 * (2 : ℝ) ^ k)) ≤ (1 : ℝ) / 10 ^ 9 := by
    have hk40' : 40 ≤ k := le_trans (by decide : 40 ≤ 2 ^ 40) hk40
    have h2k_ge : (10 ^ 12 : ℝ) ≤ (2 : ℝ) ^ k := by
      have h1 : (10 ^ 12 : ℝ) ≤ (2 : ℝ) ^ (40 : ℕ) := by norm_num
      exact h1.trans (pow_le_pow_right₀ (by norm_num) hk40')
    have hlog_num : Real.log (1 + 1 / (3 * (2 : ℝ) ^ k)) ≤ 1 / (3 * (2 : ℝ) ^ k) := by
      have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / (3 * (2 : ℝ) ^ k) by positivity)
      linarith
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold Real.logb
    rw [div_le_iff₀ hln2_pos]
    have hinv : 1 / (3 * (2 : ℝ) ^ k) ≤ 1 / (3 * (10 ^ 12 : ℝ)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith [Real.log_two_gt_d9]
  -- Step 3: Every `n ∈ S_diag` satisfies `s0 * k ≤ T3OddCount k n`
  have hW_lo : ∀ w ∈ S_diag.image (T3ParityVec k),
      s0 * (k : ℝ) ≤ ((Finset.univ.filter (fun j : Fin k => w j = true)).card : ℝ) := by
    intro w hw
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hw
    simp only [S_diag, Finset.mem_filter] at hn
    have hpow := (thm5b_classical_shell_and_cumulative_reduction.{0, 0}.1 k (by norm_num : (0 : ℝ) < 1 / 10 ^ 9)
      le_rfl hlog_le).1 n hn.1 hn.2 k
    have hlog3 := Real.logb_le_logb_of_le (b := 3) (by norm_num) (by positivity) hpow
    rw [Real.logb_rpow_eq_mul_logb_of_pos (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at hlog3
    rw [← T3OddCount_eq_parity_weight k n]
    have hp := logb_3_2_bounds.1
    have hcoeff : s0 ≤ (1 - (1 : ℝ) / 10 ^ 9) * Real.logb 3 2 := by
      dsimp only [s0]; linarith
    have h1 := mul_le_mul_of_nonneg_right hcoeff (Nat.cast_nonneg k)
    rw [mul_right_comm] at hlog3
    exact h1.trans hlog3
  have hcard_eq : (S_diag.image (T3ParityVec k)).card = S_diag.card :=
    Finset.card_image_of_injOn fun n1 hn1 n2 hn2 h => by
      rw [Finset.mem_coe] at hn1 hn2
      simp only [S_diag, Finset.mem_filter] at hn1 hn2
      exact T3_parity_injOn_Ico k (Finset.mem_coe.mpr hn1.1) (Finset.mem_coe.mpr hn2.1) h
  have hbd := bool_vec_heavy_card_le k (z := z) (s_lo := s0 * (k : ℝ))
    (by dsimp only [z]; norm_num) (by dsimp only [z]; norm_num) (S_diag.image (T3ParityVec k)) hW_lo
  rw [hcard_eq] at hbd
  refine hbd.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
  have hscale : binaryTiltEnt (k : ℝ) (s0 * (k : ℝ)) z = binaryTiltEnt 1 s0 z * (k : ℝ) := by
    unfold binaryTiltEnt; ring
  rw [hscale]
  exact mul_le_mul_of_nonneg_right hB_le (Nat.cast_nonneg k)

/-- **Unconditional Classical High-Product Tail Count (Paper 4, Theorem 5(b)):**
For every `k : ℕ`, the high-product tail
`S_tail(k) = {n ∈ [2^k, 2^{k+1}) : s_k(n) ≥ 1.012 · (log_3 2) · k}` has cardinality at most
`2^{(943928 / 10^6) · k}`, proved unconditionally via the mod-`2^k` `T_3` parity bijection and
Chernoff tilt `z = 23 / 36`. -/
theorem classical_high_product_tail_bound (k : ℕ) :
    let S_tail : Finset ℕ :=
      @Finset.filter ℕ (fun n => (1012 / 1000 : ℝ) * Real.logb 3 2 * (k : ℝ) ≤ (T3OddCount k n : ℝ))
        (Classical.decPred _) (Finset.Ico (2 ^ k) (2 ^ (k + 1)))
    (S_tail.card : ℝ) ≤ (2 : ℝ) ^ (((943928 : ℝ) / 10 ^ 6) * (k : ℝ)) := by
  intro S_tail
  let α : ℝ := 1277 / 2000
  let z : ℝ := 23 / 36
  have hz_pos : 0 < z := by dsimp only [z]; norm_num
  have h1mz_pos : 0 < 1 - z := by dsimp only [z]; norm_num
  have hratio_ge1 : (1 : ℝ) ≤ z / (1 - z) := by dsimp only [z]; norm_num
  have hα_lt : α ≤ (1012 / 1000 : ℝ) * Real.logb 3 2 := by
    have hp := logb_3_2_bounds.1
    dsimp only [α]; norm_num at hp ⊢; linarith
  -- Map `n ∈ [2^k, 2^{k+1})` injectively to `Fin k → Bool` via `T3ParityVec k`
  let φ : ℕ → (Fin k → Bool) := T3ParityVec k
  have hφ_inj : Set.InjOn φ (Finset.Ico (2 ^ k) (2 ^ (k + 1)) : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq
    rw [Finset.mem_coe, Finset.mem_Ico] at hn1 hn2
    let r1 : Fin (2 ^ k) := ⟨n1 - 2 ^ k, by rw [pow_succ'] at hn1; omega⟩
    let r2 : Fin (2 ^ k) := ⟨n2 - 2 ^ k, by rw [pow_succ'] at hn2; omega⟩
    have hm1 : n1 % 2 ^ k = r1.val % 2 ^ k := by
      have : n1 = 2 ^ k + r1.val := by dsimp only [r1]; omega
      rw [this, Nat.add_mod_left]
    have hm2 : n2 % 2 ^ k = r2.val % 2 ^ k := by
      have : n2 = 2 ^ k + r2.val := by dsimp only [r2]; omega
      rw [this, Nat.add_mod_left]
    have hpar : T3ParityVec k r1.val = T3ParityVec k r2.val := by
      rw [← T3_parity_mod_eq k n1 r1.val hm1, ← T3_parity_mod_eq k n2 r2.val hm2]; exact heq
    have hr_eq : r1 = r2 := (T3_parity_bijective k).1 hpar
    have hval : n1 - 2 ^ k = n2 - 2 ^ k := congrArg Fin.val hr_eq
    omega
  have hterm_ge : ∀ n ∈ S_tail,
      z ^ (α * (k : ℝ)) * (1 - z) ^ ((1 - α) * (k : ℝ)) ≤
      z ^ (Finset.univ.filter (fun j : Fin k => φ n j = true)).card *
      (1 - z) ^ (k - (Finset.univ.filter (fun j : Fin k => φ n j = true)).card) := by
    intro n hn
    simp only [S_tail, Finset.mem_filter] at hn
    set s : ℕ := (Finset.univ.filter (fun j : Fin k => φ n j = true)).card
    have hs_eq : T3OddCount k n = s := T3OddCount_eq_parity_weight k n
    have hs_le_k : s ≤ k := (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)
    have hs_ge_αk : α * (k : ℝ) ≤ (s : ℝ) := by
      have h1 : α * (k : ℝ) ≤ (1012 / 1000 : ℝ) * Real.logb 3 2 * (k : ℝ) :=
        mul_le_mul_of_nonneg_right hα_lt (Nat.cast_nonneg k)
      have h2 : (1012 / 1000 : ℝ) * Real.logb 3 2 * (k : ℝ) ≤ (s : ℝ) := by
        rw [← hs_eq]; exact hn.2
      exact h1.trans h2
    have hratio_pow : (z / (1 - z)) ^ (α * (k : ℝ)) ≤ (z / (1 - z)) ^ (s : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hratio_ge1 hs_ge_αk
    have hmul := mul_le_mul_of_nonneg_right hratio_pow (Real.rpow_pos_of_pos h1mz_pos (k : ℝ)).le
    have hlhs : (z / (1 - z)) ^ (α * (k : ℝ)) * (1 - z) ^ (k : ℝ) =
        z ^ (α * (k : ℝ)) * (1 - z) ^ ((1 - α) * (k : ℝ)) := by
      rw [Real.div_rpow hz_pos.le h1mz_pos.le, div_eq_mul_inv, mul_assoc,
        mul_comm ((1 - z) ^ (α * (k : ℝ)))⁻¹, ← div_eq_mul_inv, ← Real.rpow_sub h1mz_pos]
      congr 2; ring
    have hrhs : (z / (1 - z)) ^ (s : ℝ) * (1 - z) ^ (k : ℝ) = z ^ s * (1 - z) ^ (k - s) := by
      rw [Real.div_rpow hz_pos.le h1mz_pos.le, div_eq_mul_inv, mul_assoc,
        mul_comm ((1 - z) ^ (s : ℝ))⁻¹, ← div_eq_mul_inv, ← Real.rpow_sub h1mz_pos,
        Real.rpow_natCast,
        show (k : ℝ) - (s : ℝ) = ((k - s : ℕ) : ℝ) by rw [Nat.cast_sub hs_le_k],
        Real.rpow_natCast]
    rw [hlhs, hrhs] at hmul
    exact hmul
  have hsum_tail : (S_tail.card : ℝ) * (z ^ (α * (k : ℝ)) * (1 - z) ^ ((1 - α) * (k : ℝ))) ≤ 1 := by
    calc (S_tail.card : ℝ) * (z ^ (α * (k : ℝ)) * (1 - z) ^ ((1 - α) * (k : ℝ)))
        = ∑ _n ∈ S_tail, (z ^ (α * (k : ℝ)) * (1 - z) ^ ((1 - α) * (k : ℝ))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ n ∈ S_tail,
            (z ^ (Finset.univ.filter (fun j : Fin k => φ n j = true)).card *
             (1 - z) ^ (k - (Finset.univ.filter (fun j : Fin k => φ n j = true)).card)) :=
          Finset.sum_le_sum hterm_ge
      _ = ∑ w ∈ S_tail.image φ,
            (z ^ (Finset.univ.filter (fun j : Fin k => w j = true)).card *
             (1 - z) ^ (k - (Finset.univ.filter (fun j : Fin k => w j = true)).card)) := by
          symm
          exact Finset.sum_image fun x hx y hy hxy =>
            hφ_inj (Finset.mem_coe.mpr (Finset.mem_filter.mp hx).1)
              (Finset.mem_coe.mpr (Finset.mem_filter.mp hy).1) hxy
      _ ≤ ∑ w : Fin k → Bool,
            (z ^ (Finset.univ.filter (fun j : Fin k => w j = true)).card *
             (1 - z) ^ (k - (Finset.univ.filter (fun j : Fin k => w j = true)).card)) :=
          Finset.sum_le_univ_sum_of_nonneg fun w => by positivity
      _ = 1 := binary_weight_tilt_sum z k
  have hpow_eq : (z ^ (α * (k : ℝ)) * (1 - z) ^ ((1 - α) * (k : ℝ)))⁻¹ =
      (2 : ℝ) ^ (binaryTiltEnt 1 α z * (k : ℝ)) := by
    have hpow1 : z ^ (α * (k : ℝ)) = (2 : ℝ) ^ (Real.logb 2 z * (α * (k : ℝ))) := by
      have hz2 : z = (2 : ℝ) ^ (Real.logb 2 z) := (Real.rpow_logb (by norm_num) (by norm_num) hz_pos).symm
      conv_lhs => rw [hz2]
      rw [← Real.rpow_mul (by norm_num)]
    have hpow2 : (1 - z) ^ ((1 - α) * (k : ℝ)) = (2 : ℝ) ^ (Real.logb 2 (1 - z) * ((1 - α) * (k : ℝ))) := by
      have h1mz2 : 1 - z = (2 : ℝ) ^ (Real.logb 2 (1 - z)) :=
        (Real.rpow_logb (by norm_num) (by norm_num) h1mz_pos).symm
      conv_lhs => rw [h1mz2]
      rw [← Real.rpow_mul (by norm_num)]
    rw [hpow1, hpow2, ← Real.rpow_add (by norm_num), ← Real.rpow_neg (by norm_num)]
    congr 1; unfold binaryTiltEnt; ring
  have hpos_prod : 0 < z ^ (α * (k : ℝ)) * (1 - z) ^ ((1 - α) * (k : ℝ)) := by positivity
  have h1 : (S_tail.card : ℝ) ≤ (z ^ (α * (k : ℝ)) * (1 - z) ^ ((1 - α) * (k : ℝ)))⁻¹ := by
    rw [← one_div, le_div_iff₀ hpos_prod]
    exact hsum_tail
  rw [hpow_eq] at h1
  have h2 : (2 : ℝ) ^ (binaryTiltEnt 1 α z * (k : ℝ)) ≤ (2 : ℝ) ^ (((943928 : ℝ) / 10 ^ 6) * (k : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (mul_le_mul_of_nonneg_right tail_tilt_ent_le (Nat.cast_nonneg k))
  exact h1.trans h2

/-! ## 3. 3D Coordinatewise-Convexity 8-Corner Bound -/

private lemma affine_1d_le_endpoints {c0 c1 t0 t1 t V : ℝ}
    (ht0 : t0 ≤ t) (ht1 : t ≤ t1)
    (h0 : c0 + c1 * t0 ≤ V) (h1 : c0 + c1 * t1 ≤ V) : c0 + c1 * t ≤ V := by
  by_cases hc : 0 ≤ c1
  · nlinarith
  · nlinarith

/-- Any 3D multiaffine function `Φ d e p` (affine in each variable separately) is bounded on the
box `[d0, d1] × [e0, e1] × [p0, p1]` by the maximum over its 8 corners. -/
private lemma coord_multiaffine_le_eight_corners (Φ : ℝ → ℝ → ℝ → ℝ)
    (hd_aff : ∀ e p, ∃ c0 c1, ∀ d, Φ d e p = c0 + c1 * d)
    (he_aff : ∀ d p, ∃ c0 c1, ∀ e, Φ d e p = c0 + c1 * e)
    (hp_aff : ∀ d e, ∃ c0 c1, ∀ p, Φ d e p = c0 + c1 * p)
    {d0 d1 e0 e1 p0 p1 d e p V : ℝ}
    (hd : d0 ≤ d ∧ d ≤ d1) (he : e0 ≤ e ∧ e ≤ e1) (hp : p0 ≤ p ∧ p ≤ p1)
    (h8 : ∀ (bd be bp : Bool),
      Φ (if bd then d1 else d0) (if be then e1 else e0) (if bp then p1 else p0) ≤ V) :
    Φ d e p ≤ V := by
  have hfix_ep : ∀ (be bp : Bool), Φ d (if be then e1 else e0) (if bp then p1 else p0) ≤ V := by
    intro be bp
    obtain ⟨c0, c1, hc⟩ := hd_aff (if be then e1 else e0) (if bp then p1 else p0)
    rw [hc d]
    exact affine_1d_le_endpoints hd.1 hd.2 (by simpa [hc] using h8 false be bp)
      (by simpa [hc] using h8 true be bp)
  have hfix_p : ∀ (bp : Bool), Φ d e (if bp then p1 else p0) ≤ V := by
    intro bp
    obtain ⟨c0, c1, hc⟩ := he_aff d (if bp then p1 else p0)
    rw [hc e]
    exact affine_1d_le_endpoints he.1 he.2 (by simpa [hc] using hfix_ep false bp)
      (by simpa [hc] using hfix_ep true bp)
  obtain ⟨c0, c1, hc⟩ := hp_aff d e
  rw [hc p]
  exact affine_1d_le_endpoints hp.1 hp.2 (by simpa [hc] using hfix_p false)
    (by simpa [hc] using hfix_p true)

private lemma coord_max_multiaffine_le_eight_corners (Φ₁ Φ₂ : ℝ → ℝ → ℝ → ℝ)
    (hd1 : ∀ e p, ∃ c0 c1, ∀ d, Φ₁ d e p = c0 + c1 * d)
    (he1 : ∀ d p, ∃ c0 c1, ∀ e, Φ₁ d e p = c0 + c1 * e)
    (hp1 : ∀ d e, ∃ c0 c1, ∀ p, Φ₁ d e p = c0 + c1 * p)
    (hd2 : ∀ e p, ∃ c0 c1, ∀ d, Φ₂ d e p = c0 + c1 * d)
    (he2 : ∀ d p, ∃ c0 c1, ∀ e, Φ₂ d e p = c0 + c1 * e)
    (hp2 : ∀ d e, ∃ c0 c1, ∀ p, Φ₂ d e p = c0 + c1 * p)
    {d0 d1 e0 e1 p0 p1 d e p V : ℝ}
    (hd : d0 ≤ d ∧ d ≤ d1) (he : e0 ≤ e ∧ e ≤ e1) (hp : p0 ≤ p ∧ p ≤ p1)
    (h8 : ∀ (bd be bp : Bool),
      max (Φ₁ (if bd then d1 else d0) (if be then e1 else e0) (if bp then p1 else p0))
          (Φ₂ (if bd then d1 else d0) (if be then e1 else e0) (if bp then p1 else p0)) ≤ V) :
    max (Φ₁ d e p) (Φ₂ d e p) ≤ V :=
  max_le
    (coord_multiaffine_le_eight_corners Φ₁ hd1 he1 hp1 hd he hp fun bd be bp =>
      le_trans (le_max_left _ _) (h8 bd be bp))
    (coord_multiaffine_le_eight_corners Φ₂ hd2 he2 hp2 hd he hp fun bd be bp =>
      le_trans (le_max_right _ _) (h8 bd be bp))

/-! ## 4. Concrete Theorem 5(b) Composition from Slices & Certified 14-Bit Rectangles to `N_{T_3}(X) < 5 X^a` -/

private lemma T3OddCount_add (k m n : ℕ) :
    T3OddCount (k + m) n = T3OddCount k n + T3OddCount m (T3^[k] n) := by
  unfold T3OddCount
  have hsplit : (Finset.range (k + m)).filter (fun t => T3^[t] n % 2 = 1) =
      (Finset.range k).filter (fun t => T3^[t] n % 2 = 1) ∪
      ((Finset.range m).filter (fun j => T3^[j] (T3^[k] n) % 2 = 1)).image (fun j => k + j) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hlt, hodd⟩
      by_cases htk : t < k
      · left; exact ⟨htk, hodd⟩
      · right
        refine ⟨t - k, ⟨by omega, ?_⟩, by omega⟩
        rw [← Function.iterate_add_apply, show t - k + k = t by omega]; exact hodd
    · rintro (⟨htk, hodd⟩ | ⟨j, ⟨hjm, hodd⟩, rfl⟩)
      · exact ⟨by omega, hodd⟩
      · refine ⟨by omega, ?_⟩
        rw [add_comm k j, Function.iterate_add_apply]; exact hodd
  have hdisj : Disjoint ((Finset.range k).filter (fun t => T3^[t] n % 2 = 1))
      (((Finset.range m).filter (fun j => T3^[j] (T3^[k] n) % 2 = 1)).image (fun j => k + j)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have hlt : t < k := Finset.mem_range.mp (Finset.mem_filter.mp ht1).1
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (add_right_injective k)]

private lemma max_add_div_two (a b c : ℝ) :
    (max a b + c) / 2 = max ((a + c) / 2) ((b + c) / 2) := by
  by_cases h : a ≤ b
  · rw [max_eq_right h, max_eq_right (by linarith)]
  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]

private lemma distant_tilt_identity {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ℓ J χ : ℝ) :
    let t : ℝ := χ * ℓ / 2
    binaryTiltEnt ℓ J q + (χ * ℓ) * Real.logb 2 (2 * Real.sqrt (q * (1 - q))) =
      2 * t + binaryTiltEnt (ℓ - 2 * t) (J - t) q := by
  intro t
  have h1mq : 0 < 1 - q := by linarith
  have hlog_lam : Real.logb 2 (2 * Real.sqrt (q * (1 - q))) =
      1 + (1 / 2 : ℝ) * (Real.logb 2 q + Real.logb 2 (1 - q)) := by
    rw [Real.logb_mul (by norm_num) (by positivity),
      Real.logb_self_eq_one (by norm_num),
      Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by positivity),
      Real.logb_mul hq0.ne' h1mq.ne']
  rw [hlog_lam]
  unfold binaryTiltEnt
  dsimp only [t]; ring

set_option maxHeartbeats 800000 in
/-- **Theorem 5(b) Concrete Slice-to-Shell and Cumulative Composition for Classical `T_3` (Paper 4, Theorem 5(b)):**
Composes every step of Theorem 5(b) concretely on classical `T_3` (zero abstract `A_slice`,
`f`, `S(k)`, external tail cap, external one-window bad-shell cap, external direct slice cap, or
external menu-image cap). Here `ε = 10^{-7}`, `β = 0.508`, `S_diag(k) = {n ∈ [2^k, 2^{k+1}) : ∀ j ≥ 1, n ≤ T_3^[j] n}`, `S_tail(k)` is the set of `n` in
that shell with at least `1.012 · (log_3 2) · k` odd steps among the first `k`, `A_{12}(k)` the set with `2^{(1-ε) i} ≤ 3^{T3OddCount i n}` for
`i ≤ k + ⌊β k⌋`, and `B(ℓ, J; q) = binaryTiltEnt ℓ J q`:
1. Unconditional high-product tail count `|S_tail(k)| ≤ 2^{0.943928 k}` for every `k : ℕ`;
2. Unconditional one-window Lagarias/Terras bad-shell cap `|S_diag(k)| ≤ 2^{(94995558 / 10^8) k}`
   for every `k ≥ 2^{40}`;
3. For every `k ≥ 2^{40}`, unconditional concrete `(s, s_r)` slice construction and coverage
   `S_diag(k) ⊆ A_{12}(k) ⊆ S_tail(k) ∪ ⋃ Slice(k, s, sr)`, with coordinate coverage
   `(d, e, log_3 2) ∈ [-ε, 0.012] × [-ε, 1] × [0.63092975, 0.63092976]` for every nonempty
   low-product slice (`s < 1.012 · (log_3 2) · k`), concrete second-window
   parity map `f_k : ℕ → (Fin m → Bool)`, menu cutoff transfer
   `m_2 k - p(1 - ε) v_m ≤ T3OddCount m (T3^[k] n)`, unconditional two-window direct slice cap
   `|Slice(k, s, sr)| ≤ 2^{B(r_k, s_r; x) + B(L_k, j_k; y)}` for `x, y ∈ (0, 1)`, and unconditional menu-image cap
   `|f_k(Slice(k, s, sr))| ≤ 2^{B(m_k, m_2 k - p(1 - ε) v_m; z_2)}` for `z_2 ∈ [1/2, 1)`;
4. For `0 < σ ≤ 1/1000`, `V ≥ 0.943928` and `max(7/8, 0.94476, V + 4 · 10^{-9}) ≤ a ≤ 0.94995558`, conditional end-to-end
   composition from a certified 14-bit rectangle cover `Rects` of
   `[-10^{-7}, 0.012] × [-10^{-7}, 1] × [0.63092975, 0.63092976]` (preserving `2^{13} ≤ mz2 < 2^{14}`, numerators of
   `x, y, w1, w0, q` in `[1, 2^{14})`, `0 < χ < 1`, and the non-strict `14` and `2^7` shifts) where in each box either all
   eight corners have direct exponent `U ≤ V`, or all eight have `(N + M_2)/2 ≤ V` and `(F + M_2)/2 ≤ V`, plus a single finite
   set `Ks : Finset ℕ` of exceptional band starts and the finite-sample collision inequality on concrete `(Slice, f_k)` for
   every matching rectangle on all eligible shells `k ≥ 2^{40}` outside `⋃_{K_i ∈ Ks} [K_i, (150801/49597) K_i]` (requiring
   the estimate on every sufficiently large shell; an unbounded family of exceptional bands cannot be substituted directly; as
   in the unrefereed companion Zenodo preprint `doi:10.5281/zenodo.24758733`, Sec. 3, Proof of Theorems 1–2, parts (ii)–(iii),
   and Lemmas 13–14; referred to as Paper 1), yielding the good-shell bound `|S_diag(k)| ≤ 2^{a k}` for all `k ≥ 2^{40}`
   outside `⋃_{K_i ∈ Ks} [K_i, (150801/49597) K_i]` and the direct cumulative diagonal bound
   `#{1 ≤ n ≤ ⌊X⌋ : ∀ j ≥ 1, n ≤ T_3^[j] n} < 5 X^a` for all `X ≥ 2^{2^{41}}` outside every closed band
   `[2^{K_i}, 2^{3.06 K_i}]` (`K_i ∈ Ks`). -/
theorem thm5b_concrete_slice_to_cumulative_composition
    {σ V a : ℝ}
    (hσ0 : 0 < σ) (hσ_le : σ ≤ (1 : ℝ) / 1000)
    (hV_tail : (943928 : ℝ) / 10 ^ 6 ≤ V)
    (ha_V : V + (4 : ℝ) / 10 ^ 9 ≤ a)
    (ha78 : (7 / 8 : ℝ) ≤ a) (ha944 : (94476 : ℝ) / 10 ^ 5 ≤ a)
    (ha_b1w : a ≤ (94995558 : ℝ) / 10 ^ 8) :
    let ε : ℝ := (1 : ℝ) / 10 ^ 7
    let τ : ℝ := (492 : ℝ) / 1000
    let β : ℝ := (508 : ℝ) / 1000
    let p : ℝ := Real.logb 3 2
    let S_diag : ℕ → Finset ℕ := fun k =>
      @Finset.filter ℕ (fun n => ∀ j : ℕ, 1 ≤ j → n ≤ T3^[j] n) (Classical.decPred _)
        (Finset.Ico (2 ^ k) (2 ^ (k + 1)))
    let S_tail : ℕ → Finset ℕ := fun k =>
      @Finset.filter ℕ (fun n => (1012 / 1000 : ℝ) * p * (k : ℝ) ≤ (T3OddCount k n : ℝ))
        (Classical.decPred _) (Finset.Ico (2 ^ k) (2 ^ (k + 1)))
    -- (1) Unconditional high-product tail bound
    (∀ k : ℕ, ((S_tail k).card : ℝ) ≤ (2 : ℝ) ^ (((943928 : ℝ) / 10 ^ 6) * (k : ℝ))) ∧
    -- (2) Unconditional one-window Lagarias/Terras bad-shell bound (`b1w = 0.94995558`)
    (∀ k : ℕ, 2 ^ 40 ≤ k → ((S_diag k).card : ℝ) ≤ (2 : ℝ) ^ (((94995558 : ℝ) / 10 ^ 8) * (k : ℝ))) ∧
    -- (3) Unconditional concrete `(s, s_r)` slice coverage, menu cutoff transfer, direct cap & menu cap
    (∀ k : ℕ, 2 ^ 40 ≤ k →
      let m_k : ℕ := ⌊β * (k : ℝ)⌋₊
      let vm : ℝ := β * (k : ℝ) - (m_k : ℝ)
      let A12 : Finset ℕ :=
        @Finset.filter ℕ (fun n => ∀ i ≤ k + m_k, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ (3 : ℝ) ^ (T3OddCount i n))
          (Classical.decPred _) (Finset.Ico (2 ^ k) (2 ^ (k + 1)))
      let Slice : ℕ → ℕ → Finset ℕ := fun s sr =>
        let r_k : ℕ := ⌈(τ + ((s : ℝ) / (p * (k : ℝ)) - 1) + 3 * ε + σ) * (k : ℝ)⌉₊
        @Finset.filter ℕ (fun n => T3OddCount k n = s ∧ T3OddCount r_k n = sr)
          (Classical.decPred _) A12
      let f_k : ℕ → (Fin m_k → Bool) := fun n idx => decide (T3^[k + idx.val] n % 2 = 1)
      S_diag k ⊆ A12 ∧
      A12 ⊆ S_tail k ∪ (Finset.range (k + 1)).biUnion (fun s => (Finset.range (k + 1)).biUnion (fun sr => Slice s sr)) ∧
      (∀ s ≤ k, ∀ sr ≤ k, (s : ℝ) < (1012 / 1000 : ℝ) * p * (k : ℝ) → (Slice s sr).Nonempty →
        let d : ℝ := (s : ℝ) / (p * (k : ℝ)) - 1
        let ρ : ℝ := τ + d + 3 * ε + σ
        let r_k : ℕ := ⌈ρ * (k : ℝ)⌉₊
        let e : ℝ := (sr : ℝ) / (p * (k : ℝ)) - (r_k : ℝ) / (k : ℝ)
        let m2 : ℝ := p * (β - d - ε * (1 + β))
        (-ε ≤ d) ∧ d ≤ (12 : ℝ) / 1000 ∧ -ε ≤ e ∧ e ≤ 1 ∧
        (∀ n ∈ Slice s sr, m2 * (k : ℝ) - p * (1 - ε) * vm ≤ (T3OddCount m_k (T3^[k] n) : ℝ)) ∧
        (∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
          ((Slice s sr).card : ℝ) ≤ (2 : ℝ) ^ (binaryTiltEnt (r_k : ℝ) (sr : ℝ) x +
            binaryTiltEnt ((k : ℝ) - (r_k : ℝ)) ((s : ℝ) - (sr : ℝ)) y)) ∧
        (∀ z2 : ℝ, (1 / 2 : ℝ) ≤ z2 → z2 < 1 →
          (((Slice s sr).image f_k).card : ℝ) ≤ (2 : ℝ) ^ binaryTiltEnt (m_k : ℝ) (m2 * (k : ℝ) - p * (1 - ε) * vm) z2))) ∧
    -- (4) Conditional good-shell and cumulative diagonal bound from certified 14-bit cover + companion Paper 1 (unrefereed Zenodo preprint doi:10.5281/zenodo.24758733, Sec. 3, Proof of Thms. 1–2 parts (ii)–(iii)) collision bound
    (∀ {ι : Type*} (Rects : Finset ι) (d0 d1 e0 e1 p0 p1 χ_r : ι → ℝ)
      (mx_r my_r mw1_r mw0_r mq_r mz2_r : ι → ℕ) (Ks : Finset ℕ),
      (∀ idx ∈ Rects,
        1 ≤ mx_r idx ∧ mx_r idx < 2 ^ 14 ∧
        1 ≤ my_r idx ∧ my_r idx < 2 ^ 14 ∧
        1 ≤ mw1_r idx ∧ mw1_r idx < 2 ^ 14 ∧
        1 ≤ mw0_r idx ∧ mw0_r idx < 2 ^ 14 ∧
        1 ≤ mq_r idx ∧ mq_r idx < 2 ^ 14 ∧
        2 ^ 13 ≤ mz2_r idx ∧ mz2_r idx < 2 ^ 14 ∧
        0 < χ_r idx ∧ χ_r idx < 1) →
      (∀ d e p' : ℝ,
        -ε ≤ d → d ≤ (12 : ℝ) / 1000 →
        -ε ≤ e → e ≤ 1 →
        (63092975 : ℝ) / 10 ^ 8 ≤ p' → p' ≤ (63092976 : ℝ) / 10 ^ 8 →
        ∃ idx ∈ Rects, d0 idx ≤ d ∧ d ≤ d1 idx ∧ e0 idx ≤ e ∧ e ≤ e1 idx ∧ p0 idx ≤ p' ∧ p' ≤ p1 idx) →
      (∀ idx ∈ Rects,
        let x : ℝ := (mx_r idx : ℝ) / (2 ^ 14 : ℝ)
        let y : ℝ := (my_r idx : ℝ) / (2 ^ 14 : ℝ)
        let w1 : ℝ := (mw1_r idx : ℝ) / (2 ^ 14 : ℝ)
        let w0 : ℝ := (mw0_r idx : ℝ) / (2 ^ 14 : ℝ)
        let q : ℝ := (mq_r idx : ℝ) / (2 ^ 14 : ℝ)
        let z2 : ℝ := (mz2_r idx : ℝ) / (2 ^ 14 : ℝ)
        let χ : ℝ := χ_r idx
        let U_fn : ℝ → ℝ → ℝ → ℝ := fun d e p' =>
          let ρ := τ + d + 3 * ε + σ
          let ℓ := 1 - ρ
          let A := p' * (ρ + e)
          let J := p' * (1 + d) - A
          binaryTiltEnt ρ A x + binaryTiltEnt ℓ J y
        let N_fn : ℝ → ℝ → ℝ → ℝ := fun d e p' =>
          let ρ := τ + d + 3 * ε + σ
          let ℓ := 1 - ρ
          let A := p' * (ρ + e)
          let J := p' * (1 + d) - A
          let t := χ * ℓ / 2
          U_fn d e p' + binaryTiltEnt J t w1 + binaryTiltEnt (ℓ - J) t w0 + max 0 (ρ + e - β) + ε
        let F_fn : ℝ → ℝ → ℝ → ℝ := fun d e p' =>
          let ρ := τ + d + 3 * ε + σ
          let ℓ := 1 - ρ
          let A := p' * (ρ + e)
          let J := p' * (1 + d) - A
          let t := χ * ℓ / 2
          2 * binaryTiltEnt ρ A x + 2 * t + binaryTiltEnt (ℓ - 2 * t) (J - t) q
        let M2_fn : ℝ → ℝ → ℝ → ℝ := fun d _e p' =>
          binaryTiltEnt β (p' * (β - d - ε * (1 + β))) z2
        (∀ (bd be bp : Bool),
          U_fn (if bd then d1 idx else d0 idx) (if be then e1 idx else e0 idx) (if bp then p1 idx else p0 idx) ≤ V) ∨
        (∀ (bd be bp : Bool),
          let dc := if bd then d1 idx else d0 idx
          let ec := if be then e1 idx else e0 idx
          let pc := if bp then p1 idx else p0 idx
          (N_fn dc ec pc + M2_fn dc ec pc) / 2 ≤ V ∧ (F_fn dc ec pc + M2_fn dc ec pc) / 2 ≤ V)) →
      (∀ (k : ℕ), 2 ^ 40 ≤ k →
        (∀ Ki ∈ Ks, k < Ki ∨ (150801 / 49597 : ℝ) * (Ki : ℝ) < (k : ℝ)) →
        ∀ (s sr : ℕ), s ≤ k → sr ≤ k → (s : ℝ) < (1012 / 1000 : ℝ) * p * (k : ℝ) →
        let m_k : ℕ := ⌊β * (k : ℝ)⌋₊
        let d : ℝ := (s : ℝ) / (p * (k : ℝ)) - 1
        let ρ : ℝ := τ + d + 3 * ε + σ
        let r_k : ℕ := ⌈ρ * (k : ℝ)⌉₊
        let e : ℝ := (sr : ℝ) / (p * (k : ℝ)) - (r_k : ℝ) / (k : ℝ)
        let L_k : ℝ := (k : ℝ) - (r_k : ℝ)
        let j_k : ℝ := (s : ℝ) - (sr : ℝ)
        let A12 : Finset ℕ :=
          @Finset.filter ℕ (fun n => ∀ i ≤ k + m_k, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ (3 : ℝ) ^ (T3OddCount i n))
            (Classical.decPred _) (Finset.Ico (2 ^ k) (2 ^ (k + 1)))
        let Slice : Finset ℕ :=
          @Finset.filter ℕ (fun n => T3OddCount k n = s ∧ T3OddCount r_k n = sr)
            (Classical.decPred _) A12
        let f_k : ℕ → (Fin m_k → Bool) := fun n idx => decide (T3^[k + idx.val] n % 2 = 1)
        ∀ idx ∈ Rects,
          d0 idx ≤ d → d ≤ d1 idx → e0 idx ≤ e → e ≤ e1 idx → p0 idx ≤ p → p ≤ p1 idx →
          let x : ℝ := (mx_r idx : ℝ) / (2 ^ 14 : ℝ)
          let y : ℝ := (my_r idx : ℝ) / (2 ^ 14 : ℝ)
          let w1 : ℝ := (mw1_r idx : ℝ) / (2 ^ 14 : ℝ)
          let w0 : ℝ := (mw0_r idx : ℝ) / (2 ^ 14 : ℝ)
          let q : ℝ := (mq_r idx : ℝ) / (2 ^ 14 : ℝ)
          let χ : ℝ := χ_r idx
          let t : ℝ := χ * (1 - ρ) / 2
          (collisionCount Slice f_k : ℝ) ≤
            13 * ((k + 1 : ℕ) : ℝ) ^ 2 *
              (2 : ℝ) ^ (binaryTiltEnt (r_k : ℝ) (sr : ℝ) x + binaryTiltEnt L_k j_k y +
                binaryTiltEnt j_k (t * (k : ℝ)) w1 + binaryTiltEnt (L_k - j_k) (t * (k : ℝ)) w0 +
                (max 0 (ρ + e - β) + ε) * (k : ℝ) + 70) +
            (2 : ℝ) ^ (2 * binaryTiltEnt (r_k : ℝ) (sr : ℝ) x + binaryTiltEnt L_k j_k q + 63) *
              (2 * Real.sqrt (q * (1 - q))) ^ (χ * L_k)) →
      (∀ k : ℕ, 2 ^ 40 ≤ k →
        (∀ Ki ∈ Ks, k < Ki ∨ (150801 / 49597 : ℝ) * (Ki : ℝ) < (k : ℝ)) →
        ((S_diag k).card : ℝ) ≤ (2 : ℝ) ^ (a * (k : ℝ))) ∧
      (∀ X : ℝ, (2 : ℝ) ^ (2 * 2 ^ 40) ≤ X →
        (∀ Ki ∈ Ks, X < (2 : ℝ) ^ Ki ∨ (2 : ℝ) ^ ((306 / 100 : ℝ) * (Ki : ℝ)) < X) →
        (((@Finset.filter ℕ (fun n => ∀ j : ℕ, 1 ≤ j → n ≤ T3^[j] n) (Classical.decPred _)
          (Finset.Icc 1 ⌊X⌋₊)).card : ℕ) : ℝ) < 5 * X ^ a)) := by
  intro ε τ β p S_diag S_tail
  have hp_bd := logb_3_2_bounds
  have hp_lo : (63092975 : ℝ) / 10 ^ 8 ≤ p := hp_bd.1
  have hp_hi : p ≤ (63092976 : ℝ) / 10 ^ 8 := hp_bd.2
  have hp_pos : 0 < p := by linarith
  have hp_lt1 : p < 1 := by linarith
  have hε_pos : 0 < ε := by dsimp only [ε]; norm_num
  have hε_lt1 : ε < 1 := by dsimp only [ε]; norm_num
  have hβ_nn : 0 ≤ β := by dsimp only [β]; norm_num
  have htail : ∀ k : ℕ, ((S_tail k).card : ℝ) ≤ (2 : ℝ) ^ (((943928 : ℝ) / 10 ^ 6) * (k : ℝ)) :=
    classical_high_product_tail_bound
  have hBadShell : ∀ k : ℕ, 2 ^ 40 ≤ k →
      ((S_diag k).card : ℝ) ≤ (2 : ℝ) ^ (((94995558 : ℝ) / 10 ^ 8) * (k : ℝ)) :=
    classical_one_window_badshell_bound
  have hT3_le : ∀ (i n : ℕ), T3OddCount i n ≤ i := fun i n =>
    (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (Finset.card_range i)
  -- Helper: from `2^{(1 - ε) i} ≤ 3^{T3OddCount i n}` deduce `(1 - ε) p i ≤ T3OddCount i n`
  have hlog3_of_pow : ∀ (i s : ℕ), (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ (3 : ℝ) ^ s →
      (1 - ε) * p * (i : ℝ) ≤ (s : ℝ) := by
    intro i s hpow
    have h := Real.logb_le_logb_of_le (b := 3) (by norm_num) (by positivity) hpow
    rw [Real.logb_rpow_eq_mul_logb_of_pos (by norm_num), Real.logb_pow,
      Real.logb_self_eq_one (by norm_num), mul_one] at h
    dsimp only [p]; linarith
  -- Part (3): unconditional concrete slice coverage, menu cutoff transfer, direct cap & menu cap
  have hCov : ∀ k : ℕ, 2 ^ 40 ≤ k →
      let m_k : ℕ := ⌊β * (k : ℝ)⌋₊
      let vm : ℝ := β * (k : ℝ) - (m_k : ℝ)
      let A12 : Finset ℕ :=
        @Finset.filter ℕ (fun n => ∀ i ≤ k + m_k, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ (3 : ℝ) ^ (T3OddCount i n))
          (Classical.decPred _) (Finset.Ico (2 ^ k) (2 ^ (k + 1)))
      let Slice : ℕ → ℕ → Finset ℕ := fun s sr =>
        let r_k : ℕ := ⌈(τ + ((s : ℝ) / (p * (k : ℝ)) - 1) + 3 * ε + σ) * (k : ℝ)⌉₊
        @Finset.filter ℕ (fun n => T3OddCount k n = s ∧ T3OddCount r_k n = sr)
          (Classical.decPred _) A12
      let f_k : ℕ → (Fin m_k → Bool) := fun n idx => decide (T3^[k + idx.val] n % 2 = 1)
      S_diag k ⊆ A12 ∧
      A12 ⊆ S_tail k ∪ (Finset.range (k + 1)).biUnion (fun s => (Finset.range (k + 1)).biUnion (fun sr => Slice s sr)) ∧
      (∀ s ≤ k, ∀ sr ≤ k, (s : ℝ) < (1012 / 1000 : ℝ) * p * (k : ℝ) → (Slice s sr).Nonempty →
        let d : ℝ := (s : ℝ) / (p * (k : ℝ)) - 1
        let ρ : ℝ := τ + d + 3 * ε + σ
        let r_k : ℕ := ⌈ρ * (k : ℝ)⌉₊
        let e : ℝ := (sr : ℝ) / (p * (k : ℝ)) - (r_k : ℝ) / (k : ℝ)
        let m2 : ℝ := p * (β - d - ε * (1 + β))
        (-ε ≤ d) ∧ d ≤ (12 : ℝ) / 1000 ∧ -ε ≤ e ∧ e ≤ 1 ∧
        (∀ n ∈ Slice s sr, m2 * (k : ℝ) - p * (1 - ε) * vm ≤ (T3OddCount m_k (T3^[k] n) : ℝ)) ∧
        (∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
          ((Slice s sr).card : ℝ) ≤ (2 : ℝ) ^ (binaryTiltEnt (r_k : ℝ) (sr : ℝ) x +
            binaryTiltEnt ((k : ℝ) - (r_k : ℝ)) ((s : ℝ) - (sr : ℝ)) y)) ∧
        (∀ z2 : ℝ, (1 / 2 : ℝ) ≤ z2 → z2 < 1 →
          (((Slice s sr).image f_k).card : ℝ) ≤ (2 : ℝ) ^ binaryTiltEnt (m_k : ℝ) (m2 * (k : ℝ) - p * (1 - ε) * vm) z2)) := by
    intro k hk40 m_k vm A12 Slice f_k
    have hk_pos : (0 : ℝ) < (k : ℝ) := by
      have : 0 < k := lt_of_lt_of_le (by positivity) hk40
      exact_mod_cast this
    have hk_ge1000 : (1000 : ℝ) ≤ (k : ℝ) := by
      have : 1000 ≤ k := le_trans (by decide : 1000 ≤ 2 ^ 40) hk40
      exact_mod_cast this
    have hlog_le : Real.logb 2 (1 + 1 / (3 * (2 : ℝ) ^ k)) ≤ ε :=
      thm5b_classical_shell_and_cumulative_reduction.{0, 0}.2.1 k hk40
    have hdiag_sub : S_diag k ⊆ A12 := by
      intro n hn
      simp only [S_diag, A12, Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, fun i _ =>
        (thm5b_classical_shell_and_cumulative_reduction.{0, 0}.1 k hε_pos hβ_nn hlog_le).1 n hn.1 hn.2 i⟩
    have hrk_le_k : ∀ s : ℕ, (s : ℝ) < (1012 / 1000 : ℝ) * p * (k : ℝ) →
        ⌈(τ + ((s : ℝ) / (p * (k : ℝ)) - 1) + 3 * ε + σ) * (k : ℝ)⌉₊ ≤ k := by
      intro s hs_lt
      have hd_lt : (s : ℝ) / (p * (k : ℝ)) - 1 < (12 : ℝ) / 1000 := by
        have h1 : (s : ℝ) / (p * (k : ℝ)) < (1012 : ℝ) / 1000 := by
          rw [div_lt_iff₀ (mul_pos hp_pos hk_pos)]; linarith
        linarith
      have hρ_lt : τ + ((s : ℝ) / (p * (k : ℝ)) - 1) + 3 * ε + σ ≤ (6 : ℝ) / 10 := by
        dsimp only [τ, ε]; linarith
      have hprod : (τ + ((s : ℝ) / (p * (k : ℝ)) - 1) + 3 * ε + σ) * (k : ℝ) ≤ (k : ℝ) := by
        nlinarith
      exact Nat.ceil_le.mpr hprod
    have hA12_sub : A12 ⊆ S_tail k ∪
        (Finset.range (k + 1)).biUnion (fun s => (Finset.range (k + 1)).biUnion (fun sr => Slice s sr)) := by
      intro n hn
      simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_range]
      by_cases htl : (1012 / 1000 : ℝ) * p * (k : ℝ) ≤ (T3OddCount k n : ℝ)
      · left
        simp only [S_tail, Finset.mem_filter]
        simp only [A12, Finset.mem_filter] at hn
        exact ⟨hn.1, htl⟩
      · right
        push Not at htl
        set s : ℕ := T3OddCount k n
        set r_k : ℕ := ⌈(τ + ((s : ℝ) / (p * (k : ℝ)) - 1) + 3 * ε + σ) * (k : ℝ)⌉₊
        set sr : ℕ := T3OddCount r_k n
        have hs_le : s ≤ k := hT3_le k n
        have hr_le : r_k ≤ k := hrk_le_k s htl
        have hsr_le : sr ≤ k := (hT3_le r_k n).trans hr_le
        refine ⟨s, Nat.lt_succ_of_le hs_le, sr, Nat.lt_succ_of_le hsr_le, ?_⟩
        simp only [Slice, Finset.mem_filter]
        exact ⟨hn, rfl, rfl⟩
    refine ⟨hdiag_sub, hA12_sub, ?_⟩
    intro s hs_le sr _ hs_lt ⟨n0, hn0⟩ d ρ r_k e m2
    simp only [Slice, A12, Finset.mem_filter] at hn0
    obtain ⟨⟨_, hn0_A12⟩, hs_eq, hsr_eq⟩ := hn0
    have hrk_def : ⌈(τ + ((s : ℝ) / (p * (k : ℝ)) - 1) + 3 * ε + σ) * (k : ℝ)⌉₊ = r_k := rfl
    rw [hrk_def] at hsr_eq
    have hd_lo : -ε ≤ d := by
      have h1 := hlog3_of_pow k (T3OddCount k n0) (hn0_A12 k (by omega))
      rw [hs_eq] at h1
      dsimp only [d]
      have h2 : 1 - ε ≤ (s : ℝ) / (p * (k : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hp_pos hk_pos)]; linarith
      linarith
    have hd_hi : d ≤ (12 : ℝ) / 1000 := by
      dsimp only [d]
      have h1 : (s : ℝ) / (p * (k : ℝ)) < (1012 : ℝ) / 1000 := by
        rw [div_lt_iff₀ (mul_pos hp_pos hk_pos)]; linarith
      linarith
    have hr_le_k : r_k ≤ k := hrk_le_k s hs_lt
    have he_lo : -ε ≤ e := by
      have h1 := hlog3_of_pow r_k (T3OddCount r_k n0) (hn0_A12 r_k (by omega))
      rw [hsr_eq] at h1
      have hdiv : (1 - ε) * ((r_k : ℝ) / (k : ℝ)) ≤ (sr : ℝ) / (p * (k : ℝ)) := by
        rw [le_div_iff₀ (mul_pos hp_pos hk_pos)]
        have hrw : (1 - ε) * ((r_k : ℝ) / (k : ℝ)) * (p * (k : ℝ)) = (1 - ε) * p * (r_k : ℝ) := by
          field_simp [hk_pos.ne']
        rw [hrw]; exact h1
      have hr_ratio : (r_k : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hr_le_k)
      dsimp only [e]; nlinarith
    have he_hi : e ≤ 1 := by
      have hsr_le_r : (sr : ℝ) ≤ (r_k : ℝ) := by
        rw [← hsr_eq]; exact_mod_cast hT3_le r_k n0
      have hr_ratio : (r_k : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr (by exact_mod_cast hr_le_k)
      have hdiv : (sr : ℝ) / (p * (k : ℝ)) ≤ (1 / p) * ((r_k : ℝ) / (k : ℝ)) := by
        have : (1 / p) * ((r_k : ℝ) / (k : ℝ)) = (r_k : ℝ) / (p * (k : ℝ)) := by ring
        rw [this]; exact div_le_div_of_nonneg_right hsr_le_r (by positivity)
      have hinv_p : 1 / p ≤ 2 := by rw [div_le_iff₀ hp_pos]; linarith
      have hr_nn : 0 ≤ (r_k : ℝ) / (k : ℝ) := by positivity
      dsimp only [e]; nlinarith
    have hmenu_cut : ∀ n ∈ Slice s sr,
        m2 * (k : ℝ) - p * (1 - ε) * vm ≤ (T3OddCount m_k (T3^[k] n) : ℝ) := by
      intro n hn
      simp only [Slice, A12, Finset.mem_filter] at hn
      have hkm := hlog3_of_pow (k + m_k) (T3OddCount (k + m_k) n) (hn.1.2 (k + m_k) le_rfl)
      rw [T3OddCount_add, hn.2.1, Nat.cast_add, Nat.cast_add] at hkm
      have hs_val : (s : ℝ) = p * (1 + d) * (k : ℝ) := by
        dsimp only [d]; field_simp [hp_pos.ne', hk_pos.ne']; ring
      have hm_val : (m_k : ℝ) = β * (k : ℝ) - vm := by dsimp only [vm]; ring
      rw [hs_val, hm_val] at hkm
      dsimp only [m2]
      linarith
    have hdir_uncond : ∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
        ((Slice s sr).card : ℝ) ≤ (2 : ℝ) ^ (binaryTiltEnt (r_k : ℝ) (sr : ℝ) x +
          binaryTiltEnt ((k : ℝ) - (r_k : ℝ)) ((s : ℝ) - (sr : ℝ)) y) := by
      intro x y hx0 hx1 hy0 hy1
      have hsr_le_r : sr ≤ r_k := hsr_eq ▸ hT3_le r_k n0
      have hadd_n0 : T3OddCount k n0 = T3OddCount r_k n0 + T3OddCount (k - r_k) (T3^[r_k] n0) := by
        have hk_eq : k = r_k + (k - r_k) := by omega
        conv_lhs => rw [hk_eq]
        exact T3OddCount_add r_k (k - r_k) n0
      have hsr_le_s : sr ≤ s := by rw [← hs_eq, ← hsr_eq, hadd_n0]; omega
      have hs_sub_le : s - sr ≤ k - r_k := by
        have hrem := hT3_le (k - r_k) (T3^[r_k] n0)
        rw [← hs_eq, ← hsr_eq, hadd_n0] at *
        omega
      have hW_mem : ∀ w ∈ (Slice s sr).image (T3ParityVec k),
          (Finset.univ.filter (fun j : Fin k => w j = true)).card = s ∧
          (Finset.univ.filter (fun j : Fin k => j.val < r_k ∧ w j = true)).card = sr := by
        intro w hw
        obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hw
        simp only [Slice, A12, Finset.mem_filter] at hn
        rw [hrk_def] at hn
        refine ⟨(T3OddCount_eq_parity_weight k n).symm.trans hn.2.1, ?_⟩
        rw [← hn.2.2]
        unfold T3OddCount T3ParityVec
        refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj.1, hj.2⟩
        · intro j1 _ j2 _ h; exact Fin.ext h
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_range] at ht
          exact ⟨⟨t, Nat.lt_of_lt_of_le ht.1 hr_le_k⟩,
            by simp [ht.1, ht.2], rfl⟩
      have hcard_eq : ((Slice s sr).image (T3ParityVec k)).card = (Slice s sr).card :=
        Finset.card_image_of_injOn fun n1 hn1 n2 hn2 h => by
          rw [Finset.mem_coe] at hn1 hn2
          simp only [Slice, A12, Finset.mem_filter] at hn1 hn2
          exact T3_parity_injOn_Ico k (Finset.mem_coe.mpr hn1.1.1) (Finset.mem_coe.mpr hn2.1.1) h
      have hbd := bool_two_window_card_le k r_k hr_le_k s sr hsr_le_r hsr_le_s hs_sub_le
        hx0 hx1 hy0 hy1 ((Slice s sr).image (T3ParityVec k)) hW_mem
      rwa [hcard_eq] at hbd
    have hmenu_uncond : ∀ z2 : ℝ, (1 / 2 : ℝ) ≤ z2 → z2 < 1 →
        (((Slice s sr).image f_k).card : ℝ) ≤
          (2 : ℝ) ^ binaryTiltEnt (m_k : ℝ) (m2 * (k : ℝ) - p * (1 - ε) * vm) z2 := by
      intro z2 hz2_ge hz2_lt1
      refine bool_vec_heavy_card_le m_k hz2_ge hz2_lt1 ((Slice s sr).image f_k) ?_
      intro w hw
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hw
      have hwt : (Finset.univ.filter (fun j : Fin m_k => f_k n j = true)).card =
          T3OddCount m_k (T3^[k] n) := by
        rw [T3OddCount_eq_parity_weight m_k (T3^[k] n)]
        refine Finset.card_bij (fun j _ => j) ?_ (fun _ _ _ _ h => h) ?_
        · intro j hj
          rw [Finset.mem_filter] at hj ⊢
          refine ⟨Finset.mem_univ j, ?_⟩
          dsimp only [f_k, T3ParityVec] at hj ⊢
          have h2 := hj.2
          rwa [Nat.add_comm k j.val, Function.iterate_add_apply] at h2
        · intro j hj
          rw [Finset.mem_filter] at hj
          refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, rfl⟩
          dsimp only [f_k, T3ParityVec] at hj ⊢
          rw [Nat.add_comm k j.val, Function.iterate_add_apply]
          exact hj.2
      rw [hwt]
      exact hmenu_cut n hn
    exact ⟨hd_lo, hd_hi, he_lo, he_hi, hmenu_cut, hdir_uncond, hmenu_uncond⟩
  -- Part (4): Conditional good-shell and cumulative diagonal bound from certified 14-bit cover + companion Paper 1 (unrefereed Zenodo preprint doi:10.5281/zenodo.24758733, Sec. 3) collision bound
  refine ⟨htail, hBadShell, hCov, ?_⟩
  intro ι Rects d0 d1 e0 e1 p0 p1 χ_r mx_r my_r mw1_r mw0_r mq_r mz2_r Ks
    hRect_valid hRect_cover hRect_8corners hPaper1_coll
  have hGood : ∀ k : ℕ, 2 ^ 40 ≤ k →
      (∀ Ki ∈ Ks, k < Ki ∨ (150801 / 49597 : ℝ) * (Ki : ℝ) < (k : ℝ)) →
      ((S_diag k).card : ℝ) ≤ (2 : ℝ) ^ (a * (k : ℝ)) := by
    intro k hk40 hgood_k
    have hk_ge1 : 1 ≤ k := le_trans (by decide : 1 ≤ 2 ^ 40) hk40
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    let m_k : ℕ := ⌊β * (k : ℝ)⌋₊
    let vm : ℝ := β * (k : ℝ) - (m_k : ℝ)
    have hvm0 : 0 ≤ vm := sub_nonneg.mpr (Nat.floor_le (by positivity))
    have hvm1 : vm < 1 := by dsimp only [vm]; linarith [Nat.lt_floor_add_one (β * (k : ℝ))]
    let A12 : Finset ℕ :=
      @Finset.filter ℕ (fun n => ∀ i ≤ k + m_k, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ (3 : ℝ) ^ (T3OddCount i n))
        (Classical.decPred _) (Finset.Ico (2 ^ k) (2 ^ (k + 1)))
    let Slice : ℕ → ℕ → Finset ℕ := fun s sr =>
      let r_k : ℕ := ⌈(τ + ((s : ℝ) / (p * (k : ℝ)) - 1) + 3 * ε + σ) * (k : ℝ)⌉₊
      @Finset.filter ℕ (fun n => T3OddCount k n = s ∧ T3OddCount r_k n = sr)
        (Classical.decPred _) A12
    let SliceTrunc : ℕ → ℕ → Finset ℕ := fun s sr =>
      if (s : ℝ) < (1012 / 1000 : ℝ) * p * (k : ℝ) then Slice s sr else ∅
    obtain ⟨hdiag_sub, hA12_sub, hslice_props⟩ := hCov k hk40
    have hS_sub : S_diag k ⊆ S_tail k ∪
        (Finset.range (k + 1)).biUnion (fun s => (Finset.range (k + 1)).biUnion (fun sr => SliceTrunc s sr)) := by
      intro n hn
      have hnA := hdiag_sub hn
      by_cases htl : (1012 / 1000 : ℝ) * p * (k : ℝ) ≤ (T3OddCount k n : ℝ)
      · apply Finset.mem_union_left
        simp only [S_tail, Finset.mem_filter]
        simp only [Finset.mem_filter] at hnA
        exact ⟨hnA.1, htl⟩
      · push Not at htl
        have hmem := hA12_sub hnA
        rcases Finset.mem_union.mp hmem with h1 | h2
        · exact Finset.mem_union_left _ h1
        · apply Finset.mem_union_right
          simp only [Finset.mem_biUnion, Finset.mem_range] at h2 ⊢
          obtain ⟨s, hs, sr, hsr, hns⟩ := h2
          have hs_eq : T3OddCount k n = s := by
            simp only [Finset.mem_filter] at hns; exact hns.2.1
          have hs_lt : (s : ℝ) < (1012 / 1000 : ℝ) * p * (k : ℝ) := hs_eq ▸ htl
          refine ⟨s, hs, sr, hsr, ?_⟩
          dsimp only [SliceTrunc]; simp only [hs_lt, ↓reduceIte]; exact hns
    have hSliceTrunc_bd : ∀ s ≤ k, ∀ sr ≤ k,
        ((SliceTrunc s sr).card : ℝ) ≤ (2 : ℝ) ^ (64 : ℕ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (V * (k : ℝ)) := by
      intro s hs_le sr hsr_le
      dsimp only [SliceTrunc]
      by_cases hs_lt : (s : ℝ) < (1012 / 1000 : ℝ) * p * (k : ℝ)
      · simp only [hs_lt, ↓reduceIte]
        by_cases hne : (Slice s sr).Nonempty
        · obtain ⟨hd_lo, hd_hi, he_lo, he_hi, _, hdir_uncond, hmenu_uncond⟩ :=
            hslice_props s hs_le sr hsr_le hs_lt hne
          set d : ℝ := (s : ℝ) / (p * (k : ℝ)) - 1
          set ρ : ℝ := τ + d + 3 * ε + σ
          set r_k : ℕ := ⌈ρ * (k : ℝ)⌉₊
          set e : ℝ := (sr : ℝ) / (p * (k : ℝ)) - (r_k : ℝ) / (k : ℝ)
          set ℓ : ℝ := 1 - ρ
          set A : ℝ := p * (ρ + e)
          set J : ℝ := p * (1 + d) - A
          set m2 : ℝ := p * (β - d - ε * (1 + β))
          set u : ℝ := (r_k : ℝ) - ρ * (k : ℝ)
          set L_k : ℝ := (k : ℝ) - (r_k : ℝ)
          set j_k : ℝ := (s : ℝ) - (sr : ℝ)
          have hd_lo' : -ε ≤ d := hd_lo
          have hd_hi' : d ≤ (12 : ℝ) / 1000 := hd_hi
          have he_lo' : -ε ≤ e := he_lo
          have he_hi' : e ≤ 1 := he_hi
          have hρ_pos : 0 < ρ := by dsimp only [ρ, τ, ε] at hd_lo' ⊢; linarith
          have hu0 : 0 ≤ u := sub_nonneg.mpr (Nat.le_ceil _)
          have hu1 : u < 1 := by
            have h := Nat.ceil_lt_add_one (mul_nonneg hρ_pos.le hk_pos.le)
            dsimp only [u, r_k]; linarith
          -- Exact identities `r_k = ρ k + u`, `sr = A k + p u`, `L_k = ℓ k - u`, `j_k = J k - p u`
          have hrk_eq : (r_k : ℝ) = ρ * (k : ℝ) + u := by dsimp only [u]; ring
          have hsr_eq : (sr : ℝ) = A * (k : ℝ) + p * u := by
            dsimp only [A, e, u]; field_simp [hp_pos.ne', hk_pos.ne']; ring
          have hLk_eq : L_k = ℓ * (k : ℝ) - u := by dsimp only [L_k, ℓ, u]; ring
          have hjk_eq : j_k = J * (k : ℝ) - p * u := by
            dsimp only [j_k, J, d, A, e, u]; field_simp [hp_pos.ne', hk_pos.ne']; ring
          have hjk_le : j_k ≤ J * (k : ℝ) := by nlinarith [hp_pos, hu0]
          have hLmj_le : L_k - j_k ≤ (ℓ - J) * (k : ℝ) := by
            rw [hLk_eq, hjk_eq]; nlinarith [hp_lt1, hu0]
          -- Find a certified rectangle `idx ∈ Rects` covering `(d, e, p)`
          obtain ⟨idx, hidx_mem, hd0_le, hd1_le, he0_le, he1_le, hp0_le, hp1_le⟩ :=
            hRect_cover d e p hd_lo' hd_hi' he_lo' he_hi' hp_lo hp_hi
          obtain ⟨hmx1, hmx2, hmy1, hmy2, hmw1_1, hmw1_2, hmw0_1, hmw0_2, hmq1, hmq2,
              hmz2_1, hmz2_2, hχ0, hχ1⟩ := hRect_valid idx hidx_mem
          set x : ℝ := (mx_r idx : ℝ) / (2 ^ 14 : ℝ)
          set y : ℝ := (my_r idx : ℝ) / (2 ^ 14 : ℝ)
          set w1 : ℝ := (mw1_r idx : ℝ) / (2 ^ 14 : ℝ)
          set w0 : ℝ := (mw0_r idx : ℝ) / (2 ^ 14 : ℝ)
          set q : ℝ := (mq_r idx : ℝ) / (2 ^ 14 : ℝ)
          set z2 : ℝ := (mz2_r idx : ℝ) / (2 ^ 14 : ℝ)
          set χ : ℝ := χ_r idx
          set t : ℝ := χ * ℓ / 2
          have hx0 : 0 < x := by
            have : (1 : ℝ) ≤ (mx_r idx : ℝ) := by exact_mod_cast hmx1
            dsimp only [x]; positivity
          have hx1 : x < 1 := by
            have : (mx_r idx : ℝ) < (2 ^ 14 : ℝ) := by exact_mod_cast hmx2
            dsimp only [x]; rw [div_lt_one (by norm_num)]; linarith
          have hy0 : 0 < y := by
            have : (1 : ℝ) ≤ (my_r idx : ℝ) := by exact_mod_cast hmy1
            dsimp only [y]; positivity
          have hy1 : y < 1 := by
            have : (my_r idx : ℝ) < (2 ^ 14 : ℝ) := by exact_mod_cast hmy2
            dsimp only [y]; rw [div_lt_one (by norm_num)]; linarith
          have hq0 : 0 < q := by
            have : (1 : ℝ) ≤ (mq_r idx : ℝ) := by exact_mod_cast hmq1
            dsimp only [q]; positivity
          have hq1 : q < 1 := by
            have : (mq_r idx : ℝ) < (2 ^ 14 : ℝ) := by exact_mod_cast hmq2
            dsimp only [q]; rw [div_lt_one (by norm_num)]; linarith
          have hz2_ge : (1 / 2 : ℝ) ≤ z2 := by
            have : (2 ^ 13 : ℝ) ≤ (mz2_r idx : ℝ) := by exact_mod_cast hmz2_1
            dsimp only [z2]; rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; linarith
          have hz2_lt1 : z2 < 1 := by
            have : (mz2_r idx : ℝ) < (2 ^ 14 : ℝ) := by exact_mod_cast hmz2_2
            dsimp only [z2]; rw [div_lt_one (by norm_num)]; linarith
          -- Define the four continuous slice exponents at `(d, e, p)`
          let U_fn : ℝ → ℝ → ℝ → ℝ := fun d' e' p' =>
            let ρ' := τ + d' + 3 * ε + σ
            let ℓ' := 1 - ρ'
            let A' := p' * (ρ' + e')
            let J' := p' * (1 + d') - A'
            binaryTiltEnt ρ' A' x + binaryTiltEnt ℓ' J' y
          let N0_fn : ℝ → ℝ → ℝ → ℝ := fun d' e' p' =>
            let ρ' := τ + d' + 3 * ε + σ
            let ℓ' := 1 - ρ'
            let A' := p' * (ρ' + e')
            let J' := p' * (1 + d') - A'
            let t' := χ * ℓ' / 2
            U_fn d' e' p' + binaryTiltEnt J' t' w1 + binaryTiltEnt (ℓ' - J') t' w0 + ε
          let N1_fn : ℝ → ℝ → ℝ → ℝ := fun d' e' p' =>
            let ρ' := τ + d' + 3 * ε + σ
            let ℓ' := 1 - ρ'
            let A' := p' * (ρ' + e')
            let J' := p' * (1 + d') - A'
            let t' := χ * ℓ' / 2
            U_fn d' e' p' + binaryTiltEnt J' t' w1 + binaryTiltEnt (ℓ' - J') t' w0 + (ρ' + e' - β) + ε
          let F_fn : ℝ → ℝ → ℝ → ℝ := fun d' e' p' =>
            let ρ' := τ + d' + 3 * ε + σ
            let ℓ' := 1 - ρ'
            let A' := p' * (ρ' + e')
            let J' := p' * (1 + d') - A'
            let t' := χ * ℓ' / 2
            2 * binaryTiltEnt ρ' A' x + 2 * t' + binaryTiltEnt (ℓ' - 2 * t') (J' - t') q
          let M2_fn : ℝ → ℝ → ℝ → ℝ := fun d' _e' p' =>
            binaryTiltEnt β (p' * (β - d' - ε * (1 + β))) z2
          -- Apply 3D coordinatewise convexity (`8-corner` reduction) to deduce `min U (max (N+M2)/2 (F+M2)/2) ≤ V`
          have hminV : min (U_fn d e p) (max ((max (N0_fn d e p) (N1_fn d e p) + M2_fn d e p) / 2)
              ((F_fn d e p + M2_fn d e p) / 2)) ≤ V := by
            have h8 := hRect_8corners idx hidx_mem
            dsimp only at h8
            rcases h8 with h8U | h8NF
            · apply le_trans (min_le_left _ _)
              exact coord_multiaffine_le_eight_corners U_fn
                (fun e' p' => ⟨U_fn 0 e' p', U_fn 1 e' p' - U_fn 0 e' p', fun d' => by dsimp only [U_fn]; unfold binaryTiltEnt; ring⟩)
                (fun d' p' => ⟨U_fn d' 0 p', U_fn d' 1 p' - U_fn d' 0 p', fun e' => by dsimp only [U_fn]; unfold binaryTiltEnt; ring⟩)
                (fun d' e' => ⟨U_fn d' e' 0, U_fn d' e' 1 - U_fn d' e' 0, fun p' => by dsimp only [U_fn]; unfold binaryTiltEnt; ring⟩)
                ⟨hd0_le, hd1_le⟩ ⟨he0_le, he1_le⟩ ⟨hp0_le, hp1_le⟩ h8U
            · apply le_trans (min_le_right _ _)
              refine max_le ?_ ?_
              · rw [max_add_div_two]
                let G0 : ℝ → ℝ → ℝ → ℝ := fun d' e' p' => (N0_fn d' e' p' + M2_fn d' e' p') / 2
                let G1 : ℝ → ℝ → ℝ → ℝ := fun d' e' p' => (N1_fn d' e' p' + M2_fn d' e' p') / 2
                refine coord_max_multiaffine_le_eight_corners G0 G1
                  (fun e' p' => ⟨G0 0 e' p', G0 1 e' p' - G0 0 e' p', fun d' => by dsimp only [G0, N0_fn, U_fn, M2_fn]; unfold binaryTiltEnt; ring⟩)
                  (fun d' p' => ⟨G0 d' 0 p', G0 d' 1 p' - G0 d' 0 p', fun e' => by dsimp only [G0, N0_fn, U_fn, M2_fn]; unfold binaryTiltEnt; ring⟩)
                  (fun d' e' => ⟨G0 d' e' 0, G0 d' e' 1 - G0 d' e' 0, fun p' => by dsimp only [G0, N0_fn, U_fn, M2_fn]; unfold binaryTiltEnt; ring⟩)
                  (fun e' p' => ⟨G1 0 e' p', G1 1 e' p' - G1 0 e' p', fun d' => by dsimp only [G1, N1_fn, U_fn, M2_fn]; unfold binaryTiltEnt; ring⟩)
                  (fun d' p' => ⟨G1 d' 0 p', G1 d' 1 p' - G1 d' 0 p', fun e' => by dsimp only [G1, N1_fn, U_fn, M2_fn]; unfold binaryTiltEnt; ring⟩)
                  (fun d' e' => ⟨G1 d' e' 0, G1 d' e' 1 - G1 d' e' 0, fun p' => by dsimp only [G1, N1_fn, U_fn, M2_fn]; unfold binaryTiltEnt; ring⟩)
                  ⟨hd0_le, hd1_le⟩ ⟨he0_le, he1_le⟩ ⟨hp0_le, hp1_le⟩ ?_
                intro bd be bp
                have h := (h8NF bd be bp).1
                set dc := if bd then d1 idx else d0 idx
                set ec := if be then e1 idx else e0 idx
                set pc := if bp then p1 idx else p0 idx
                dsimp only [G0, G1]
                rw [← max_add_div_two]
                have hmax_N : max (N0_fn dc ec pc) (N1_fn dc ec pc) =
                    U_fn dc ec pc + binaryTiltEnt (pc * (1 + dc) - pc * (τ + dc + 3 * ε + σ + ec)) (χ * (1 - (τ + dc + 3 * ε + σ)) / 2) w1 +
                    binaryTiltEnt (1 - (τ + dc + 3 * ε + σ) - (pc * (1 + dc) - pc * (τ + dc + 3 * ε + σ + ec))) (χ * (1 - (τ + dc + 3 * ε + σ)) / 2) w0 +
                    max 0 (τ + dc + 3 * ε + σ + ec - β) + ε := by
                  set base : ℝ := U_fn dc ec pc +
                    binaryTiltEnt (pc * (1 + dc) - pc * (τ + dc + 3 * ε + σ + ec)) (χ * (1 - (τ + dc + 3 * ε + σ)) / 2) w1 +
                    binaryTiltEnt (1 - (τ + dc + 3 * ε + σ) - (pc * (1 + dc) - pc * (τ + dc + 3 * ε + σ + ec))) (χ * (1 - (τ + dc + 3 * ε + σ)) / 2) w0
                  change max (base + ε) (base + (τ + dc + 3 * ε + σ + ec - β) + ε) =
                    base + max 0 (τ + dc + 3 * ε + σ + ec - β) + ε
                  by_cases hge : 0 ≤ τ + dc + 3 * ε + σ + ec - β
                  · rw [max_eq_right hge, max_eq_right (by linarith)]
                  · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
                rw [hmax_N]; exact h
              · let GF : ℝ → ℝ → ℝ → ℝ := fun d' e' p' => (F_fn d' e' p' + M2_fn d' e' p') / 2
                exact coord_multiaffine_le_eight_corners GF
                  (fun e' p' => ⟨GF 0 e' p', GF 1 e' p' - GF 0 e' p', fun d' => by dsimp only [GF, F_fn, M2_fn]; unfold binaryTiltEnt; ring⟩)
                  (fun d' p' => ⟨GF d' 0 p', GF d' 1 p' - GF d' 0 p', fun e' => by dsimp only [GF, F_fn, M2_fn]; unfold binaryTiltEnt; ring⟩)
                  (fun d' e' => ⟨GF d' e' 0, GF d' e' 1 - GF d' e' 0, fun p' => by dsimp only [GF, F_fn, M2_fn]; unfold binaryTiltEnt; ring⟩)
                  ⟨hd0_le, hd1_le⟩ ⟨he0_le, he1_le⟩ ⟨hp0_le, hp1_le⟩
                  fun bd be bp => (h8NF bd be bp).2
          -- Apply all five 14-bit rounding shifts from `thm5b_classical_shell_and_cumulative_reduction.2.2.1`
          obtain ⟨hsh_a, hsh_b, hsh_c, hsh_d, hsh_e, hsh_f⟩ :=
            thm5b_classical_shell_and_cumulative_reduction.{0, 0}.2.2.1 k hk_ge1
              hmx1 hmx2 hmy1 hmy2 hmw1_1 hmw1_2 hmw0_1 hmw0_2 hmq1 hmq2 hmz2_1 hmz2_2
              (ρ := ρ) (A := A) (t := t) (β := β)
              hu0 hu1 hvm0 hvm1 hp_pos hp_lt1 hε_pos hε_lt1 hχ0 hχ1 hjk_le hLmj_le
              (le_refl (m2 * (k : ℝ) - p * (1 - ε) * vm))
          change binaryTiltEnt (ρ * (k : ℝ) + u) (A * (k : ℝ) + p * u) x ≤
            binaryTiltEnt ρ A x * (k : ℝ) + 14 at hsh_a
          change binaryTiltEnt (ℓ * (k : ℝ) - u) (J * (k : ℝ) - p * u) y ≤
            binaryTiltEnt ℓ J y * (k : ℝ) at hsh_b
          change binaryTiltEnt j_k (t * (k : ℝ)) w1 ≤ binaryTiltEnt J t w1 * (k : ℝ) at hsh_c
          change binaryTiltEnt (L_k - j_k) (t * (k : ℝ)) w0 ≤
            binaryTiltEnt (ℓ - J) t w0 * (k : ℝ) at hsh_d
          change (2 * Real.sqrt (q * (1 - q))) ^ (χ * (ℓ * (k : ℝ) - u)) ≤
            (2 * Real.sqrt (q * (1 - q))) ^ (χ * ℓ * (k : ℝ)) * (2 : ℝ) ^ (7 : ℝ) at hsh_e
          change binaryTiltEnt (β * (k : ℝ) - vm) (m2 * (k : ℝ) - p * (1 - ε) * vm) z2 ≤
            binaryTiltEnt β m2 z2 * (k : ℝ) at hsh_f
          have hsh_bq : binaryTiltEnt (ℓ * (k : ℝ) - u) (J * (k : ℝ) - p * u) q ≤
              binaryTiltEnt ℓ J q * (k : ℝ) :=
            (thm5b_classical_shell_and_cumulative_reduction.{0, 0}.2.2.1 k hk_ge1
              hmx1 hmx2 hmq1 hmq2 hmw1_1 hmw1_2 hmw0_1 hmw0_2 hmq1 hmq2 hmz2_1 hmz2_2
              (ρ := ρ) (A := A) (t := t) (β := β)
              hu0 hu1 hvm0 hvm1 hp_pos hp_lt1 hε_pos hε_lt1 hχ0 hχ1 hjk_le hLmj_le
              (le_refl (m2 * (k : ℝ) - p * (1 - ε) * vm))).2.1
          let f_k : ℕ → (Fin m_k → Bool) := fun n idx_m => decide (T3^[k + idx_m.val] n % 2 = 1)
          -- Shift unconditional direct cap -> `≤ 2^{U k + 56}`
          have hdir_sh : ((Slice s sr).card : ℝ) ≤ (2 : ℝ) ^ (U_fn d e p * (k : ℝ) + 56) := by
            refine (hdir_uncond x y hx0 hx1 hy0 hy1).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
            change binaryTiltEnt (r_k : ℝ) (sr : ℝ) x + binaryTiltEnt L_k j_k y ≤
              (binaryTiltEnt ρ A x + binaryTiltEnt ℓ J y) * (k : ℝ) + 56
            rw [hrk_eq, hsr_eq, hLk_eq, hjk_eq]
            linarith [hsh_a, hsh_b]
          -- Shift unconditional menu image cap -> `≤ 2^{M2 k + 28}`
          have hmenu_sh : (((Slice s sr).image f_k).card : ℝ) ≤ (2 : ℝ) ^ (M2_fn d e p * (k : ℝ) + 28) := by
            refine (hmenu_uncond z2 hz2_ge hz2_lt1).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
            have hmk_eq : (m_k : ℝ) = β * (k : ℝ) - vm := by dsimp only [vm]; ring
            change binaryTiltEnt (m_k : ℝ) (m2 * (k : ℝ) - p * (1 - ε) * vm) z2 ≤
              binaryTiltEnt β m2 z2 * (k : ℝ) + 28
            rw [hmk_eq]
            linarith [hsh_f]
          -- Shift companion Paper 1 (unrefereed Zenodo preprint doi:10.5281/zenodo.24758733, Sec. 3) collision cap (`C_close + C_far`) -> `≤ 13 (k+1)^2 2^{N k + 84} + 2^{F k + 98}`
          have hsep_coll := hPaper1_coll k hk40 hgood_k s sr hs_le hsr_le hs_lt idx hidx_mem
            hd0_le hd1_le he0_le he1_le hp0_le hp1_le
          have hcoll_sh : (collisionCount (Slice s sr) f_k : ℝ) ≤
              13 * ((k + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (max (N0_fn d e p) (N1_fn d e p) * (k : ℝ) + 84) +
              (2 : ℝ) ^ (F_fn d e p * (k : ℝ) + 98) := by
            refine hsep_coll.trans (add_le_add ?_ ?_)
            · refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_) (by positivity)
              have hN_eq : max (N0_fn d e p) (N1_fn d e p) =
                  binaryTiltEnt ρ A x + binaryTiltEnt ℓ J y + binaryTiltEnt J t w1 +
                  binaryTiltEnt (ℓ - J) t w0 + max 0 (ρ + e - β) + ε := by
                set base : ℝ := binaryTiltEnt ρ A x + binaryTiltEnt ℓ J y +
                  binaryTiltEnt J t w1 + binaryTiltEnt (ℓ - J) t w0
                change max (base + ε) (base + (ρ + e - β) + ε) = base + max 0 (ρ + e - β) + ε
                by_cases hge : 0 ≤ ρ + e - β
                · rw [max_eq_right hge, max_eq_right (by linarith)]
                · rw [max_eq_left (by linarith), max_eq_left (by linarith)]; ring
              rw [hN_eq]
              change binaryTiltEnt (r_k : ℝ) (sr : ℝ) x + binaryTiltEnt L_k j_k y +
                  binaryTiltEnt j_k (t * (k : ℝ)) w1 + binaryTiltEnt (L_k - j_k) (t * (k : ℝ)) w0 +
                  (max 0 (ρ + e - β) + ε) * (k : ℝ) + 70 ≤ _
              have h1 : binaryTiltEnt (r_k : ℝ) (sr : ℝ) x ≤ binaryTiltEnt ρ A x * (k : ℝ) + 14 := by
                rw [hrk_eq, hsr_eq]; exact hsh_a
              have h2 : binaryTiltEnt L_k j_k y ≤ binaryTiltEnt ℓ J y * (k : ℝ) := by
                rw [hLk_eq, hjk_eq]; exact hsh_b
              linarith [h1, h2, hsh_c, hsh_d]
            · change (2 : ℝ) ^ (2 * binaryTiltEnt (r_k : ℝ) (sr : ℝ) x + binaryTiltEnt L_k j_k q + 63) *
                  (2 * Real.sqrt (q * (1 - q))) ^ (χ * L_k) ≤ _
              have hlam_pos : 0 < 2 * Real.sqrt (q * (1 - q)) := by
                have : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
                positivity
              have hlam_eq : (2 * Real.sqrt (q * (1 - q))) ^ (χ * ℓ * (k : ℝ)) =
                  (2 : ℝ) ^ ((χ * ℓ * Real.logb 2 (2 * Real.sqrt (q * (1 - q)))) * (k : ℝ)) := by
                conv_lhs =>
                  rw [← Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hlam_pos]
                rw [← Real.rpow_mul (by norm_num)]
                congr 1; ring
              have hstep1 : (2 : ℝ) ^ (2 * binaryTiltEnt (r_k : ℝ) (sr : ℝ) x + binaryTiltEnt L_k j_k q + 63) *
                    (2 * Real.sqrt (q * (1 - q))) ^ (χ * L_k) ≤
                  (2 : ℝ) ^ ((2 * binaryTiltEnt ρ A x + binaryTiltEnt ℓ J q) * (k : ℝ) + 91) *
                    ((2 * Real.sqrt (q * (1 - q))) ^ (χ * ℓ * (k : ℝ)) * (2 : ℝ) ^ (7 : ℝ)) := by
                refine mul_le_mul ?_ ?_ (by positivity) (by positivity)
                · apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
                  rw [hrk_eq, hsr_eq, hLk_eq, hjk_eq]; linarith [hsh_a, hsh_bq]
                · rw [hLk_eq]; exact hsh_e
              refine hstep1.trans_eq ?_
              rw [hlam_eq, ← mul_assoc, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
              congr 1
              have hid := distant_tilt_identity hq0 hq1 ℓ J χ
              have hidk := congrArg (· * (k : ℝ)) hid
              change (2 * binaryTiltEnt ρ A x + binaryTiltEnt ℓ J q) * (k : ℝ) + 91 +
                  χ * ℓ * Real.logb 2 (2 * Real.sqrt (q * (1 - q))) * (k : ℝ) + 7 =
                (2 * binaryTiltEnt ρ A x + 2 * t + binaryTiltEnt (ℓ - 2 * t) (J - t) q) * (k : ℝ) + 98
              dsimp only [t] at hidk ⊢
              linarith
          -- Combine via Part 4 (Cauchy–Schwarz)
          exact thm5b_classical_shell_and_cumulative_reduction.{0, 0}.2.2.2.1 (Slice s sr) f_k k
            hminV hdir_sh hmenu_sh hcoll_sh
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; positivity
      · simp only [hs_lt, ↓reduceIte, Finset.card_empty, Nat.cast_zero]; positivity
    -- Combine via Part 5 (slice union + high-product tail + `k ≥ 2^{40}` prefactor absorption)
    exact (thm5b_classical_shell_and_cumulative_reduction.{0, 0}.2.2.2.2.1 k (S_diag k) (S_tail k) SliceTrunc
      hV_tail hS_sub (htail k) hSliceTrunc_bd).2 hk40 ha_V
  -- Direct instantiation `S(k) = (S_diag k).card` in Part 6 -> `N_{T_3}(X) < 5 X^a`
  refine ⟨hGood, ?_⟩
  intro X hX2K hKs
  have hX_pos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX2K
  have hStriv : ∀ k : ℕ, (S_diag k).card ≤ 2 ^ k := fun k => by
    refine (Finset.card_le_card fun _ hx => by simp only [S_diag, Finset.mem_filter] at hx; exact hx.1).trans_eq ?_
    rw [Nat.card_Ico, pow_succ']; omega
  have hsum_lt := thm5b_classical_shell_and_cumulative_reduction.{0, 0}.2.2.2.2.2 (2 ^ 40) (by decide)
    ha78 ha944 ha_b1w le_rfl (fun k => (S_diag k).card) Ks hStriv hBadShell hGood X hX2K hKs
  -- Dyadic partition: `{1 ≤ n ≤ ⌊X⌋₊ : diagonal} ⊆ ⋃_{k ≤ Nat.log 2 ⌊X⌋₊} S_diag k`
  have hpart : @Finset.filter ℕ (fun n => ∀ j : ℕ, 1 ≤ j → n ≤ T3^[j] n) (Classical.decPred _)
        (Finset.Icc 1 ⌊X⌋₊) ⊆
      (Finset.range (Nat.log 2 ⌊X⌋₊ + 1)).biUnion S_diag := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range, S_diag] at hn ⊢
    let k : ℕ := Nat.log 2 n
    have hk_le : k ≤ Nat.log 2 ⌊X⌋₊ := Nat.log_mono_right hn.1.2
    refine ⟨k, Nat.lt_succ_of_le hk_le, ?_, hn.2⟩
    rw [Finset.mem_Ico]
    exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) n⟩
  have hcard_le : ((@Finset.filter ℕ (fun n => ∀ j : ℕ, 1 ≤ j → n ≤ T3^[j] n) (Classical.decPred _)
        (Finset.Icc 1 ⌊X⌋₊)).card : ℝ) ≤
      ∑ k ∈ Finset.range (Nat.log 2 ⌊X⌋₊ + 1), ((S_diag k).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hpart).trans Finset.card_biUnion_le
  exact lt_of_le_of_lt hcard_le hsum_lt

end CollatzBarriers

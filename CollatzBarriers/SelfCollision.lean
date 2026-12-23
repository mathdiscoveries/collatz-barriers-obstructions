/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers.Defs
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Cauchy–Schwarz Self-Collision `√N_1` Ceiling & Higher-Moment Hölder Barrier

This module formalizes the two structural collision-method barriers across classical Collatz,
decimal Ouroboros, and avoid-five (`papers/ouroboros/research/avoid-five-two-window/README.md`
Remark 1 and `papers/ouroboros/research/pointwise-witnesses/symbolic-window-entropy.md`):

1. **Diagonal Self-Collision Lower Bound (`self_collision_lower_bound`):**
   For ANY finite set `A` of first-window survivors (`N_1 = |A|`) and ANY second-window residue
   map `f : α → β`, the ordered collision count
   `C_2 = ∑_{s ∈ image f A} |fiber_A(s)|^2` satisfies `N_1 ≤ C_2` (because every surviving start
   collides with itself!).
2. **Cauchy–Schwarz Two-Window Upper Bound (`cauchy_schwarz_two_window_bound`):**
   `N_1^2 ≤ |image f A| · C_2` (exact finite-set Cauchy–Schwarz).
3. **Inherent `√N_1` Ceiling (`cauchy_schwarz_sqrt_floor` & `cauchy_schwarz_exponent_half_floor`):**
   Because `C_2 ≥ N_1`, for EVERY nonempty menu (`|S| ≥ 1`) the Cauchy–Schwarz upper bound
   `√(|S| · C_2)` satisfies `√N_1 ≤ √(|S| · N_1) ≤ √(|S| · C_2)`.
   In exponential scale (`N_1 = 2^{σ k}`, `σ > 0`) the Cauchy–Schwarz upper bound is at least
   `2^{(σ / 2) k}`, so it cannot give exponent `0`; this does not bound the survivor count itself.
4. **Higher-Moment Hölder Non-Improvement Barrier (`holder_trivial_moment_no_improvement`):**
   If a higher fiber moment `C_q = ∑ a_y^q` (`q > 2`) is bounded solely via `C_q ≤ M^{q - 2} C_2`
   (where `M = max a_y`), then the resulting Hölder bound `(s^{q - 1} M^{q - 2} C_2)^{1/q}` equals
   `(√(s C_2))^{2/q} · (s M)^{1 - 2/q}` — a weighted geometric mean of `√(s C_2)` and `s M` —
   and therefore is ALWAYS `≥ min(√(s C_2), s M)`!
5. **Scalar Arithmetic Contrast Check (`third_moment_genuine_improvement_witness`):**
   Checks the exact scalar moment and Hölder inequalities for the histogram parameters
   corresponding to one fiber of size `8` and `511` fibers of size `1`
   (`C_2 = 8^2 + 511 · 1^2 = 575`, `C_3 = 8^3 + 511 · 1^3 = 1023`, `s = 8`, `M = 8`):
   `(s^2 C_3)^{1/3} < s M < √(s C_2)` (`40.30... < 64 < 67.82...`), showing numerically that a
   genuine third-moment bound can beat `min(√(s C_2), s M)` even though the trivial `M^{q-2} C_2`
   lifting cannot (without constructing a concrete finite set/map in Lean).

Generated and checked by AI systems.
-/

@[expose] public section

namespace CollatzBarriers

/-! ## 1. Fiber Decomposition, Diagonal Floor, and Cauchy–Schwarz `√N_1` Ceiling -/

/-- Sum of fiber cardinalities equals `|A|`. -/
theorem sum_fiber_card_eq_card {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) :
    ∑ s ∈ A.image f, (fiberOf A f s).card = A.card := by
  simpa [fiberOf] using (Finset.card_eq_sum_card_image f A).symm

/-- **Diagonal Self-Collision Lower Bound (`N_1 ≤ C_2`):**
Because every `x ∈ A` collides with itself (`(fiber s).card ≤ (fiber s).card ^ 2`),
the ordered collision count ALWAYS satisfies `|A| ≤ C_2(A, f)`. -/
theorem self_collision_lower_bound {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) :
    A.card ≤ collisionCount A f := by
  rw [← sum_fiber_card_eq_card A f]
  unfold collisionCount
  apply Finset.sum_le_sum
  intro s _
  have h := Nat.le_mul_self (fiberOf A f s).card
  rwa [← sq] at h

/-- **Exact Finite-Set Cauchy–Schwarz Two-Window Inequality (`|A|^2 ≤ |S| · C_2`):**
For any finite survivor set `A` and any residue map `f : α → β`,
`(|A|)^2 ≤ |(A.image f)| · C_2(A, f)`. -/
theorem cauchy_schwarz_two_window_bound {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) :
    A.card ^ 2 ≤ (A.image f).card * collisionCount A f := by
  have hcs : ((∑ s ∈ A.image f, ((fiberOf A f s).card : ℝ) * (1 : ℝ)) ^ 2) ≤
      (∑ s ∈ A.image f, ((fiberOf A f s).card : ℝ) ^ 2) *
      (∑ s ∈ A.image f, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (A.image f) (fun s => ((fiberOf A f s).card : ℝ)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, nsmul_eq_mul] at hcs
  have hsum : (∑ s ∈ A.image f, ((fiberOf A f s).card : ℝ)) = (A.card : ℝ) := by
    exact_mod_cast sum_fiber_card_eq_card A f
  have hcol : (∑ s ∈ A.image f, ((fiberOf A f s).card : ℝ) ^ 2) = (collisionCount A f : ℝ) := by
    unfold collisionCount; push_cast; rfl
  rw [hsum, hcol, mul_comm] at hcs
  exact_mod_cast hcs

/-- **Inherent `√N_1` Self-Collision Ceiling:**
For EVERY nonempty survivor set `A` (`|A| ≥ 1`, hence `|S| ≥ 1`) and ANY second-window residue
map `f : α → β`, the Cauchy–Schwarz upper bound `√(|S| · C_2)` ALWAYS satisfies:
`√|A| ≤ √(|S| · |A|) ≤ √(|S| · C_2)`!
Even with ZERO off-diagonal collisions (`C_2 = |A|`), Cauchy–Schwarz cannot cross `√|A|`. -/
theorem cauchy_schwarz_sqrt_floor {α β : Type*} [DecidableEq β]
    (A : Finset α) (f : α → β) (hA : A.Nonempty) :
    Real.sqrt (A.card : ℝ) ≤ Real.sqrt (((A.image f).card : ℝ) * (A.card : ℝ)) ∧
    Real.sqrt (((A.image f).card : ℝ) * (A.card : ℝ)) ≤
      Real.sqrt (((A.image f).card : ℝ) * (collisionCount A f : ℝ)) := by
  have hS : 1 ≤ (A.image f).card := Finset.Nonempty.card_pos (hA.image f)
  have hS_R : (1 : ℝ) ≤ ((A.image f).card : ℝ) := by exact_mod_cast hS
  have hdiag : (A.card : ℝ) ≤ (collisionCount A f : ℝ) := by
    exact_mod_cast self_collision_lower_bound A f
  constructor
  · apply Real.sqrt_le_sqrt
    calc (A.card : ℝ) = 1 * (A.card : ℝ) := (one_mul _).symm
      _ ≤ ((A.image f).card : ℝ) * (A.card : ℝ) :=
          mul_le_mul_of_nonneg_right hS_R (Nat.cast_nonneg _)
  · apply Real.sqrt_le_sqrt
    exact mul_le_mul_of_nonneg_left hdiag (Nat.cast_nonneg _)

/-- **Exponential Half-Floor (`σ / 2`):**
If `|A| ≥ c · 2^{σ k}` (`c > 0`) and `|S| ≥ 1`, then `√(|S| · C_2) ≥ √c · 2^{(σ / 2) k}`. -/
theorem cauchy_schwarz_exponent_half_floor {c σ k S C2 N1 : ℝ}
    (hc : 0 < c) (hS : 1 ≤ S) (hN1 : c * (2 : ℝ) ^ (σ * k) ≤ N1) (hC2 : N1 ≤ C2) :
    Real.sqrt c * (2 : ℝ) ^ ((σ / 2) * k) ≤ Real.sqrt (S * C2) := by
  have h1 : c * (2 : ℝ) ^ (σ * k) ≤ S * C2 := by
    calc c * (2 : ℝ) ^ (σ * k) ≤ N1 := hN1
      _ = 1 * N1 := (one_mul _).symm
      _ ≤ S * N1 := mul_le_mul_of_nonneg_right hS (le_trans (by positivity) hN1)
      _ ≤ S * C2 := mul_le_mul_of_nonneg_left hC2 (by linarith)
  have hsq : (Real.sqrt c * (2 : ℝ) ^ ((σ / 2) * k)) ^ 2 = c * (2 : ℝ) ^ (σ * k) := by
    rw [mul_pow, Real.sq_sqrt hc.le, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
    congr 2; ring
  exact Real.le_sqrt_of_sq_le (by rw [hsq]; exact h1)

/-! ## 2. Higher-Moment Hölder Non-Improvement Barrier (`symbolic-window-entropy.md`) -/

/-- **Higher-Moment Hölder Non-Improvement Theorem:**
Let `s, C_2, M > 0` and `q > 2`. If `C_q` is bounded solely by `C_q ≤ M^{q - 2} C_2`,
then the Hölder upper bound `(s^{q - 1} · M^{q - 2} · C_2)^{1 / q}` factors EXACTLY as the
weighted geometric mean `(√(s C_2))^{2 / q} · (s M)^{1 - 2 / q}`, and is ALWAYS at least
`min (√(s C_2)) (s M)` — so trivial higher-moment lifting can NEVER beat the smaller of
the Cauchy–Schwarz bound `√(s C_2)` and the trivial bound `s M`! -/
theorem holder_trivial_moment_no_improvement {s C2 M q : ℝ}
    (hs : 0 < s) (hC2 : 0 < C2) (hM : 0 < M) (hq : 2 < q) :
    (s ^ (q - 1) * (M ^ (q - 2) * C2)) ^ (1 / q) =
      (Real.sqrt (s * C2)) ^ (2 / q) * (s * M) ^ (1 - 2 / q) ∧
    min (Real.sqrt (s * C2)) (s * M) ≤
      (s ^ (q - 1) * (M ^ (q - 2) * C2)) ^ (1 / q) := by
  have hq0 : 0 < q := by linarith
  have hfact : (s ^ (q - 1) * (M ^ (q - 2) * C2)) ^ (1 / q) =
      (Real.sqrt (s * C2)) ^ (2 / q) * (s * M) ^ (1 - 2 / q) := by
    have hsC2 : 0 < s * C2 := mul_pos hs hC2
    have hsM : 0 < s * M := mul_pos hs hM
    have hsqrt : Real.sqrt (s * C2) = (s * C2) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (s * C2)
    rw [hsqrt, ← Real.rpow_mul hsC2.le]
    have hexp1 : (1 / 2 : ℝ) * (2 / q) = 1 / q := by field_simp [hq0.ne']
    have hexp2 : 1 - 2 / q = (q - 2) / q := by field_simp [hq0.ne']
    rw [hexp1, hexp2]
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow hs.le hC2.le, Real.mul_rpow hs.le hM.le,
      ← Real.rpow_mul hs.le, ← Real.rpow_mul hM.le]
    have hs_comb : s ^ (1 / q) * s ^ ((q - 2) / q) = s ^ ((q - 1) * (1 / q)) := by
      rw [← Real.rpow_add hs]; congr 1; field_simp [hq0.ne']; ring
    have hM_eq : (q - 2) * (1 / q) = (q - 2) / q := by ring
    rw [hM_eq]
    calc s ^ ((q - 1) * (1 / q)) * (M ^ ((q - 2) / q) * C2 ^ (1 / q))
        = (s ^ (1 / q) * s ^ ((q - 2) / q)) * (M ^ ((q - 2) / q) * C2 ^ (1 / q)) := by rw [← hs_comb]
      _ = s ^ (1 / q) * C2 ^ (1 / q) * (s ^ ((q - 2) / q) * M ^ ((q - 2) / q)) := by ring
  refine ⟨hfact, ?_⟩
  rw [hfact]
  set m := min (Real.sqrt (s * C2)) (s * M)
  have hm_pos : 0 < m := lt_min (Real.sqrt_pos.mpr (mul_pos hs hC2)) (mul_pos hs hM)
  have hm1 : m ≤ Real.sqrt (s * C2) := min_le_left _ _
  have hm2 : m ≤ s * M := min_le_right _ _
  have hα : 0 ≤ 2 / q := by positivity
  have hβ : 0 ≤ 1 - 2 / q := by
    rw [sub_nonneg, div_le_one hq0]; linarith
  have h1 : m ^ (2 / q) ≤ (Real.sqrt (s * C2)) ^ (2 / q) :=
    Real.rpow_le_rpow hm_pos.le hm1 hα
  have h2 : m ^ (1 - 2 / q) ≤ (s * M) ^ (1 - 2 / q) :=
    Real.rpow_le_rpow hm_pos.le hm2 hβ
  have hprod : m ^ (2 / q) * m ^ (1 - 2 / q) = m := by
    rw [← Real.rpow_add hm_pos, add_sub_cancel, Real.rpow_one]
  calc m = m ^ (2 / q) * m ^ (1 - 2 / q) := hprod.symm
    _ ≤ (Real.sqrt (s * C2)) ^ (2 / q) * (s * M) ^ (1 - 2 / q) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg hm_pos.le _) (Real.rpow_nonneg (Real.sqrt_nonneg _) _)

/-- **Scalar Arithmetic Contrast Check (Paper 4, Proof of Theorem 12):**
Checks the exact scalar inequalities for the histogram parameters of one fiber of size `8` and
`511` singleton fibers (`C_2 = 8^2 + 511 · 1^2 = 575`, `C_3 = 8^3 + 511 · 1^3 = 1023`, `M = 8`,
`s = 8`): the third-moment Hölder bound `(s^2 C_3)^{1/3} = (64 · 1023)^{1/3}` is strictly smaller
than both `s M = 64` and `√(s C_2) = √(8 · 575)` (`40.30... < 64 < 67.82...`), verified by exact
integer comparisons `8^2 · 1023 < (8 · 8)^3` and `(8 · 8)^2 < 8 · 575` (scalar arithmetic check;
no concrete finite set/map is constructed in Lean). -/
theorem third_moment_genuine_improvement_witness :
    (8 ^ 2 + 511 * 1 ^ 2 = 575) ∧
    (8 ^ 3 + 511 * 1 ^ 3 = 1023) ∧
    (8 ^ 2 * 1023 < (8 * 8) ^ 3) ∧
    ((8 * 8) ^ 2 < 8 * 575) ∧
    (((8 : ℝ) ^ 2 * 1023) ^ (1 / 3 : ℝ) < 8 * 8 ∧
     (8 * 8 : ℝ) < Real.sqrt (8 * 575)) := by
  refine ⟨by decide, by decide, by decide, by decide, ?_, ?_⟩
  · have h3 : ((((8 : ℝ) ^ 2 * 1023) ^ (1 / 3 : ℝ)) ^ (3 : ℕ)) < ((8 * 8 : ℝ) ^ (3 : ℕ)) := by
      have hl : ((((8 : ℝ) ^ 2 * 1023) ^ (1 / 3 : ℝ)) ^ (3 : ℕ)) = (8 : ℝ) ^ 2 * 1023 := by
        rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [hl]; norm_num
    exact lt_of_pow_lt_pow_left₀ 3 (by norm_num) h3
  · rw [Real.lt_sqrt (by norm_num)]; norm_num

/-- Elementary Young inequality `a^α · b^(1-α) ≤ α·a + (1-α)·b` for `a, b ≥ 0`, `0 < α < 1`,
proved directly from `Real.log_le_sub_one_of_pos` with no extra Mathlib imports. -/
private theorem rpow_young_le {a b α : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hα0 : 0 < α) (hα1 : α < 1) :
    a ^ α * b ^ (1 - α) ≤ α * a + (1 - α) * b := by
  have h1mα : 0 < 1 - α := by linarith
  by_cases ha0 : a = 0
  · subst ha0
    rw [Real.zero_rpow hα0.ne', zero_mul]
    nlinarith
  by_cases hb0 : b = 0
  · subst hb0
    rw [Real.zero_rpow h1mα.ne', mul_zero]
    nlinarith
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hb_pos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  set m := α * a + (1 - α) * b
  have hm_pos : 0 < m := by positivity
  have hu : Real.log (a / m) ≤ a / m - 1 := Real.log_le_sub_one_of_pos (div_pos ha_pos hm_pos)
  have hv : Real.log (b / m) ≤ b / m - 1 := Real.log_le_sub_one_of_pos (div_pos hb_pos hm_pos)
  have hsum : α * Real.log (a / m) + (1 - α) * Real.log (b / m) ≤ 0 := by
    have h1 := mul_le_mul_of_nonneg_left hu hα0.le
    have h2 := mul_le_mul_of_nonneg_left hv h1mα.le
    have hcomb : α * (a / m - 1) + (1 - α) * (b / m - 1) = (α * a + (1 - α) * b) / m - 1 := by
      ring
    have hm_eq : (α * a + (1 - α) * b) / m = 1 := div_self hm_pos.ne'
    linarith
  have hexp : Real.exp (α * Real.log (a / m) + (1 - α) * Real.log (b / m)) ≤ 1 := by
    calc Real.exp (α * Real.log (a / m) + (1 - α) * Real.log (b / m))
        ≤ Real.exp 0 := Real.exp_le_exp.mpr hsum
      _ = 1 := Real.exp_zero
  have hlhs : (a / m) ^ α * (b / m) ^ (1 - α) ≤ 1 := by
    rw [Real.rpow_def_of_pos (div_pos ha_pos hm_pos),
      Real.rpow_def_of_pos (div_pos hb_pos hm_pos), ← Real.exp_add]
    simpa [mul_comm] using hexp
  rw [Real.div_rpow ha_pos.le hm_pos.le, Real.div_rpow hb_pos.le hm_pos.le] at hlhs
  have hm_rpow : m ^ α * m ^ (1 - α) = m := by
    rw [← Real.rpow_add hm_pos, add_sub_cancel, Real.rpow_one]
  have hdiv_eq : a ^ α / m ^ α * (b ^ (1 - α) / m ^ (1 - α)) = (a ^ α * b ^ (1 - α)) / m := by
    rw [div_mul_div_comm, hm_rpow]
  rw [hdiv_eq, div_le_one hm_pos] at hlhs
  exact hlhs

/-- **Full Finite-Fiber Higher-Moment Hölder Barrier & Scalar Contrast Check (Paper 4, Theorem 12):**
Given any finite set `A : Finset α`, fiber map `f : α → β`, fiber cap `M > 0`
(`∀ z ∈ A.image f, |(fiberOf A f z)| ≤ M`), menu budget `s > 0`, and exponent `q > 2`, let
`C_2 := ∑_{z ∈ A.image f} |fiberOf A f z|^2` and `C_q := ∑_{z ∈ A.image f} |fiberOf A f z|^q`.
1. *Trivial `L^∞` fiber-moment bound:* `C_q ≤ M^{q - 2} · C_2`.
2. *Two-window Hölder fiber bound:* For any second-window weights `r : β → ℝ` obeying
   `0 ≤ r z ≤ 1` and `∑_{z ∈ A.image f} r z ≤ s`,
   `∑_{z ∈ A.image f} |fiberOf A f z| · r z ≤ (s^{q - 1} · C_q)^{1 / q}`.
3. *Trivial-lifting non-improvement (when `A.Nonempty`):* Replacing `C_q` by `M^{q - 2} C_2`
   gives `(s^{q - 1} · (M^{q - 2} · C_2))^{1 / q} = (√(s C_2))^{2 / q} · (s M)^{1 - 2 / q} ≥ min(√(s C_2), s M)`.
4. *Scalar arithmetic contrast check (`q = 3`):* Verifies the scalar inequalities
   `(8^2 · (8^3 + 511 · 1^3))^{1 / 3} < 8 · 8 < √(8 · (8^2 + 511 · 1^2))` for the histogram
   parameters (`M = 8`, `s = 8`, `C_2 = 575`, `C_3 = 1023` for one size-`8` fiber and `511`
   singletons; Lean verifies the scalar inequalities without constructing a concrete finite set
   or map). -/
theorem holder_fiber_moment_barrier_and_counterexample {α β : Type*} [DecidableEq β]
    (A : Finset α) (f : α → β) {s M q : ℝ} (hs : 0 < s) (hM : 0 < M) (hq : 2 < q)
    (hcap : ∀ z ∈ A.image f, ((fiberOf A f z).card : ℝ) ≤ M) :
    let C2 : ℝ := ∑ z ∈ A.image f, ((fiberOf A f z).card : ℝ) ^ (2 : ℕ)
    let Cq : ℝ := ∑ z ∈ A.image f, ((fiberOf A f z).card : ℝ) ^ q
    Cq ≤ M ^ (q - 2) * C2 ∧
    (∀ r : β → ℝ, (∀ z ∈ A.image f, 0 ≤ r z ∧ r z ≤ 1) →
      (∑ z ∈ A.image f, r z) ≤ s →
      ∑ z ∈ A.image f, ((fiberOf A f z).card : ℝ) * r z ≤ (s ^ (q - 1) * Cq) ^ (1 / q)) ∧
    (A.Nonempty →
      (s ^ (q - 1) * (M ^ (q - 2) * C2)) ^ (1 / q) =
        (Real.sqrt (s * C2)) ^ (2 / q) * (s * M) ^ (1 - 2 / q) ∧
      min (Real.sqrt (s * C2)) (s * M) ≤ (s ^ (q - 1) * (M ^ (q - 2) * C2)) ^ (1 / q)) ∧
    (((8 : ℝ) ^ 2 * (8 ^ 3 + 511 * 1 ^ 3)) ^ (1 / 3 : ℝ) < 8 * 8 ∧
      (8 * 8 : ℝ) < Real.sqrt (8 * (8 ^ 2 + 511 * 1 ^ 2))) := by
  intro C2 Cq
  have hq0 : 0 < q := by linarith
  have hq2_nn : 0 ≤ q - 2 := by linarith
  have hCq_nn : 0 ≤ Cq :=
    Finset.sum_nonneg fun z _ => Real.rpow_nonneg (Nat.cast_nonneg _) q
  have hpart1 : Cq ≤ M ^ (q - 2) * C2 := by
    dsimp only [Cq, C2]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun z hz => ?_
    set h : ℝ := ((fiberOf A f z).card : ℝ)
    have hh_nn : 0 ≤ h := Nat.cast_nonneg _
    by_cases hh0 : h = 0
    · rw [hh0, Real.zero_rpow hq0.ne']; norm_num
    · have hh_pos : 0 < h := lt_of_le_of_ne hh_nn (Ne.symm hh0)
      have hsplit : h ^ q = h ^ (q - 2) * h ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast h 2, ← Real.rpow_add hh_pos]; congr 1; ring
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hh_nn (hcap z hz) hq2_nn) (sq_nonneg h)
  have hpart2 : ∀ r : β → ℝ, (∀ z ∈ A.image f, 0 ≤ r z ∧ r z ≤ 1) →
      (∑ z ∈ A.image f, r z) ≤ s →
      ∑ z ∈ A.image f, ((fiberOf A f z).card : ℝ) * r z ≤ (s ^ (q - 1) * Cq) ^ (1 / q) := by
    intro r hr hrs
    by_cases hCq0 : Cq = 0
    · have hzero : ∀ z ∈ A.image f, ((fiberOf A f z).card : ℝ) = 0 := by
        intro z hz
        have hle : ((fiberOf A f z).card : ℝ) ^ q ≤ Cq :=
          Finset.single_le_sum (f := fun y => ((fiberOf A f y).card : ℝ) ^ q)
            (fun y _ => Real.rpow_nonneg (Nat.cast_nonneg _) q) hz
        rw [hCq0] at hle
        by_contra hne
        have hpos : 0 < ((fiberOf A f z).card : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hne)
        linarith [Real.rpow_pos_of_pos hpos q]
      have hsum0 : ∑ z ∈ A.image f, ((fiberOf A f z).card : ℝ) * r z = 0 :=
        Finset.sum_eq_zero fun z hz => by rw [hzero z hz, zero_mul]
      rw [hsum0]
      exact Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hs.le _) hCq_nn) _
    · have hCq_pos : 0 < Cq := lt_of_le_of_ne hCq_nn (Ne.symm hCq0)
      set p : ℝ := q / (q - 1)
      have hqm1 : 0 < q - 1 := by linarith
      have hp_gt1 : 1 < p := by
        dsimp only [p]; rw [one_lt_div hqm1]; linarith
      have hα0 : 0 < 1 / q := by positivity
      have hα1 : 1 / q < 1 := by rw [div_lt_one hq0]; linarith
      have h1mα : 1 - 1 / q = (q - 1) / q := by field_simp [hq0.ne']
      have hterm : ∀ z ∈ A.image f,
          ((fiberOf A f z).card : ℝ) * r z / (Cq ^ (1 / q) * s ^ ((q - 1) / q)) ≤
            (1 / q) * (((fiberOf A f z).card : ℝ) ^ q / Cq) +
              ((q - 1) / q) * (r z / s) := by
        intro z hz
        set h : ℝ := ((fiberOf A f z).card : ℝ)
        have hh_nn : 0 ≤ h := Nat.cast_nonneg _
        have hrz_nn : 0 ≤ r z := (hr z hz).1
        have hrz_le1 : r z ≤ 1 := (hr z hz).2
        have hr_pow : r z ≤ (r z) ^ ((q - 1) / q) := by
          by_cases hr0 : r z = 0
          · rw [hr0, Real.zero_rpow (by positivity)]
          · have hr_pos : 0 < r z := lt_of_le_of_ne hrz_nn (Ne.symm hr0)
            have hexp_le : (q - 1) / q ≤ 1 := by rw [div_le_one hq0]; linarith
            calc r z = (r z) ^ (1 : ℝ) := (Real.rpow_one _).symm
              _ ≤ (r z) ^ ((q - 1) / q) :=
                  Real.rpow_le_rpow_of_exponent_ge hr_pos hrz_le1 hexp_le
        have ha_eq : (h ^ q / Cq) ^ (1 / q) = h / Cq ^ (1 / q) := by
          rw [Real.div_rpow (Real.rpow_nonneg hh_nn q) hCq_pos.le,
            ← Real.rpow_mul hh_nn, mul_one_div_cancel hq0.ne', Real.rpow_one]
        have hb_eq : (r z / s) ^ (1 - 1 / q) = (r z) ^ ((q - 1) / q) / s ^ ((q - 1) / q) := by
          rw [h1mα, Real.div_rpow hrz_nn hs.le]
        have hyoung := rpow_young_le (div_nonneg (Real.rpow_nonneg hh_nn q) hCq_pos.le)
          (div_nonneg hrz_nn hs.le) hα0 hα1
        rw [ha_eq, hb_eq, h1mα] at hyoung
        have hnum_le : h * r z ≤ h * (r z) ^ ((q - 1) / q) :=
          mul_le_mul_of_nonneg_left hr_pow hh_nn
        have hden_pos : 0 < Cq ^ (1 / q) * s ^ ((q - 1) / q) :=
          mul_pos (Real.rpow_pos_of_pos hCq_pos _) (Real.rpow_pos_of_pos hs _)
        calc h * r z / (Cq ^ (1 / q) * s ^ ((q - 1) / q))
            ≤ h * (r z) ^ ((q - 1) / q) / (Cq ^ (1 / q) * s ^ ((q - 1) / q)) :=
              div_le_div_of_nonneg_right hnum_le hden_pos.le
          _ = (h / Cq ^ (1 / q)) * ((r z) ^ ((q - 1) / q) / s ^ ((q - 1) / q)) := by ring
          _ ≤ (1 / q) * (h ^ q / Cq) + ((q - 1) / q) * (r z / s) := hyoung
      have hden_pos : 0 < Cq ^ (1 / q) * s ^ ((q - 1) / q) :=
        mul_pos (Real.rpow_pos_of_pos hCq_pos _) (Real.rpow_pos_of_pos hs _)
      have hsum_le : (∑ z ∈ A.image f, ((fiberOf A f z).card : ℝ) * r z) /
            (Cq ^ (1 / q) * s ^ ((q - 1) / q)) ≤ 1 := by
        have hdiv_sum : ∀ (g : β → ℝ) (d : ℝ),
            (∑ z ∈ A.image f, g z) / d = ∑ z ∈ A.image f, g z / d := fun g d => by
          simp only [div_eq_mul_inv, Finset.sum_mul]
        rw [hdiv_sum]
        calc ∑ z ∈ A.image f,
              ((fiberOf A f z).card : ℝ) * r z / (Cq ^ (1 / q) * s ^ ((q - 1) / q))
            ≤ ∑ z ∈ A.image f, ((1 / q) * (((fiberOf A f z).card : ℝ) ^ q / Cq) +
                ((q - 1) / q) * (r z / s)) := Finset.sum_le_sum hterm
          _ = (1 / q) * (Cq / Cq) + ((q - 1) / q) * ((∑ z ∈ A.image f, r z) / s) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
                ← hdiv_sum, ← hdiv_sum]
          _ ≤ (1 / q) * 1 + ((q - 1) / q) * 1 := by
              rw [div_self hCq_pos.ne']
              have hdiv_s : (∑ z ∈ A.image f, r z) / s ≤ 1 := (div_le_one hs).mpr hrs
              have h2 := mul_le_mul_of_nonneg_left hdiv_s (by positivity : 0 ≤ (q - 1) / q)
              linarith
          _ = 1 := by field_simp [hq0.ne']; ring
      have hden_eq : Cq ^ (1 / q) * s ^ ((q - 1) / q) = (s ^ (q - 1) * Cq) ^ (1 / q) := by
        rw [Real.mul_rpow (Real.rpow_nonneg hs.le _) hCq_pos.le, ← Real.rpow_mul hs.le,
          mul_comm (Cq ^ (1 / q))]
        congr 2; ring
      rw [hden_eq] at hsum_le hden_pos
      exact (div_le_one hden_pos).mp hsum_le
  have hpart3 : A.Nonempty →
      (s ^ (q - 1) * (M ^ (q - 2) * C2)) ^ (1 / q) =
        (Real.sqrt (s * C2)) ^ (2 / q) * (s * M) ^ (1 - 2 / q) ∧
      min (Real.sqrt (s * C2)) (s * M) ≤ (s ^ (q - 1) * (M ^ (q - 2) * C2)) ^ (1 / q) := by
    intro ⟨x0, hx0⟩
    have hz0 : f x0 ∈ A.image f := Finset.mem_image_of_mem f hx0
    have hcard_pos : (1 : ℝ) ≤ ((fiberOf A f (f x0)).card : ℝ) := by
      have hx_mem : x0 ∈ fiberOf A f (f x0) := by
        simp only [fiberOf, Finset.mem_filter]; exact ⟨hx0, trivial⟩
      exact_mod_cast Finset.one_le_card.mpr ⟨x0, hx_mem⟩
    have hC2_pos : 0 < C2 := by
      have hle : ((fiberOf A f (f x0)).card : ℝ) ^ (2 : ℕ) ≤ C2 :=
        Finset.single_le_sum (f := fun y => ((fiberOf A f y).card : ℝ) ^ (2 : ℕ))
          (fun y _ => sq_nonneg _) hz0
      nlinarith
    exact holder_trivial_moment_no_improvement hs hC2_pos hM hq
  refine ⟨hpart1, hpart2, hpart3, ?_⟩
  have hw := third_moment_genuine_improvement_witness.2.2.2.2
  norm_num at hw ⊢
  exact hw

end CollatzBarriers

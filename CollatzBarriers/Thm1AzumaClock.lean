/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers.Defs
public import CollatzBarriers.Thm1Transport
public import CollatzBarriers.Thm1TransportExt
public import CollatzBarriers.Thm1Resolvent

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 1(c) Unconditional Maximal Azuma, Moving-Target Clock, and Complete Theorem 1 Wrapper

Pure-kernel Lean 4 formalization of unconditional decimal `T_10` maximal Azuma concentration, moving-target clock, and the unified Theorem 1 wrapper:

1. `cosh_le_exp_half_sq` and `maximal_azuma_hoeffding_binary_tree`: self-contained maximal
   Azuma–Hoeffding inequality for symmetric bounded-increment martingales on finite binary trees
   (proved directly via Doob's exponential supermartingale recursion, with zero `MeasureTheory`
   dependencies).
2. `decimal_mod_residue_maximal_azuma`: discharges the `hAzuma` hypothesis of `C71` unconditionally
   on `Fin (5 * 2^k)` for every `K ≥ 0` by solving the exact rational 5-chart Poisson equations
   `(I - P) h_p = fbar_p - ν_p 1` for `p ∈ {3, 5, 7}`, subtracting the bounded coboundaries,
   applying the maximal inequality to both signs, and transferring all four observables (`S_10` and
   `u_3, u_5, u_7`) across the exact `mod 5 · 2^k` parity-vector bijection.
3. `thm1c_unconditional_decimal_polylog_clock`: unconditional Theorem 1(c) for `T_10` (zero `(T)`,
   zero `hAzuma`) with moving crossing target `(log n)^{290}` on `(X, 2X]`, overshoot
   `y(n)/4 ≤ T_10^[τ] n ≤ y(n)`, trajectory law `|log(T_10^[j] n) - (log n + μ j)| ≤ C_traj √(N log N)`,
   centered clock `|τ - (log n - 290 log log n) / |μ|| ≤ C_clk √(N log N)`, and exceptional bound
   `C_exc · X / (log X)^d` for explicit `d > 0`.
4. `thm1_complete_transport`: under the affine and contraction hypotheses of `thm1a_resolvent_finite_scale_bound`,
   conjoins Theorem 1(a), Theorem 1(b) (positive-shell and signed-shell `(T)` implications), and Theorem 1(c).

Generated and checked by AI systems.
-/

@[expose] public section

namespace CollatzBarriers

/-! ## 1. Elementary Hyperbolic Inequality and Finite Binary-Tree Maximal Azuma–Hoeffding -/

private lemma cosh_le_exp_half_sq_nonneg {x : ℝ} (hx : 0 ≤ x) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  let h : ℝ → ℝ := fun t => t * ((Real.exp t + Real.exp (-t)) / 2) - (Real.exp t - Real.exp (-t)) / 2
  have hh_deriv : ∀ t : ℝ, HasDerivAt h (t * ((Real.exp t - Real.exp (-t)) / 2)) t := by
    intro t
    have h1 : HasDerivAt (fun s => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      convert (hasDerivAt_neg t).exp using 1; ring
    have hsum : HasDerivAt (fun s => (Real.exp s + Real.exp (-s)) / 2) ((Real.exp t - Real.exp (-t)) / 2) t := by
      convert (h1.add h2).div_const (2 : ℝ) using 1
    have hdiff : HasDerivAt (fun s => (Real.exp s - Real.exp (-s)) / 2) ((Real.exp t + Real.exp (-t)) / 2) t := by
      convert (h1.sub h2).div_const (2 : ℝ) using 1; ring
    have hprod := (hasDerivAt_id' t).mul hsum
    have hsub := hprod.sub hdiff
    convert hsub using 1; ring
  have hh_mono : MonotoneOn h (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hh_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hh_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hh_deriv t).deriv]
      have hge : Real.exp (-t) ≤ Real.exp t := Real.exp_le_exp.mpr (by linarith)
      exact mul_nonneg ht.le (by linarith)
  have hh_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ h t := by
    intro t ht
    have h0 : h 0 = 0 := by dsimp only [h]; simp
    rw [← h0]
    exact hh_mono (Set.mem_Ici.mpr le_rfl) ht ht
  let g : ℝ → ℝ := fun t => Real.exp (-(t ^ 2 / 2)) * ((Real.exp t + Real.exp (-t)) / 2)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (-(Real.exp (-(t ^ 2 / 2)) * h t)) t := by
    intro t
    have h1 : HasDerivAt (fun s => Real.exp s) (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s => Real.exp (-s)) (-Real.exp (-t)) t := by
      convert (hasDerivAt_neg t).exp using 1; ring
    have hcosh : HasDerivAt (fun s => (Real.exp s + Real.exp (-s)) / 2) ((Real.exp t - Real.exp (-t)) / 2) t := by
      convert (h1.add h2).div_const (2 : ℝ) using 1
    have hpoly : HasDerivAt (fun s => -(s ^ 2 / 2)) (-t) t := by
      convert ((hasDerivAt_pow 2 t).div_const (2 : ℝ)).neg using 1; ring
    have hexp : HasDerivAt (fun s => Real.exp (-(s ^ 2 / 2))) (Real.exp (-(t ^ 2 / 2)) * (-t)) t :=
      hpoly.exp
    have hmul := hexp.mul hcosh
    convert hmul using 1
    dsimp only [h]; ring
  have hg_anti : AntitoneOn g (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hg_deriv t).deriv]
      exact neg_nonpos.mpr (mul_nonneg (Real.exp_pos _).le (hh_nonneg t ht.le))
  have hg_le1 : g x ≤ 1 := by
    have h0 : g 0 = 1 := by dsimp only [g]; norm_num
    rw [← h0]
    exact hg_anti (Set.mem_Ici.mpr le_rfl) hx hx
  have hmul := mul_le_mul_of_nonneg_left hg_le1 (Real.exp_pos (x ^ 2 / 2)).le
  dsimp only [g] at hmul
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

private lemma cosh_le_exp_half_sq (x : ℝ) :
    (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2 / 2) := by
  by_cases hx : 0 ≤ x
  · exact cosh_le_exp_half_sq_nonneg hx
  · have h := cosh_le_exp_half_sq_nonneg (show 0 ≤ -x by linarith)
    simpa only [neg_neg, neg_sq, add_comm] using h

private def treePartialSum {α : Type*} (step : α → Bool → α) (d : α → Bool → ℝ) :
    ∀ (m : ℕ), α → (Fin m → Bool) → ℕ → ℝ
  | 0, _, _, _ => 0
  | _ + 1, _, _, 0 => 0
  | m + 1, c, w, i + 1 =>
      d c (w 0) + treePartialSum step d m (step c (w 0)) (fun j => w j.succ) i

private lemma maximal_azuma_one_sided {α : Type*} (step : α → Bool → α) (d : α → Bool → ℝ)
    {B lam : ℝ} (_hB : 0 ≤ B) (hlam : 0 < lam)
    (hzero : ∀ c, d c false + d c true = 0) (hbd : ∀ c b, |d c b| ≤ B) :
    ∀ (m : ℕ) (c : α) (S θ : ℝ),
      (((@Finset.filter (Fin m → Bool)
          (fun w => ∃ i ≤ m, θ < S + treePartialSum step d m c w i)
          (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) / ((2 : ℝ) ^ m) ≤
        Real.exp (lam * (S - θ) + lam ^ 2 * B ^ 2 * (m : ℝ) / 2) := by
  intro m
  induction m with
  | zero =>
    intro c S θ
    by_cases hS : θ < S
    · have hcard : ((@Finset.filter (Fin 0 → Bool)
          (fun w => ∃ i ≤ 0, θ < S + treePartialSum step d 0 c w i)
          (Classical.decPred _) Finset.univ).card : ℝ) ≤ 1 := by
        have h1 : (@Finset.filter (Fin 0 → Bool)
            (fun w => ∃ i ≤ 0, θ < S + treePartialSum step d 0 c w i)
            (Classical.decPred _) Finset.univ).card ≤ (Finset.univ : Finset (Fin 0 → Bool)).card :=
          Finset.card_le_card (fun _ hx => (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx |>.1)
        have h2 : (Finset.univ : Finset (Fin 0 → Bool)).card = 1 := by simp
        exact_mod_cast (h1.trans_eq h2)
      have hexp1 : 1 ≤ Real.exp (lam * (S - θ) + lam ^ 2 * B ^ 2 * ((0 : ℕ) : ℝ) / 2) := by
        apply Real.one_le_exp
        have : 0 < lam * (S - θ) := mul_pos hlam (by linarith)
        simp; linarith
      simpa using hcard.trans hexp1
    · have hemp : @Finset.filter (Fin 0 → Bool)
          (fun w => ∃ i ≤ 0, θ < S + treePartialSum step d 0 c w i)
          (Classical.decPred _) Finset.univ = ∅ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
        rintro ⟨i, hi0, hlt⟩
        simp only [treePartialSum, add_zero] at hlt
        exact hS hlt
      rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div]
      exact (Real.exp_pos _).le
  | succ m ih =>
    intro c S θ
    by_cases hS : θ < S
    · have hcard : ((@Finset.filter (Fin (m + 1) → Bool)
          (fun w => ∃ i ≤ m + 1, θ < S + treePartialSum step d (m + 1) c w i)
          (Classical.decPred _) Finset.univ).card : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        have h1 : (@Finset.filter (Fin (m + 1) → Bool)
            (fun w => ∃ i ≤ m + 1, θ < S + treePartialSum step d (m + 1) c w i)
            (Classical.decPred _) Finset.univ).card ≤ (Finset.univ : Finset (Fin (m + 1) → Bool)).card :=
          Finset.card_le_card (fun _ hx => (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp hx |>.1)
        have h2 : (Finset.univ : Finset (Fin (m + 1) → Bool)).card = 2 ^ (m + 1) := by simp
        exact_mod_cast (h1.trans_eq h2)
      have hle1 : ((@Finset.filter (Fin (m + 1) → Bool)
          (fun w => ∃ i ≤ m + 1, θ < S + treePartialSum step d (m + 1) c w i)
          (Classical.decPred _) Finset.univ).card : ℝ) / ((2 : ℝ) ^ (m + 1)) ≤ 1 :=
        (div_le_one (by positivity)).mpr hcard
      have hexp1 : 1 ≤ Real.exp (lam * (S - θ) + lam ^ 2 * B ^ 2 * ((m + 1 : ℕ) : ℝ) / 2) := by
        apply Real.one_le_exp
        have h1 : 0 < lam * (S - θ) := mul_pos hlam (by linarith)
        have h2 : 0 ≤ lam ^ 2 * B ^ 2 * ((m + 1 : ℕ) : ℝ) / 2 := by positivity
        linarith
      exact hle1.trans hexp1
    · push Not at hS
      let Pf : (Fin m → Bool) → Prop := fun w' =>
        ∃ i ≤ m, θ < (S + d c false) + treePartialSum step d m (step c false) w' i
      let Pt : (Fin m → Bool) → Prop := fun w' =>
        ∃ i ≤ m, θ < (S + d c true) + treePartialSum step d m (step c true) w' i
      let Pfull : (Fin (m + 1) → Bool) → Prop := fun w =>
        ∃ i ≤ m + 1, θ < S + treePartialSum step d (m + 1) c w i
      have hcard_split : (@Finset.filter (Fin (m + 1) → Bool) Pfull (Classical.decPred _) Finset.univ).card =
          (@Finset.filter (Fin m → Bool) Pf (Classical.decPred _) Finset.univ).card +
          (@Finset.filter (Fin m → Bool) Pt (Classical.decPred _) Finset.univ).card := by
        let Sf := (@Finset.filter (Fin m → Bool) Pf (Classical.decPred _) Finset.univ).image
          (fun w' : Fin m → Bool => Fin.cons (α := fun _ => Bool) false w')
        let St := (@Finset.filter (Fin m → Bool) Pt (Classical.decPred _) Finset.univ).image
          (fun w' : Fin m → Bool => Fin.cons (α := fun _ => Bool) true w')
        have hinj_f : Function.Injective (fun w' : Fin m → Bool => Fin.cons (α := fun _ => Bool) false w') := by
          intro w1 w2 heq; ext j
          have := congrFun heq j.succ
          simpa using this
        have hinj_t : Function.Injective (fun w' : Fin m → Bool => Fin.cons (α := fun _ => Bool) true w') := by
          intro w1 w2 heq; ext j
          have := congrFun heq j.succ
          simpa using this
        have hdisj : Disjoint Sf St := by
          rw [Finset.disjoint_left]
          intro w hwf hwt
          obtain ⟨w1, _, rfl⟩ := Finset.mem_image.mp hwf
          obtain ⟨w2, _, hEq⟩ := Finset.mem_image.mp hwt
          have h0 := congrFun hEq 0
          simp at h0
        have heq_set : @Finset.filter (Fin (m + 1) → Bool) Pfull (Classical.decPred _) Finset.univ = Sf ∪ St := by
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Sf, St,
            Finset.mem_image, Pfull, Pf, Pt]
          constructor
          · rintro ⟨i, hi, hlt⟩
            cases i with
            | zero =>
              simp only [treePartialSum, add_zero] at hlt
              exact False.elim (not_lt_of_ge hS hlt)
            | succ i' =>
              have hi' : i' ≤ m := by omega
              simp only [treePartialSum] at hlt
              have hcons : Fin.cons (α := fun _ => Bool) (w 0) (fun j : Fin m => w j.succ) = w := by
                ext j; refine Fin.cases ?_ ?_ j <;> simp
              cases hb0 : w 0
              · left
                refine ⟨fun j => w j.succ, ⟨i', hi', ?_⟩, ?_⟩
                · rw [hb0] at hlt; linarith
                · rw [← hb0]; exact hcons
              · right
                refine ⟨fun j => w j.succ, ⟨i', hi', ?_⟩, ?_⟩
                · rw [hb0] at hlt; linarith
                · rw [← hb0]; exact hcons
          · rintro (⟨w', ⟨i', hi', hlt⟩, rfl⟩ | ⟨w', ⟨i', hi', hlt⟩, rfl⟩)
            · refine ⟨i' + 1, by omega, ?_⟩
              simp only [treePartialSum, Fin.cons_zero, Fin.cons_succ]
              linarith
            · refine ⟨i' + 1, by omega, ?_⟩
              simp only [treePartialSum, Fin.cons_zero, Fin.cons_succ]
              linarith
        rw [heq_set, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ hinj_f, Finset.card_image_of_injective _ hinj_t]
      have hih_f := ih (step c false) (S + d c false) θ
      have hih_t := ih (step c true) (S + d c true) θ
      have hsplit_r : (((@Finset.filter (Fin (m + 1) → Bool) Pfull (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) /
            ((2 : ℝ) ^ (m + 1)) =
          (1 / 2 : ℝ) *
            ((((@Finset.filter (Fin m → Bool) Pf (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) / ((2 : ℝ) ^ m) +
             (((@Finset.filter (Fin m → Bool) Pt (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) / ((2 : ℝ) ^ m)) := by
        rw [hcard_split, Nat.cast_add, pow_succ']; ring
      have havg : (1 / 2 : ℝ) *
          (Real.exp (lam * (S + d c false - θ) + lam ^ 2 * B ^ 2 * (m : ℝ) / 2) +
           Real.exp (lam * (S + d c true - θ) + lam ^ 2 * B ^ 2 * (m : ℝ) / 2)) =
          Real.exp (lam * (S - θ) + lam ^ 2 * B ^ 2 * (m : ℝ) / 2) *
            ((Real.exp (lam * d c true) + Real.exp (-(lam * d c true))) / 2) := by
        have hdf : d c false = -d c true := by linarith [hzero c]
        have he1 : Real.exp (lam * (S + d c false - θ) + lam ^ 2 * B ^ 2 * (m : ℝ) / 2) =
            Real.exp (lam * (S - θ) + lam ^ 2 * B ^ 2 * (m : ℝ) / 2) * Real.exp (-(lam * d c true)) := by
          rw [← Real.exp_add, hdf]; congr 1; ring
        have he2 : Real.exp (lam * (S + d c true - θ) + lam ^ 2 * B ^ 2 * (m : ℝ) / 2) =
            Real.exp (lam * (S - θ) + lam ^ 2 * B ^ 2 * (m : ℝ) / 2) * Real.exp (lam * d c true) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [he1, he2]; ring
      have hcosh : (Real.exp (lam * d c true) + Real.exp (-(lam * d c true))) / 2 ≤
          Real.exp (lam ^ 2 * B ^ 2 / 2) := by
        have h1 := cosh_le_exp_half_sq (lam * d c true)
        have hsq : (lam * d c true) ^ 2 / 2 ≤ lam ^ 2 * B ^ 2 / 2 := by
          have hd_sq : (d c true) ^ 2 ≤ B ^ 2 := by
            have := hbd c true
            rw [← sq_abs (d c true)]
            exact pow_le_pow_left₀ (abs_nonneg _) this 2
          nlinarith [sq_nonneg lam]
        exact h1.trans (Real.exp_le_exp.mpr hsq)
      calc (((@Finset.filter (Fin (m + 1) → Bool) Pfull (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) /
              ((2 : ℝ) ^ (m + 1))
          = (1 / 2 : ℝ) *
              ((((@Finset.filter (Fin m → Bool) Pf (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) / ((2 : ℝ) ^ m) +
               (((@Finset.filter (Fin m → Bool) Pt (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) / ((2 : ℝ) ^ m)) :=
            hsplit_r
        _ ≤ (1 / 2 : ℝ) *
              (Real.exp (lam * (S + d c false - θ) + lam ^ 2 * B ^ 2 * (m : ℝ) / 2) +
               Real.exp (lam * (S + d c true - θ) + lam ^ 2 * B ^ 2 * (m : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left (add_le_add hih_f hih_t) (by norm_num)
        _ = Real.exp (lam * (S - θ) + lam ^ 2 * B ^ 2 * (m : ℝ) / 2) *
              ((Real.exp (lam * d c true) + Real.exp (-(lam * d c true))) / 2) := havg
        _ ≤ Real.exp (lam * (S - θ) + lam ^ 2 * B ^ 2 * (m : ℝ) / 2) *
              Real.exp (lam ^ 2 * B ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left hcosh (Real.exp_pos _).le
        _ = Real.exp (lam * (S - θ) + lam ^ 2 * B ^ 2 * ((m + 1 : ℕ) : ℝ) / 2) := by
            rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Maximal Two-Sided Azuma–Hoeffding Inequality on Finite Binary Trees:**
For any symmetric bounded-increment martingale difference `d : α → Bool → ℝ` with
`d c false + d c true = 0` and `|d c b| ≤ B` (`B > 0`), depth `k ≥ 1`, and threshold `θ > 0`:
`2^{-k} #{w : Fin k → Bool | ∃ i ≤ k, |M_i(c, w)| > θ} ≤ 2 exp(-θ² / (2 B² k))`. -/
private theorem maximal_azuma_hoeffding_binary_tree {α : Type*} (step : α → Bool → α) (d : α → Bool → ℝ)
    {B θ : ℝ} (hB : 0 < B) (hθ : 0 < θ)
    (hzero : ∀ c, d c false + d c true = 0) (hbd : ∀ c b, |d c b| ≤ B)
    (k : ℕ) (hk : 1 ≤ k) (c : α) :
    (((@Finset.filter (Fin k → Bool)
        (fun w => ∃ i ≤ k, θ < |treePartialSum step d k c w i|)
        (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) / ((2 : ℝ) ^ k) ≤
      2 * Real.exp (-(θ ^ 2 / (2 * B ^ 2 * (k : ℝ)))) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  let lam : ℝ := θ / (B ^ 2 * (k : ℝ))
  have hlam : 0 < lam := by positivity
  have hexp_eq : lam * (0 - θ) + lam ^ 2 * B ^ 2 * (k : ℝ) / 2 = -(θ ^ 2 / (2 * B ^ 2 * (k : ℝ))) := by
    dsimp only [lam]; field_simp [hB.ne', hk_pos.ne']; ring
  have hpos := maximal_azuma_one_sided step d hB.le hlam hzero hbd k c 0 θ
  have hneg_zero : ∀ c', (-d c' false) + (-d c' true) = 0 := fun c' => by linarith [hzero c']
  have hneg_bd : ∀ c' b, |-d c' b| ≤ B := fun c' b => by rw [abs_neg]; exact hbd c' b
  have hneg := maximal_azuma_one_sided step (fun c' b => -d c' b) hB.le hlam hneg_zero hneg_bd k c 0 θ
  have hneg_sum : ∀ (m : ℕ) (c' : α) (w : Fin m → Bool) (i : ℕ),
      treePartialSum step (fun x b => -d x b) m c' w i = -(treePartialSum step d m c' w i) := by
    intro m
    induction m with
    | zero => intro c' w i; simp [treePartialSum]
    | succ m ih =>
      intro c' w i
      cases i with
      | zero => simp [treePartialSum]
      | succ i' => simp only [treePartialSum, ih]; ring
  have hsub : @Finset.filter (Fin k → Bool)
        (fun w => ∃ i ≤ k, θ < |treePartialSum step d k c w i|)
        (Classical.decPred _) Finset.univ ⊆
      @Finset.filter (Fin k → Bool)
        (fun w => ∃ i ≤ k, θ < 0 + treePartialSum step d k c w i)
        (Classical.decPred _) Finset.univ ∪
      @Finset.filter (Fin k → Bool)
        (fun w => ∃ i ≤ k, θ < 0 + treePartialSum step (fun x b => -d x b) k c w i)
        (Classical.decPred _) Finset.univ := by
    intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hw ⊢
    obtain ⟨i, hik, hlt⟩ := hw
    rw [lt_abs] at hlt
    rcases hlt with h1 | h2
    · left; exact ⟨i, hik, by linarith⟩
    · right; refine ⟨i, hik, ?_⟩; rw [hneg_sum]; linarith
  have hcard_le : ((@Finset.filter (Fin k → Bool)
        (fun w => ∃ i ≤ k, θ < |treePartialSum step d k c w i|)
        (Classical.decPred _) Finset.univ).card : ℝ) ≤
      ((@Finset.filter (Fin k → Bool)
        (fun w => ∃ i ≤ k, θ < 0 + treePartialSum step d k c w i)
        (Classical.decPred _) Finset.univ).card : ℝ) +
      ((@Finset.filter (Fin k → Bool)
        (fun w => ∃ i ≤ k, θ < 0 + treePartialSum step (fun x b => -d x b) k c w i)
        (Classical.decPred _) Finset.univ).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hdiv := div_le_div_of_nonneg_right hcard_le (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k)
  rw [add_div] at hdiv
  rw [hexp_eq] at hpos hneg
  linarith

/-! ## 2. Exact 5-Chart Decimal Poisson Equations and `mod 5 · 2^k` Residue Bijection -/

private def decChart (n : ℕ) : Fin 5 := ⟨n % 5, Nat.mod_lt _ (by decide)⟩

private def T10ParityVec (k n : ℕ) : Fin k → Bool :=
  fun j => decide (T10^[j.val] n % 2 = 1)

private lemma T10_chart_step (n : ℕ) :
    decChart (T10 n) = decStepChart (decChart n) (decide (n % 2 = 1)) := by
  ext
  unfold decChart decStepChart decOddChart decEvenChart decDigit T10
  have h10 : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨
      n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 := by omega
  rcases h10 with h | h | h | h | h | h | h | h | h | h <;>
    (have h2 : n % 2 = (n % 10) % 2 := by omega;
     have h5 : n % 5 = (n % 10) % 5 := by omega;
     rw [h] at h2 h5;
     simp [h, h2, h5];
     omega)

private lemma T10_mod_step (k n1 n2 : ℕ) (hmod : n1 % (5 * 2 ^ (k + 1)) = n2 % (5 * 2 ^ (k + 1))) :
    T10 n1 % (5 * 2 ^ k) = T10 n2 % (5 * 2 ^ k) := by
  have h10 : n1 % 10 = n2 % 10 := by
    have hdvd : 10 ∣ 5 * 2 ^ (k + 1) := by
      rw [pow_succ']
      exact ⟨2 ^ k, by ring⟩
    have h1 := congrArg (· % 10) hmod
    simpa [Nat.mod_mod_of_dvd _ hdvd] using h1
  have h2 : n1 % 2 = n2 % 2 := by omega
  unfold T10
  by_cases hev : n1 % 2 = 0
  · have hev2 : n2 % 2 = 0 := by omega
    simp only [hev, hev2, ↓reduceIte]
    have hq1 : n1 = 2 * ((n1 / (5 * 2 ^ (k + 1))) * (5 * 2 ^ k)) + n1 % (5 * 2 ^ (k + 1)) := by
      have h1 := (Nat.div_add_mod n1 (5 * 2 ^ (k + 1))).symm
      have h2 : 5 * 2 ^ (k + 1) = 2 * (5 * 2 ^ k) := by rw [pow_succ']; ring
      conv_lhs => rw [h1, h2]
      ring
    have hq2 : n2 = 2 * ((n2 / (5 * 2 ^ (k + 1))) * (5 * 2 ^ k)) + n2 % (5 * 2 ^ (k + 1)) := by
      have h1 := (Nat.div_add_mod n2 (5 * 2 ^ (k + 1))).symm
      have h2 : 5 * 2 ^ (k + 1) = 2 * (5 * 2 ^ k) := by rw [pow_succ']; ring
      conv_lhs => rw [h1, h2]
      ring
    have hd1 : n1 / 2 = (n1 / (5 * 2 ^ (k + 1))) * (5 * 2 ^ k) + (n1 % (5 * 2 ^ (k + 1))) / 2 := by
      conv_lhs => rw [hq1]
      exact Nat.mul_add_div (by decide : 0 < 2) _ _
    have hd2 : n2 / 2 = (n2 / (5 * 2 ^ (k + 1))) * (5 * 2 ^ k) + (n2 % (5 * 2 ^ (k + 1))) / 2 := by
      conv_lhs => rw [hq2]
      exact Nat.mul_add_div (by decide : 0 < 2) _ _
    rw [hd1, hd2, hmod, Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right]
  · have ho2 : ¬ n2 % 2 = 0 := by omega
    simp only [hev, ho2, ↓reduceIte, h10]
    set d : ℕ := n2 % 10
    have hq1 : d * n1 + 1 = 2 * ((d * (n1 / (5 * 2 ^ (k + 1)))) * (5 * 2 ^ k)) + (d * (n1 % (5 * 2 ^ (k + 1))) + 1) := by
      have h1 := (Nat.div_add_mod n1 (5 * 2 ^ (k + 1))).symm
      have h2 : 5 * 2 ^ (k + 1) = 2 * (5 * 2 ^ k) := by rw [pow_succ']; ring
      conv_lhs => rw [h1, h2]
      ring
    have hq2 : d * n2 + 1 = 2 * ((d * (n2 / (5 * 2 ^ (k + 1)))) * (5 * 2 ^ k)) + (d * (n2 % (5 * 2 ^ (k + 1))) + 1) := by
      have h1 := (Nat.div_add_mod n2 (5 * 2 ^ (k + 1))).symm
      have h2 : 5 * 2 ^ (k + 1) = 2 * (5 * 2 ^ k) := by rw [pow_succ']; ring
      conv_lhs => rw [h1, h2]
      ring
    have hd1 : (d * n1 + 1) / 2 =
        (d * (n1 / (5 * 2 ^ (k + 1)))) * (5 * 2 ^ k) + (d * (n1 % (5 * 2 ^ (k + 1))) + 1) / 2 := by
      conv_lhs => rw [hq1]
      exact Nat.mul_add_div (by decide : 0 < 2) _ _
    have hd2 : (d * n2 + 1) / 2 =
        (d * (n2 / (5 * 2 ^ (k + 1)))) * (5 * 2 ^ k) + (d * (n2 % (5 * 2 ^ (k + 1))) + 1) / 2 := by
      conv_lhs => rw [hq2]
      exact Nat.mul_add_div (by decide : 0 < 2) _ _
    rw [hd1, hd2, hmod, Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right]

private lemma T10_iter_mod (j : ℕ) : ∀ (k n1 n2 : ℕ), j ≤ k →
    n1 % (5 * 2 ^ k) = n2 % (5 * 2 ^ k) →
    T10^[j] n1 % (5 * 2 ^ (k - j)) = T10^[j] n2 % (5 * 2 ^ (k - j)) := by
  induction j with
  | zero => intro k n1 n2 _ hmod; simpa using hmod
  | succ j ih =>
    intro k n1 n2 hjk hmod
    have hk1 : k = (k - 1) + 1 := by omega
    have hstep := T10_mod_step (k - 1) n1 n2 (hk1 ▸ hmod)
    have hih := ih (k - 1) (T10 n1) (T10 n2) (by omega) hstep
    have hsub : k - 1 - j = k - (j + 1) := by omega
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← hsub]
    exact hih

private lemma T10_parity_mod_eq (k n1 n2 : ℕ) (hmod : n1 % (5 * 2 ^ k) = n2 % (5 * 2 ^ k)) :
    T10ParityVec k n1 = T10ParityVec k n2 := by
  ext j
  unfold T10ParityVec
  have hlt : j.val < k := j.isLt
  have hm := T10_iter_mod j.val k n1 n2 (by omega) hmod
  have h2dvd : 2 ∣ 5 * 2 ^ (k - j.val) := by
    have h1 : 1 ≤ k - j.val := by omega
    have h2 : 2 ∣ 2 ^ (k - j.val) := dvd_pow_self 2 (by omega)
    exact dvd_mul_of_dvd_right h2 5
  have hmod2 : T10^[j.val] n1 % 2 = T10^[j.val] n2 % 2 := by
    have h1 := congrArg (· % 2) hm
    simpa [Nat.mod_mod_of_dvd _ h2dvd] using h1
  rw [hmod2]

private lemma T10_step_mod_inj (k r1 r2 : ℕ)
    (hr1 : r1 < 5 * 2 ^ (k + 1)) (hr2 : r2 < 5 * 2 ^ (k + 1))
    (h5 : r1 % 5 = r2 % 5) (h2 : r1 % 2 = r2 % 2)
    (hT : T10 r1 % (5 * 2 ^ k) = T10 r2 % (5 * 2 ^ k)) : r1 = r2 := by
  have h10 : r1 % 10 = r2 % 10 := by omega
  have hdiff_mod : ∀ (a b : ℕ), b ≤ a → a < 5 * 2 ^ (k + 1) →
      a % 5 = b % 5 → a % 2 = b % 2 → T10 a % (5 * 2 ^ k) = T10 b % (5 * 2 ^ k) → a = b := by
    intro a b hba ha ha5 ha2 haT
    have ha10 : a % 10 = b % 10 := by omega
    unfold T10 at haT
    by_cases hev : a % 2 = 0
    · have hevb : b % 2 = 0 := by omega
      simp only [hev, hevb, ↓reduceIte] at haT
      have hdvd : 5 * 2 ^ k ∣ a / 2 - b / 2 := (Nat.modEq_iff_dvd' (Nat.div_le_div_right hba)).mp haT.symm
      obtain ⟨q, hq⟩ := hdvd
      have hab : a - b = 5 * 2 ^ (k + 1) * q := by
        have h2a : 2 * (a / 2) = a := by omega
        have h2b : 2 * (b / 2) = b := by omega
        calc a - b = 2 * (a / 2 - b / 2) := by omega
          _ = 2 * (5 * 2 ^ k * q) := by rw [hq]
          _ = 5 * 2 ^ (k + 1) * q := by rw [pow_succ']; ring
      have hq0 : q = 0 := by
        by_contra hqne
        have hge : 5 * 2 ^ (k + 1) ≤ a - b := by rw [hab]; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [hq0, mul_zero] at hab; omega
    · have hob : ¬ b % 2 = 0 := by omega
      simp only [hev, hob, ↓reduceIte, ha10] at haT
      set d : ℕ := b % 10
      have hd_odd : d % 2 = 1 := by omega
      have hle_mul : (d * b + 1) / 2 ≤ (d * a + 1) / 2 :=
        Nat.div_le_div_right (Nat.add_le_add_right (Nat.mul_le_mul_left d hba) 1)
      have hdvd52 : 5 * 2 ^ k ∣ (d * a + 1) / 2 - (d * b + 1) / 2 :=
        (Nat.modEq_iff_dvd' hle_mul).mp haT.symm
      have hdvd2k : 2 ^ k ∣ (d * a + 1) / 2 - (d * b + 1) / 2 :=
        dvd_trans (dvd_mul_left _ 5) hdvd52
      obtain ⟨q, hq⟩ := hdvd2k
      have hda_odd : (d * a + 1) % 2 = 0 := by
        have : (d * a) % 2 = 1 := by rw [Nat.mul_mod, hd_odd]; omega
        omega
      have hdb_odd : (d * b + 1) % 2 = 0 := by
        have : (d * b) % 2 = 1 := by rw [Nat.mul_mod, hd_odd]; omega
        omega
      have h2k1_dvd_mul : 2 ^ (k + 1) ∣ d * (a - b) := by
        refine ⟨q, ?_⟩
        have hda : 2 * ((d * a + 1) / 2) = d * a + 1 := by omega
        have hdb : 2 * ((d * b + 1) / 2) = d * b + 1 := by omega
        have hsub_mul : d * (a - b) = 2 * ((d * a + 1) / 2 - (d * b + 1) / 2) := by
          rw [Nat.mul_sub]
          have : d * b ≤ d * a := Nat.mul_le_mul_left d hba
          omega
        calc d * (a - b) = 2 * ((d * a + 1) / 2 - (d * b + 1) / 2) := hsub_mul
          _ = 2 * (2 ^ k * q) := by rw [hq]
          _ = 2 ^ (k + 1) * q := by rw [pow_succ']; ring
      have hcop_d : Nat.Coprime (2 ^ (k + 1)) d :=
        (Nat.Coprime.symm (Nat.coprime_two_right.mpr (Nat.odd_iff.mpr hd_odd))).pow_left (k + 1)
      have h2k1_dvd : 2 ^ (k + 1) ∣ a - b := hcop_d.dvd_of_dvd_mul_left h2k1_dvd_mul
      have h5_dvd : 5 ∣ a - b := (Nat.modEq_iff_dvd' hba).mp ha5.symm
      have hcop5 : Nat.Coprime 5 (2 ^ (k + 1)) :=
        (by decide : Nat.Coprime 5 2).pow_right (k + 1)
      have h52k1_dvd : 5 * 2 ^ (k + 1) ∣ a - b := hcop5.mul_dvd_of_dvd_of_dvd h5_dvd h2k1_dvd
      obtain ⟨q', hq'⟩ := h52k1_dvd
      have hq'0 : q' = 0 := by
        by_contra hne
        have : 5 * 2 ^ (k + 1) ≤ a - b := by rw [hq']; exact Nat.le_mul_of_pos_right _ (by omega)
        omega
      rw [hq'0, mul_zero] at hq'; omega
  by_cases hle : r2 ≤ r1
  · exact hdiff_mod r1 r2 hle hr1 h5 h2 hT
  · exact (hdiff_mod r2 r1 (by omega) hr2 h5.symm h2.symm hT.symm).symm

private lemma T10_parity_bijective (k : ℕ) :
    Function.Bijective (fun r : Fin (5 * 2 ^ k) => (decChart r.val, T10ParityVec k r.val)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · induction k with
    | zero =>
      intro r1 r2 heq
      have h1 : decChart r1.val = decChart r2.val := congrArg Prod.fst heq
      have h2 : r1.val % 5 = r2.val % 5 := congrArg Fin.val h1
      ext
      have hr1 := r1.isLt; have hr2 := r2.isLt
      simp only [pow_zero, mul_one] at hr1 hr2
      omega
    | succ k ih =>
      intro r1 r2 heq
      have hchart : decChart r1.val = decChart r2.val := congrArg Prod.fst heq
      have h5 : r1.val % 5 = r2.val % 5 := congrArg Fin.val hchart
      have hpar : T10ParityVec (k + 1) r1.val = T10ParityVec (k + 1) r2.val := congrArg Prod.snd heq
      have h2 : r1.val % 2 = r2.val % 2 := by
        have h0 := congrFun hpar 0
        simp only [T10ParityVec, Fin.val_zero, Function.iterate_zero, id_eq] at h0
        by_cases h1 : r1.val % 2 = 1 <;> by_cases h2' : r2.val % 2 = 1 <;>
          simp [h1, h2'] at h0 <;> omega
      let t1 : Fin (5 * 2 ^ k) := ⟨T10 r1.val % (5 * 2 ^ k), Nat.mod_lt _ (by positivity)⟩
      let t2 : Fin (5 * 2 ^ k) := ⟨T10 r2.val % (5 * 2 ^ k), Nat.mod_lt _ (by positivity)⟩
      have ht_chart : decChart t1.val = decChart t2.val := by
        have h5dvd : 5 ∣ 5 * 2 ^ k := dvd_mul_right 5 _
        have hc1 : decChart t1.val = decChart (T10 r1.val) := by
          ext; dsimp only [decChart, t1]; exact Nat.mod_mod_of_dvd _ h5dvd
        have hc2 : decChart t2.val = decChart (T10 r2.val) := by
          ext; dsimp only [decChart, t2]; exact Nat.mod_mod_of_dvd _ h5dvd
        rw [hc1, hc2, T10_chart_step, T10_chart_step, hchart, h2]
      have ht_par : T10ParityVec k t1.val = T10ParityVec k t2.val := by
        have hp1 : T10ParityVec k t1.val = T10ParityVec k (T10 r1.val) :=
          T10_parity_mod_eq k t1.val (T10 r1.val) (Nat.mod_mod _ _)
        have hp2 : T10ParityVec k t2.val = T10ParityVec k (T10 r2.val) :=
          T10_parity_mod_eq k t2.val (T10 r2.val) (Nat.mod_mod _ _)
        rw [hp1, hp2]
        ext j
        have hs := congrFun hpar j.succ
        simp only [T10ParityVec, Fin.val_succ, Function.iterate_succ_apply] at hs ⊢
        exact hs
      have ht_eq : t1 = t2 := ih (Prod.ext ht_chart ht_par)
      have hT : T10 r1.val % (5 * 2 ^ k) = T10 r2.val % (5 * 2 ^ k) := congrArg Fin.val ht_eq
      ext
      exact T10_step_mod_inj k r1.val r2.val r1.isLt r2.isLt h5 h2 hT
  · simp [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool]

-- Exact 5-chart prime step observables, stationary rates, and rational Poisson solutions
private def decObs3 (c : Fin 5) (b : Bool) : ℝ :=
  if b then (match c.val with | 3 => 1 | 4 => 2 | _ => 0) else 0

private def decObs5 (c : Fin 5) (b : Bool) : ℝ :=
  if b then (match c.val with | 0 => 1 | _ => 0) else 0

private def decObs7 (c : Fin 5) (b : Bool) : ℝ :=
  if b then (match c.val with | 2 => 1 | _ => 0) else 0

private noncomputable def decPois3 (c : Fin 5) : ℝ :=
  match c.val with
  | 0 => 0 | 1 => 0 | 2 => -(4 / 15 : ℝ) | 3 => (8 / 15 : ℝ) | _ => (3 / 5 : ℝ)

private noncomputable def decPois5 (c : Fin 5) : ℝ :=
  match c.val with
  | 0 => 0 | 1 => -1 | 2 => -(2 / 3 : ℝ) | 3 => -(2 / 3 : ℝ) | _ => -1

private noncomputable def decPois7 (c : Fin 5) : ℝ :=
  match c.val with
  | 0 => 0 | 1 => 0 | 2 => (7 / 15 : ℝ) | 3 => (1 / 15 : ℝ) | _ => (1 / 5 : ℝ)

private noncomputable def decMartDiff3 (c : Fin 5) (b : Bool) : ℝ :=
  (decObs3 c b - (4 / 15 : ℝ)) + decPois3 (decStepChart c b) - decPois3 c

private noncomputable def decMartDiff5 (c : Fin 5) (b : Bool) : ℝ :=
  (decObs5 c b - (1 / 6 : ℝ)) + decPois5 (decStepChart c b) - decPois5 c

private noncomputable def decMartDiff7 (c : Fin 5) (b : Bool) : ℝ :=
  (decObs7 c b - (1 / 30 : ℝ)) + decPois7 (decStepChart c b) - decPois7 c

private lemma decPois_props :
    (∀ c : Fin 5, decMartDiff3 c false + decMartDiff3 c true = 0) ∧
    (∀ c : Fin 5, ∀ b : Bool, |decMartDiff3 c b| ≤ 2) ∧
    (∀ c : Fin 5, |decPois3 c| ≤ 1) ∧
    (∀ c : Fin 5, decMartDiff5 c false + decMartDiff5 c true = 0) ∧
    (∀ c : Fin 5, ∀ b : Bool, |decMartDiff5 c b| ≤ 2) ∧
    (∀ c : Fin 5, |decPois5 c| ≤ 1) ∧
    (∀ c : Fin 5, decMartDiff7 c false + decMartDiff7 c true = 0) ∧
    (∀ c : Fin 5, ∀ b : Bool, |decMartDiff7 c b| ≤ 2) ∧
    (∀ c : Fin 5, |decPois7 c| ≤ 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c; fin_cases c <;> norm_num [decMartDiff3, decObs3, decPois3, decStepChart, decEvenChart, decOddChart, decDigit]
  · intro c b; fin_cases c <;> cases b <;> norm_num [decMartDiff3, decObs3, decPois3, decStepChart, decEvenChart, decOddChart, decDigit]
  · intro c; fin_cases c <;> norm_num [decPois3]
  · intro c; fin_cases c <;> norm_num [decMartDiff5, decObs5, decPois5, decStepChart, decEvenChart, decOddChart, decDigit]
  · intro c b; fin_cases c <;> cases b <;> norm_num [decMartDiff5, decObs5, decPois5, decStepChart, decEvenChart, decOddChart, decDigit]
  · intro c; fin_cases c <;> norm_num [decPois5]
  · intro c; fin_cases c <;> norm_num [decMartDiff7, decObs7, decPois7, decStepChart, decEvenChart, decOddChart, decDigit]
  · intro c b; fin_cases c <;> cases b <;> norm_num [decMartDiff7, decObs7, decPois7, decStepChart, decEvenChart, decOddChart, decDigit]
  · intro c; fin_cases c <;> norm_num [decPois7]

private lemma decObs_step_eq (n : ℕ) :
    (if n % 2 = 1 then (if n % 10 = 9 then (2 : ℝ) else if n % 10 = 3 then 1 else 0) else 0) =
      decObs3 (decChart n) (decide (n % 2 = 1)) ∧
    (if n % 2 = 1 then (if n % 10 = 5 then (1 : ℝ) else 0) else 0) =
      decObs5 (decChart n) (decide (n % 2 = 1)) ∧
    (if n % 2 = 1 then (if n % 10 = 7 then (1 : ℝ) else 0) else 0) =
      decObs7 (decChart n) (decide (n % 2 = 1)) := by
  have h10 : n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 2 ∨ n % 10 = 3 ∨ n % 10 = 4 ∨
      n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 7 ∨ n % 10 = 8 ∨ n % 10 = 9 := by omega
  unfold decObs3 decObs5 decObs7 decChart
  rcases h10 with h | h | h | h | h | h | h | h | h | h <;>
    (have h2 : n % 2 = (n % 10) % 2 := by omega;
     have h5 : n % 5 = (n % 10) % 5 := by omega;
     rw [h] at h2 h5; simp [h, h2, h5])

private lemma treePartialSum_coboundary (obs : Fin 5 → Bool → ℝ) (h_p : Fin 5 → ℝ) (ν : ℝ)
    (k : ℕ) : ∀ (i : ℕ), i ≤ k → ∀ (n : ℕ),
      treePartialSum decStepChart (fun c b => (obs c b - ν) + h_p (decStepChart c b) - h_p c)
        k (decChart n) (T10ParityVec k n) i =
      (∑ t ∈ Finset.range i, obs (decChart (T10^[t] n)) (decide (T10^[t] n % 2 = 1))) -
        ν * (i : ℝ) + h_p (decChart (T10^[i] n)) - h_p (decChart n) := by
  induction k with
  | zero =>
    intro i hi n
    have hi0 : i = 0 := by omega
    subst hi0
    simp [treePartialSum]
  | succ k ih =>
    intro i hi n
    cases i with
    | zero => simp [treePartialSum]
    | succ i' =>
      have hi' : i' ≤ k := by omega
      have htail : (fun j : Fin k => T10ParityVec (k + 1) n j.succ) = T10ParityVec k (T10 n) := by
        ext j; simp only [T10ParityVec, Fin.val_succ, Function.iterate_succ_apply]; rfl
      have h0 : T10ParityVec (k + 1) n 0 = decide (n % 2 = 1) := by
        simp only [T10ParityVec, Fin.val_zero, Function.iterate_zero, id_eq]; rfl
      simp only [treePartialSum, h0, ← T10_chart_step n, htail]
      rw [ih i' hi' (T10 n)]
      have hsum_succ : ∑ t ∈ Finset.range (i' + 1),
            obs (decChart (T10^[t] n)) (decide (T10^[t] n % 2 = 1)) =
          obs (decChart n) (decide (n % 2 = 1)) +
            ∑ t ∈ Finset.range i', obs (decChart (T10^[t] (T10 n))) (decide (T10^[t] (T10 n) % 2 = 1)) := by
        rw [Finset.sum_range_succ', add_comm]
        simp only [Function.iterate_zero, id_eq, Function.iterate_succ_apply]; rfl
      rw [hsum_succ, Function.iterate_succ_apply]
      push_cast; ring

private lemma T10PrimeExp_eq_obs_sum (n i : ℕ) :
    (T10PrimeExp 3 i n : ℝ) = ∑ t ∈ Finset.range i, decObs3 (decChart (T10^[t] n)) (decide (T10^[t] n % 2 = 1)) ∧
    (T10PrimeExp 5 i n : ℝ) = ∑ t ∈ Finset.range i, decObs5 (decChart (T10^[t] n)) (decide (T10^[t] n % 2 = 1)) ∧
    (T10PrimeExp 7 i n : ℝ) = ∑ t ∈ Finset.range i, decObs7 (decChart (T10^[t] n)) (decide (T10^[t] n % 2 = 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold T10PrimeExp; push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← (decObs_step_eq (T10^[t] n)).1]
    split_ifs <;> simp_all
  · unfold T10PrimeExp; push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← (decObs_step_eq (T10^[t] n)).2.1]
    split_ifs <;> simp_all
  · unfold T10PrimeExp; push_cast
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← (decObs_step_eq (T10^[t] n)).2.2]
    split_ifs <;> simp_all

/-- **Unconditional Maximal Azuma Concentration for `T_10` on `Fin (5 * 2^k)` (discharges `hAzuma` in C71):**
For every `K ≥ 0`, with explicit `C_A = 20 * √(K + 4) + 20 > 0`, for every real `N_real ≥ 2` and
integer `k ≥ 1`, the fraction of residues `r : Fin (5 * 2^k)` violating the `C_A √(k log N_real)`
maximal deviation bound on ANY of the four observables `S_10 - μ i`, `u_3 - (4/15) i`,
`u_5 - (1/6) i`, `u_7 - (1/30) i` at any `i ≤ k` is at most `N_real ^ (-K)`. -/
theorem decimal_mod_residue_maximal_azuma {K : ℝ} (hK : 0 ≤ K) :
    let C_A : ℝ := 20 * Real.sqrt (K + 4) + 20
    0 < C_A ∧
    ∀ (N_real : ℝ) (k : ℕ), 2 ≤ N_real → 1 ≤ k →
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
        ((5 * 2 ^ k : ℕ) : ℝ) ≤ N_real ^ (-K) := by
  intro C_A
  have hCA_pos : 0 < C_A := by dsimp only [C_A]; positivity
  refine ⟨hCA_pos, fun N_real k hN2 hk1 => ?_⟩
  intro μ S10 Bad
  have hN_pos : 0 < N_real := by linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hlogN_ge : (16 / 25 : ℝ) ≤ Real.log N_real := by
    have h1 : Real.log 2 ≤ Real.log N_real := Real.log_le_log (by norm_num) hN2
    linarith [Real.log_two_gt_d9]
  have hlogN_pos : 0 < Real.log N_real := by linarith
  have hsqrt_ge : (4 / 5 : ℝ) ≤ Real.sqrt ((k : ℝ) * Real.log N_real) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith
  let θ : ℝ := (C_A / 5) * Real.sqrt ((k : ℝ) * Real.log N_real) - 2
  have hθ_ge : 4 * Real.sqrt (K + 4) * Real.sqrt ((k : ℝ) * Real.log N_real) ≤ θ := by
    dsimp only [θ, C_A]; linarith
  have hθ_pos : 0 < θ := lt_of_lt_of_le (by positivity) hθ_ge
  have hlog105_le5 : Real.log 3 + Real.log 5 + Real.log 7 ≤ 5 := by
    have h1 : Real.log 3 + Real.log 5 + Real.log 7 = Real.log 105 := by
      rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
      norm_num
    have h2 : Real.log 105 ≤ Real.log ((2 : ℝ) ^ (7 : ℕ)) :=
      Real.log_le_log (by norm_num) (by norm_num)
    rw [Real.log_pow] at h2
    push_cast at h2
    linarith [Real.log_two_lt_d9]
  let Φ : Fin (5 * 2 ^ k) → Fin 5 × (Fin k → Bool) := fun r => (decChart r.val, T10ParityVec k r.val)
  have hΦ_bij := T10_parity_bijective k
  let BadPair3 : Fin 5 × (Fin k → Bool) → Prop := fun p =>
    ∃ i ≤ k, θ < |treePartialSum decStepChart decMartDiff3 k p.1 p.2 i|
  let BadPair5 : Fin 5 × (Fin k → Bool) → Prop := fun p =>
    ∃ i ≤ k, θ < |treePartialSum decStepChart decMartDiff5 k p.1 p.2 i|
  let BadPair7 : Fin 5 × (Fin k → Bool) → Prop := fun p =>
    ∃ i ≤ k, θ < |treePartialSum decStepChart decMartDiff7 k p.1 p.2 i|
  have hBad_imp : ∀ r : Fin (5 * 2 ^ k), Bad r → BadPair3 (Φ r) ∨ BadPair5 (Φ r) ∨ BadPair7 (Φ r) := by
    intro r hr
    by_contra hnone
    dsimp only [BadPair3, BadPair5, BadPair7, Φ] at hnone
    push Not at hnone
    obtain ⟨h3, h5, h7⟩ := hnone
    obtain ⟨i, hik, hviol⟩ := hr
    have hbd3 : |(T10PrimeExp 3 i r.val : ℝ) - (4 / 15 : ℝ) * (i : ℝ)| ≤ (C_A / 5) * Real.sqrt ((k : ℝ) * Real.log N_real) := by
      have hcob := treePartialSum_coboundary decObs3 decPois3 (4 / 15) k i hik r.val
      rw [← (T10PrimeExp_eq_obs_sum r.val i).1] at hcob
      have hcob' : treePartialSum decStepChart decMartDiff3 k (decChart r.val) (T10ParityVec k r.val) i =
          (T10PrimeExp 3 i r.val : ℝ) - (4 / 15 : ℝ) * (i : ℝ) +
          decPois3 (decChart (T10^[i] r.val)) - decPois3 (decChart r.val) := hcob
      have hm_le : |treePartialSum decStepChart decMartDiff3 k (decChart r.val) (T10ParityVec k r.val) i| ≤ θ :=
        h3 i hik
      have hp1 : |decPois3 (decChart (T10^[i] r.val))| ≤ 1 := decPois_props.2.2.1 _
      have hp2 : |decPois3 (decChart r.val)| ≤ 1 := decPois_props.2.2.1 _
      have hsp : (T10PrimeExp 3 i r.val : ℝ) - (4 / 15 : ℝ) * (i : ℝ) =
          treePartialSum decStepChart decMartDiff3 k (decChart r.val) (T10ParityVec k r.val) i -
          decPois3 (decChart (T10^[i] r.val)) + decPois3 (decChart r.val) := by linarith
      rw [hsp]
      have htri := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hm_le hp1)) hp2)
      dsimp only [θ] at htri; linarith
    have hbd5 : |(T10PrimeExp 5 i r.val : ℝ) - (1 / 6 : ℝ) * (i : ℝ)| ≤ (C_A / 5) * Real.sqrt ((k : ℝ) * Real.log N_real) := by
      have hcob := treePartialSum_coboundary decObs5 decPois5 (1 / 6) k i hik r.val
      rw [← (T10PrimeExp_eq_obs_sum r.val i).2.1] at hcob
      have hcob' : treePartialSum decStepChart decMartDiff5 k (decChart r.val) (T10ParityVec k r.val) i =
          (T10PrimeExp 5 i r.val : ℝ) - (1 / 6 : ℝ) * (i : ℝ) +
          decPois5 (decChart (T10^[i] r.val)) - decPois5 (decChart r.val) := hcob
      have hm_le : |treePartialSum decStepChart decMartDiff5 k (decChart r.val) (T10ParityVec k r.val) i| ≤ θ :=
        h5 i hik
      have hp1 : |decPois5 (decChart (T10^[i] r.val))| ≤ 1 := decPois_props.2.2.2.2.2.1 _
      have hp2 : |decPois5 (decChart r.val)| ≤ 1 := decPois_props.2.2.2.2.2.1 _
      have hsp : (T10PrimeExp 5 i r.val : ℝ) - (1 / 6 : ℝ) * (i : ℝ) =
          treePartialSum decStepChart decMartDiff5 k (decChart r.val) (T10ParityVec k r.val) i -
          decPois5 (decChart (T10^[i] r.val)) + decPois5 (decChart r.val) := by linarith
      rw [hsp]
      have htri := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hm_le hp1)) hp2)
      dsimp only [θ] at htri; linarith
    have hbd7 : |(T10PrimeExp 7 i r.val : ℝ) - (1 / 30 : ℝ) * (i : ℝ)| ≤ (C_A / 5) * Real.sqrt ((k : ℝ) * Real.log N_real) := by
      have hcob := treePartialSum_coboundary decObs7 decPois7 (1 / 30) k i hik r.val
      rw [← (T10PrimeExp_eq_obs_sum r.val i).2.2] at hcob
      have hcob' : treePartialSum decStepChart decMartDiff7 k (decChart r.val) (T10ParityVec k r.val) i =
          (T10PrimeExp 7 i r.val : ℝ) - (1 / 30 : ℝ) * (i : ℝ) +
          decPois7 (decChart (T10^[i] r.val)) - decPois7 (decChart r.val) := hcob
      have hm_le : |treePartialSum decStepChart decMartDiff7 k (decChart r.val) (T10ParityVec k r.val) i| ≤ θ :=
        h7 i hik
      have hp1 : |decPois7 (decChart (T10^[i] r.val))| ≤ 1 := decPois_props.2.2.2.2.2.2.2.2 _
      have hp2 : |decPois7 (decChart r.val)| ≤ 1 := decPois_props.2.2.2.2.2.2.2.2 _
      have hsp : (T10PrimeExp 7 i r.val : ℝ) - (1 / 30 : ℝ) * (i : ℝ) =
          treePartialSum decStepChart decMartDiff7 k (decChart r.val) (T10ParityVec k r.val) i -
          decPois7 (decChart (T10^[i] r.val)) + decPois7 (decChart r.val) := by linarith
      rw [hsp]
      have htri := (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add hm_le hp1)) hp2)
      dsimp only [θ] at htri; linarith
    have hbdS : |S10 r.val i - μ * (i : ℝ)| ≤ C_A * Real.sqrt ((k : ℝ) * Real.log N_real) := by
      have hlin : S10 r.val i - μ * (i : ℝ) =
          ((T10PrimeExp 3 i r.val : ℝ) - (4 / 15 : ℝ) * (i : ℝ)) * Real.log 3 +
          ((T10PrimeExp 5 i r.val : ℝ) - (1 / 6 : ℝ) * (i : ℝ)) * Real.log 5 +
          ((T10PrimeExp 7 i r.val : ℝ) - (1 / 30 : ℝ) * (i : ℝ)) * Real.log 7 := by
        dsimp only [S10, μ]; ring
      rw [hlin]
      have hln3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
      have hln5 : 0 ≤ Real.log 5 := Real.log_nonneg (by norm_num)
      have hln7 : 0 ≤ Real.log 7 := Real.log_nonneg (by norm_num)
      have htri : |((T10PrimeExp 3 i r.val : ℝ) - (4 / 15 : ℝ) * (i : ℝ)) * Real.log 3 +
            ((T10PrimeExp 5 i r.val : ℝ) - (1 / 6 : ℝ) * (i : ℝ)) * Real.log 5 +
            ((T10PrimeExp 7 i r.val : ℝ) - (1 / 30 : ℝ) * (i : ℝ)) * Real.log 7| ≤
          |((T10PrimeExp 3 i r.val : ℝ) - (4 / 15 : ℝ) * (i : ℝ)) * Real.log 3| +
          |((T10PrimeExp 5 i r.val : ℝ) - (1 / 6 : ℝ) * (i : ℝ)) * Real.log 5| +
          |((T10PrimeExp 7 i r.val : ℝ) - (1 / 30 : ℝ) * (i : ℝ)) * Real.log 7| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hln3, abs_of_nonneg hln5, abs_of_nonneg hln7] at htri
      have h1 := mul_le_mul_of_nonneg_right hbd3 hln3
      have h2 := mul_le_mul_of_nonneg_right hbd5 hln5
      have h3' := mul_le_mul_of_nonneg_right hbd7 hln7
      have h4 := mul_le_mul_of_nonneg_left hlog105_le5 (show 0 ≤ (C_A / 5) * Real.sqrt ((k : ℝ) * Real.log N_real) by positivity)
      linarith
    have h5le : (C_A / 5) * Real.sqrt ((k : ℝ) * Real.log N_real) ≤ C_A * Real.sqrt ((k : ℝ) * Real.log N_real) := by
      have : 0 ≤ C_A * Real.sqrt ((k : ℝ) * Real.log N_real) := by positivity
      linarith
    rcases hviol with hS | h3' | h5' | h7'
    · linarith
    · linarith
    · linarith
    · linarith
  -- Transfer via bijection `Φ` and bound each of the 3 observables using `maximal_azuma_hoeffding_binary_tree`
  have hcard_pair : ∀ (d : Fin 5 → Bool → ℝ),
      (∀ c, d c false + d c true = 0) → (∀ c b, |d c b| ≤ 2) →
      (((@Finset.filter (Fin 5 × (Fin k → Bool))
          (fun p => ∃ i ≤ k, θ < |treePartialSum decStepChart d k p.1 p.2 i|)
          (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) / ((5 * 2 ^ k : ℕ) : ℝ) ≤
        2 * Real.exp (-(θ ^ 2 / (8 * (k : ℝ)))) := by
    intro d hdz hdb
    let Sp : Fin 5 → Finset (Fin k → Bool) := fun c =>
      @Finset.filter (Fin k → Bool) (fun w => ∃ i ≤ k, θ < |treePartialSum decStepChart d k c w i|)
        (Classical.decPred _) Finset.univ
    have hcard_eq : (@Finset.filter (Fin 5 × (Fin k → Bool))
          (fun p => ∃ i ≤ k, θ < |treePartialSum decStepChart d k p.1 p.2 i|)
          (Classical.decPred _) Finset.univ).card = ∑ c : Fin 5, (Sp c).card := by
      have h1 : @Finset.filter (Fin 5 × (Fin k → Bool))
            (fun p => ∃ i ≤ k, θ < |treePartialSum decStepChart d k p.1 p.2 i|)
            (Classical.decPred _) Finset.univ =
          (Finset.univ : Finset (Fin 5)).biUnion (fun c => (Sp c).image (fun w => (c, w))) := by
        ext ⟨c, w⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image, Sp]
        constructor
        · intro h; exact ⟨c, w, h, rfl⟩
        · rintro ⟨c', w', hw', heq⟩
          cases heq; exact hw'
      rw [h1, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun c _ => Finset.card_image_of_injective _ fun w1 w2 h => by
          simpa using congrArg Prod.snd h
      · intro c1 _ c2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hp1
        obtain ⟨_, _, hEq⟩ := Finset.mem_image.mp hp2
        exact hne (congrArg Prod.fst hEq).symm
    rw [hcard_eq, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Nat.cast_ofNat]
    have hsum_le : ∑ c : Fin 5, ((Sp c).card : ℝ) / ((2 : ℝ) ^ k) ≤
        ∑ _c : Fin 5, (2 * Real.exp (-(θ ^ 2 / (8 * (k : ℝ))))) := by
      refine Finset.sum_le_sum fun c _ => ?_
      have h := maximal_azuma_hoeffding_binary_tree decStepChart d (by norm_num : (0 : ℝ) < 2)
        hθ_pos hdz hdb k hk1 c
      simpa [Sp, show (2 : ℝ) * (2 : ℝ) ^ (2 : ℕ) * (k : ℝ) = 8 * (k : ℝ) by ring] using h
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hsum_le
    have hsum_div : (∑ c : Fin 5, ((Sp c).card : ℝ)) / (2 : ℝ) ^ k =
        ∑ c : Fin 5, ((Sp c).card : ℝ) / (2 : ℝ) ^ k := by
      simp_rw [div_eq_mul_inv, Finset.sum_mul]
    rw [← hsum_div] at hsum_le
    have hdiv5 : (∑ c : Fin 5, ((Sp c).card : ℝ)) / (5 * (2 : ℝ) ^ k) =
        ((∑ c : Fin 5, ((Sp c).card : ℝ)) / (2 : ℝ) ^ k) / 5 := by ring
    rw [hdiv5]
    linarith
  have hcard_bad : ((@Finset.filter (Fin (5 * 2 ^ k)) Bad (Classical.decPred _) Finset.univ).card : ℝ) ≤
      ((@Finset.filter (Fin 5 × (Fin k → Bool)) BadPair3 (Classical.decPred _) Finset.univ).card : ℝ) +
      ((@Finset.filter (Fin 5 × (Fin k → Bool)) BadPair5 (Classical.decPred _) Finset.univ).card : ℝ) +
      ((@Finset.filter (Fin 5 × (Fin k → Bool)) BadPair7 (Classical.decPred _) Finset.univ).card : ℝ) := by
    have hsub : (@Finset.filter (Fin (5 * 2 ^ k)) Bad (Classical.decPred _) Finset.univ).image Φ ⊆
        @Finset.filter (Fin 5 × (Fin k → Bool)) BadPair3 (Classical.decPred _) Finset.univ ∪
        (@Finset.filter (Fin 5 × (Fin k → Bool)) BadPair5 (Classical.decPred _) Finset.univ ∪
         @Finset.filter (Fin 5 × (Fin k → Bool)) BadPair7 (Classical.decPred _) Finset.univ) := by
      intro p hp
      obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hBad_imp r hr
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hΦ_bij.1] at h1
    have h2 := h1.trans (Finset.card_union_le _ _)
    have h3 := h2.trans (Nat.add_le_add_left (Finset.card_union_le _ _) _)
    have h4 : (@Finset.filter (Fin (5 * 2 ^ k)) Bad (Classical.decPred _) Finset.univ).card ≤
        (@Finset.filter (Fin 5 × (Fin k → Bool)) BadPair3 (Classical.decPred _) Finset.univ).card +
        (@Finset.filter (Fin 5 × (Fin k → Bool)) BadPair5 (Classical.decPred _) Finset.univ).card +
        (@Finset.filter (Fin 5 × (Fin k → Bool)) BadPair7 (Classical.decPred _) Finset.univ).card := by
      omega
    exact_mod_cast h4
  have hdiv_all := div_le_div_of_nonneg_right hcard_bad (by positivity : (0 : ℝ) ≤ ((5 * 2 ^ k : ℕ) : ℝ))
  rw [add_div, add_div] at hdiv_all
  have h3_le := hcard_pair decMartDiff3 decPois_props.1 decPois_props.2.1
  have h5_le := hcard_pair decMartDiff5 decPois_props.2.2.2.1 decPois_props.2.2.2.2.1
  have h7_le := hcard_pair decMartDiff7 decPois_props.2.2.2.2.2.2.1 decPois_props.2.2.2.2.2.2.2.1
  have hexp_bound : 6 * Real.exp (-(θ ^ 2 / (8 * (k : ℝ)))) ≤ N_real ^ (-K) := by
    have hθsq : 16 * (K + 4) * ((k : ℝ) * Real.log N_real) ≤ θ ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hθ_ge 2
      have hsq : (4 * Real.sqrt (K + 4) * Real.sqrt ((k : ℝ) * Real.log N_real)) ^ 2 =
          16 * (K + 4) * ((k : ℝ) * Real.log N_real) := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by positivity)]; ring
      linarith
    have hratio : 2 * (K + 4) * Real.log N_real ≤ θ ^ 2 / (8 * (k : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hexp_le : Real.exp (-(θ ^ 2 / (8 * (k : ℝ)))) ≤ N_real ^ (-(2 * (K + 4))) := by
      rw [Real.rpow_def_of_pos hN_pos]
      apply Real.exp_le_exp.mpr
      linarith
    have hN_pow : N_real ^ (-(2 * (K + 4))) ≤ (1 / 256 : ℝ) * N_real ^ (-K) := by
      have hsplit : N_real ^ (-(2 * (K + 4))) = N_real ^ (-K - 8) * N_real ^ (-K) := by
        rw [← Real.rpow_add hN_pos]; congr 1; ring
      have h8 : N_real ^ (-K - 8) ≤ (2 : ℝ) ^ (-8 : ℝ) := by
        have h1 : N_real ^ (-K - 8) ≤ N_real ^ (-8 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        have h2 : N_real ^ (-8 : ℝ) ≤ (2 : ℝ) ^ (-8 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos (by norm_num) hN2 (by norm_num)
        exact h1.trans h2
      have h2m8 : (2 : ℝ) ^ (-8 : ℝ) = (1 / 256 : ℝ) := by
        rw [show (-8 : ℝ) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]; norm_num
      rw [hsplit]
      exact mul_le_mul_of_nonneg_right (h2m8 ▸ h8) (Real.rpow_pos_of_pos hN_pos _).le
    have hN_nn : 0 ≤ N_real ^ (-K) := (Real.rpow_pos_of_pos hN_pos _).le
    linarith [mul_le_mul_of_nonneg_left (hexp_le.trans hN_pow) (by norm_num : (0 : ℝ) ≤ 6)]
  linarith

/-! ## 3. Unconditional Theorem 1(c) on `(X, 2X]` with Moving Target `(log n)^290` and Centered Clock -/

private lemma T10_ge_half (x : ℕ) : (x : ℝ) / 2 ≤ (T10 x : ℝ) := by
  unfold T10
  by_cases hev : x % 2 = 0
  · simp only [hev, ↓reduceIte]
    have h : 2 * (x / 2) = x := by omega
    have hr : (2 : ℝ) * ((x / 2 : ℕ) : ℝ) = (x : ℝ) := by exact_mod_cast h
    linarith
  · simp only [hev, ↓reduceIte]
    have hd : 1 ≤ x % 10 := by omega
    have hm : x + 1 ≤ (x % 10) * x + 1 := Nat.add_le_add_right (Nat.le_mul_of_pos_left x hd) 1
    have h2 : x ≤ 2 * (((x % 10) * x + 1) / 2) := by omega
    have hr : (x : ℝ) ≤ 2 * ((((x % 10) * x + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h2
    linarith

private lemma decimal_concrete_spectral_guard :
    Real.exp ((27 / 250 : ℝ) * (1 / 10 ^ 7 : ℝ)) * ((barrierRNum : ℝ) / (barrierRDen : ℝ)) ≤
      (2 : ℝ) ^ (-(51725 / 10 ^ 7 : ℝ)) := by
  have hlogR := decimal_stationary_rates_and_log_R_bounds.2.2.2.2.2
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hln2_lo : (69 / 100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hR_pos : (0 : ℝ) < (barrierRNum : ℝ) / (barrierRDen : ℝ) := by
    unfold barrierRNum barrierRDen; norm_num
  have hlogR_lt : Real.log ((barrierRNum : ℝ) / (barrierRDen : ℝ)) < -((517263 : ℝ) / 10 ^ 8) * Real.log 2 := by
    unfold Real.logb at hlogR
    rw [← neg_div, lt_div_iff₀ hln2_pos] at hlogR
    linarith
  have hsum_le : (27 / 250 : ℝ) * (1 / 10 ^ 7 : ℝ) + Real.log ((barrierRNum : ℝ) / (barrierRDen : ℝ)) ≤
      -(51725 / 10 ^ 7 : ℝ) * Real.log 2 := by
    nlinarith [hlogR_lt, hln2_lo]
  have hexp := Real.exp_le_exp.mpr hsum_le
  rw [Real.exp_add, Real.exp_log hR_pos] at hexp
  rwa [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm (Real.log 2)]

set_option maxHeartbeats 600000 in
/-- **Theorem 1(c) Unconditional Moving-Target Polylogarithmic Descent and Centered Clock for `T_10`
(Paper 4, Theorem 1(c)):**
Unconditional pure-kernel formalization with ZERO `(T)` assumption and ZERO external `hAzuma`
hypothesis. With `μ = (1/30) log(3^8 · 5^5 · 7 / 2^{30})`, there exist explicit `d > 0`,
`C_exc > 0`, `C_traj > 0`, `C_clk > 0`, and `X0 ≥ 16` such that for every integer `X ≥ X0`
(writing `N = log X`), all but at most `C_exc · X / N^d` integers `n ∈ (X, 2X]` reach
`[1, (log n)^{290}]` at first-passage time `τ` satisfying:
1. `(log n)^{290} / 4 ≤ T_10^[τ] n ≤ (log n)^{290}` and `∀ j < τ, (log n)^{290} < T_10^[j] n`;
2. `∀ j ≤ τ, |log(T_10^[j] n) - (log n + μ j)| ≤ C_traj √(N log N)`;
3. `|τ - (log n - 290 log log n) / (-μ)| ≤ C_clk √(N log N)`. -/
theorem thm1c_unconditional_decimal_polylog_clock :
    let μ : ℝ := (4 / 15 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 + (1 / 30 : ℝ) * Real.log 7 - Real.log 2
    ∃ (d C_exc C_traj C_clk X0 : ℝ),
      0 < d ∧ 0 < C_exc ∧ 0 < C_traj ∧ 0 < C_clk ∧ 16 ≤ X0 ∧
      ∀ (X : ℕ), X0 ≤ (X : ℝ) →
        let N : ℝ := Real.log (X : ℝ)
        let Good : ℕ → Prop := fun n =>
          let y : ℝ := (Real.log (n : ℝ)) ^ (290 : ℕ)
          ∃ τ : ℕ,
            ((T10^[τ] n : ℕ) : ℝ) ≤ y ∧
            y / 4 ≤ ((T10^[τ] n : ℕ) : ℝ) ∧
            (∀ j < τ, y < ((T10^[j] n : ℕ) : ℝ)) ∧
            (∀ j ≤ τ, |Real.log ((T10^[j] n : ℕ) : ℝ) - (Real.log (n : ℝ) + μ * (j : ℝ))| ≤
              C_traj * Real.sqrt (N * Real.log N)) ∧
            |(τ : ℝ) - (Real.log (n : ℝ) - 290 * Real.log (Real.log (n : ℝ))) / (-μ)| ≤
              C_clk * Real.sqrt (N * Real.log N)
        (((@Finset.filter ℕ (fun n => ¬ Good n) (Classical.decPred _) (Finset.Ioc X (2 * X))).card : ℕ) : ℝ) ≤
          C_exc * (X : ℝ) / N ^ d := by
  intro μ
  have hmu_eq : μ = (1 / 30 : ℝ) * Real.log (((3 ^ 8 * 5 ^ 5 * 7 : ℕ) : ℝ) / (2 ^ 30 : ℝ)) := by
    have h1 : (((3 ^ 8 * 5 ^ 5 * 7 : ℕ) : ℝ) / (2 ^ 30 : ℝ)) =
        ((3 : ℝ) ^ (8 : ℕ) * (5 : ℝ) ^ (5 : ℕ) * (7 : ℝ)) / (2 : ℝ) ^ (30 : ℕ) := by push_cast; ring
    dsimp only [μ]
    rw [h1, Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow]
    push_cast; ring
  have hmu_bd := decimal_stationary_rates_and_log_R_bounds.2.2.2.1
  rw [← hmu_eq] at hmu_bd
  have hneg_mu_pos : 0 < -μ := by linarith [hmu_bd.2]
  have hlam : (0 : ℝ) < (1 / 10 ^ 7 : ℝ) := by norm_num
  have hlam_lt : (1 / 10 ^ 7 : ℝ) < -μ := by linarith [hmu_bd.2]
  have hσ : (0 : ℝ) < (51725 / 10 ^ 7 : ℝ) := by norm_num
  have hB : 3 / (2 * (51725 / 10 ^ 7 : ℝ)) < (290 : ℝ) := by norm_num
  obtain ⟨hCA_pos, hAzuma⟩ := decimal_mod_residue_maximal_azuma (K := 5) (by norm_num)
  obtain ⟨F, C_exc1, C_exc2, C_traj, C_clk_old, X0_old, hBF, hCexc1, hCexc2, hCtraj, _, hX0_16,
      _, hmain_old⟩ :=
    thm1c_decimal_polylog_trajectory_and_clock hlam hlam_lt hσ hB (by norm_num : (0 : ℝ) ≤ 5)
      hCA_pos decimal_concrete_spectral_guard hAzuma
  let d : ℝ := 1 / 80000
  have hd_pos : 0 < d := by norm_num
  let C_log : ℝ := (120000 : ℝ) ^ (3 / 2 : ℝ)
  have hClog_pos : 0 < C_log := by positivity
  let C_exc : ℝ := C_exc1 + C_exc2 * C_log + 1
  have hCexc_pos : 0 < C_exc := by positivity
  let C_clk : ℝ := (C_traj + Real.log 4) / (-μ) + 1
  have hCclk_pos : 0 < C_clk := by
    have hln4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    have : 0 ≤ (C_traj + Real.log 4) / (-μ) := div_nonneg (by linarith) hneg_mu_pos.le
    dsimp only [C_clk]; linarith
  -- Choose `X0` large enough that `N ≥ 16`, `log N ≥ 1`, and `(log (2 X))^290 < X`
  let X0 : ℝ := max X0_old (max (Real.exp 16) (Real.exp (20000 : ℝ)))
  have hX0_ge16 : 16 ≤ X0 := le_trans hX0_16 (le_max_left _ _)
  refine ⟨d, C_exc, C_traj, C_clk, X0, hd_pos, hCexc_pos, hCtraj, hCclk_pos, hX0_ge16, ?_⟩
  intro X hX N Good
  have hX_old : X0_old ≤ (X : ℝ) := le_trans (le_max_left _ _) hX
  have hX_e20k : Real.exp (20000 : ℝ) ≤ (X : ℝ) := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hX_e20k
  have hN_ge20k : (20000 : ℝ) ≤ N := by
    have h := Real.log_le_log (Real.exp_pos 20000) hX_e20k
    rwa [Real.log_exp] at h
  have hN_pos : 0 < N := by linarith
  have hN_gt1 : 1 < N := by linarith
  have hlogN_ge1 : 1 ≤ Real.log N := by
    have h := Real.log_le_log (Real.exp_pos 1) (le_trans (Real.exp_one_lt_d9.le.trans (by norm_num)) hN_ge20k)
    rwa [Real.log_exp] at h
  have hsqrt_ge1 : 1 ≤ Real.sqrt (N * Real.log N) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]
    nlinarith
  have h2N_pow_lt_X : (2 * N) ^ (290 : ℕ) < (X : ℝ) := by
    have h290_lt : (290 : ℝ) * Real.log (2 * N) < N := by
      have hlog_step : Real.log (2 * N) ≤ Real.log (20000 : ℝ) + (2 * N / 20000 - 1) := by
        have h1 : Real.log (2 * N) = Real.log 20000 + Real.log (2 * N / 20000) := by
          rw [← Real.log_mul (by norm_num) (by positivity)]
          congr 1; ring
        rw [h1]
        linarith [Real.log_le_sub_one_of_pos (show 0 < 2 * N / 20000 by positivity)]
      have hlog20k : Real.log (20000 : ℝ) ≤ 11 := by
        have h1 : (20000 : ℝ) ≤ (2 : ℝ) ^ (15 : ℕ) := by norm_num
        have h2 := Real.log_le_log (by norm_num) h1
        rw [Real.log_pow] at h2; push_cast at h2
        linarith [Real.log_two_lt_d9]
      linarith
    have hexp := Real.exp_lt_exp.mpr h290_lt
    have hpow_log : (290 : ℝ) * Real.log (2 * N) = Real.log ((2 * N) ^ (290 : ℕ)) := by
      rw [Real.log_pow]; norm_num
    rw [Real.exp_log hX_pos, hpow_log, Real.exp_log (by positivity)] at hexp
    exact hexp
  -- Apply fixed-target `thm1c_decimal_polylog_trajectory_and_clock` on `[X, 2X)`
  have hold := hmain_old X hX_old
  let GoodOld : ℕ → Prop := fun n =>
    ∃ τ : ℕ,
      ((T10^[τ] n : ℕ) : ℝ) ≤ N ^ (290 : ℝ) ∧
      N ^ (290 : ℝ) / 4 ≤ ((T10^[τ] n : ℕ) : ℝ) ∧
      (∀ j < τ, N ^ (290 : ℝ) < ((T10^[j] n : ℕ) : ℝ)) ∧
      (∀ j ≤ τ, |Real.log ((T10^[j] n : ℕ) : ℝ) - (Real.log (n : ℝ) + μ * (j : ℝ))| ≤
        C_traj * Real.sqrt (N * Real.log N)) ∧
      |(τ : ℝ) - (1 / (-μ)) * Real.log (n : ℝ)| ≤ C_clk_old * Real.sqrt (N * Real.log N)
  have hGood_imp : ∀ n : ℕ, X < n → n < 2 * X → GoodOld n → Good n := by
    intro n hXn hn2X ⟨τ_fix, hτ_le, _, _, htraj_fix, _⟩
    have hn_gt_X : (X : ℝ) < (n : ℝ) := by exact_mod_cast hXn
    have hn_le_2X : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn2X.le
    have hn_pos : (0 : ℝ) < (n : ℝ) := lt_trans hX_pos hn_gt_X
    have hlogn_gt_N : N < Real.log (n : ℝ) := Real.log_lt_log hX_pos hn_gt_X
    have hlogn_pos : 0 < Real.log (n : ℝ) := lt_trans hN_pos hlogn_gt_N
    have hlogn_le_2N : Real.log (n : ℝ) ≤ 2 * N := by
      have h1 := Real.log_le_log hn_pos hn_le_2X
      rw [Real.log_mul (by norm_num) hX_pos.ne'] at h1
      linarith [Real.log_two_lt_d9]
    let y : ℝ := (Real.log (n : ℝ)) ^ (290 : ℕ)
    have hy_gt_NB : N ^ (290 : ℝ) < y := by
      dsimp only [y]
      rw [show (290 : ℝ) = ((290 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact pow_lt_pow_left₀ hlogn_gt_N hN_pos.le (by decide)
    have hy_pos : 0 < y := by positivity
    have hy_lt_n : y < (n : ℝ) := by
      have h1 : y ≤ (2 * N) ^ (290 : ℕ) := pow_le_pow_left₀ hlogn_pos.le hlogn_le_2N 290
      exact h1.trans_lt (h2N_pow_lt_X.trans hn_gt_X)
    have hex : ∃ j : ℕ, ((T10^[j] n : ℕ) : ℝ) ≤ y := ⟨τ_fix, hτ_le.trans hy_gt_NB.le⟩
    classical
    let τ : ℕ := Nat.find hex
    have hτ_hit : ((T10^[τ] n : ℕ) : ℝ) ≤ y := Nat.find_spec hex
    have hτ_min : ∀ j < τ, y < ((T10^[j] n : ℕ) : ℝ) := fun j hj => not_le.mp (Nat.find_min hex hj)
    have hτ_le_fix : τ ≤ τ_fix := Nat.find_min' hex (hτ_le.trans hy_gt_NB.le)
    have hτ_ge1 : 1 ≤ τ := by
      by_contra h0
      have hτ0 : τ = 0 := by omega
      rw [hτ0, Function.iterate_zero, id_eq] at hτ_hit
      linarith
    have hτ_over : y / 4 ≤ ((T10^[τ] n : ℕ) : ℝ) := by
      have hprev : y < ((T10^[τ - 1] n : ℕ) : ℝ) := hτ_min (τ - 1) (by omega)
      have hstep := T10_ge_half (T10^[τ - 1] n)
      have heq : T10 (T10^[τ - 1] n) = T10^[τ] n := by
        have hτeq : τ = (τ - 1) + 1 := by omega
        conv_rhs => rw [hτeq, Function.iterate_succ_apply']
      rw [heq] at hstep
      linarith
    have htraj_τ : ∀ j ≤ τ, |Real.log ((T10^[j] n : ℕ) : ℝ) - (Real.log (n : ℝ) + μ * (j : ℝ))| ≤
        C_traj * Real.sqrt (N * Real.log N) := fun j hj => htraj_fix j (le_trans hj hτ_le_fix)
    have hclk_τ : |(τ : ℝ) - (Real.log (n : ℝ) - 290 * Real.log (Real.log (n : ℝ))) / (-μ)| ≤
        C_clk * Real.sqrt (N * Real.log N) := by
      have h1 := htraj_τ τ le_rfl
      have hlogy : Real.log y = 290 * Real.log (Real.log (n : ℝ)) := by
        dsimp only [y]; rw [Real.log_pow]; norm_num
      have hlog_Tτ_lo : Real.log y - Real.log 4 ≤ Real.log ((T10^[τ] n : ℕ) : ℝ) := by
        have h := Real.log_le_log (by positivity) hτ_over
        rwa [Real.log_div hy_pos.ne' (by norm_num)] at h
      have hlog_Tτ_hi : Real.log ((T10^[τ] n : ℕ) : ℝ) ≤ Real.log y :=
        Real.log_le_log (by linarith) hτ_hit
      have hlog_err : |Real.log ((T10^[τ] n : ℕ) : ℝ) - 290 * Real.log (Real.log (n : ℝ))| ≤ Real.log 4 := by
        rw [← hlogy, abs_le]; constructor <;> linarith
      have hcomb : |(-μ) * (τ : ℝ) - (Real.log (n : ℝ) - 290 * Real.log (Real.log (n : ℝ)))| ≤
          (C_traj + Real.log 4) * Real.sqrt (N * Real.log N) := by
        have hsp : (-μ) * (τ : ℝ) - (Real.log (n : ℝ) - 290 * Real.log (Real.log (n : ℝ))) =
            (Real.log ((T10^[τ] n : ℕ) : ℝ) - (Real.log (n : ℝ) + μ * (τ : ℝ))) -
            (Real.log ((T10^[τ] n : ℕ) : ℝ) - 290 * Real.log (Real.log (n : ℝ))) := by ring
        rw [hsp]
        have htri := (abs_sub _ _).trans (add_le_add h1 hlog_err)
        have hln4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        nlinarith [htri, hsqrt_ge1]
      have hdiv : (τ : ℝ) - (Real.log (n : ℝ) - 290 * Real.log (Real.log (n : ℝ))) / (-μ) =
          ((-μ) * (τ : ℝ) - (Real.log (n : ℝ) - 290 * Real.log (Real.log (n : ℝ)))) / (-μ) := by
        symm; rw [sub_div, mul_div_cancel_left₀ _ hneg_mu_pos.ne']
      rw [hdiv, abs_div, abs_of_pos hneg_mu_pos]
      have hle1 := div_le_div_of_nonneg_right hcomb hneg_mu_pos.le
      have hle2 : ((C_traj + Real.log 4) * Real.sqrt (N * Real.log N)) / (-μ) ≤
          C_clk * Real.sqrt (N * Real.log N) := by
        dsimp only [C_clk]
        have : ((C_traj + Real.log 4) * Real.sqrt (N * Real.log N)) / (-μ) =
            ((C_traj + Real.log 4) / (-μ)) * Real.sqrt (N * Real.log N) := by ring
        rw [this]
        nlinarith [Real.sqrt_nonneg (N * Real.log N)]
      exact hle1.trans hle2
    exact ⟨τ, hτ_hit, hτ_over, hτ_min, htraj_τ, hclk_τ⟩
  -- Compare exception set on `(X, 2X]` with exception set on `[X, 2X)` plus `{2X}`
  have hsub : @Finset.filter ℕ (fun n => ¬ Good n) (Classical.decPred _) (Finset.Ioc X (2 * X)) ⊆
      @Finset.filter ℕ (fun n => ¬ GoodOld n) (Classical.decPred _) (Finset.Ico X (2 * X)) ∪ {2 * X} := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton] at hn ⊢
    by_cases h2X : n = 2 * X
    · right; exact h2X
    · left
      refine ⟨⟨by omega, by omega⟩, fun hgo => hn.2 (hGood_imp n hn.1.1 (by omega) hgo)⟩
  have hcard_le : (((@Finset.filter ℕ (fun n => ¬ Good n) (Classical.decPred _) (Finset.Ioc X (2 * X))).card : ℕ) : ℝ) ≤
      (C_exc1 * N ^ ((4 : ℝ) - 5) +
        C_exc2 * N ^ ((3 / 2 : ℝ) - 290 * (51725 / 10 ^ 7 : ℝ)) * (Real.log N) ^ ((3 / 2 : ℝ))) * (X : ℝ) + 1 := by
    have h1 : (@Finset.filter ℕ (fun n => ¬ Good n) (Classical.decPred _) (Finset.Ioc X (2 * X))).card ≤
        (@Finset.filter ℕ (fun n => ¬ GoodOld n) (Classical.decPred _) (Finset.Ico X (2 * X))).card + 1 := by
      have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      simpa using this
    have h2 : (((@Finset.filter ℕ (fun n => ¬ Good n) (Classical.decPred _) (Finset.Ioc X (2 * X))).card : ℕ) : ℝ) ≤
        (((@Finset.filter ℕ (fun n => ¬ GoodOld n) (Classical.decPred _) (Finset.Ico X (2 * X))).card : ℕ) : ℝ) + 1 := by
      exact_mod_cast h1
    linarith [h2, hold]
  -- Bound each term by `C * X / N^d` (`d = 1 / 80000`)
  have hterm1 : N ^ ((4 : ℝ) - 5) ≤ N ^ (-d) :=
    Real.rpow_le_rpow_of_exponent_le hN_gt1.le (by dsimp only [d]; norm_num)
  have hlogN_pow : (Real.log N) ^ ((3 / 2 : ℝ)) ≤ C_log * N ^ ((1 / 80000 : ℝ)) := by
    have h1 : Real.log N ≤ 120000 * N ^ ((1 / 120000 : ℝ)) := by
      have h2 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos (1 / 120000 : ℝ))
      rw [Real.log_rpow hN_pos] at h2
      linarith
    have h3 := Real.rpow_le_rpow (Real.log_nonneg hN_gt1.le) h1 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [Real.mul_rpow (by norm_num) (Real.rpow_pos_of_pos hN_pos _).le,
      ← Real.rpow_mul hN_pos.le] at h3
    convert h3 using 2; norm_num
  have hterm2 : N ^ ((3 / 2 : ℝ) - 290 * (51725 / 10 ^ 7 : ℝ)) * (Real.log N) ^ ((3 / 2 : ℝ)) ≤
      C_log * N ^ (-d) := by
    have h1 := mul_le_mul_of_nonneg_left hlogN_pow
      (Real.rpow_pos_of_pos hN_pos ((3 / 2 : ℝ) - 290 * (51725 / 10 ^ 7 : ℝ))).le
    have hcomb : N ^ ((3 / 2 : ℝ) - 290 * (51725 / 10 ^ 7 : ℝ)) * (C_log * N ^ ((1 / 80000 : ℝ))) =
        C_log * N ^ (-d) := by
      rw [mul_left_comm, ← Real.rpow_add hN_pos]
      congr 2; dsimp only [d]; norm_num
    linarith
  have h1_le : (1 : ℝ) ≤ (X : ℝ) / N ^ d := by
    rw [one_le_div (Real.rpow_pos_of_pos hN_pos d)]
    have hNd_le_N : N ^ d ≤ N := by
      have := Real.rpow_le_rpow_of_exponent_le hN_gt1.le (show d ≤ 1 by dsimp only [d]; norm_num)
      rwa [Real.rpow_one] at this
    have hN_le_X : N ≤ (X : ℝ) := (Real.log_le_sub_one_of_pos hX_pos).trans (by linarith)
    exact hNd_le_N.trans hN_le_X
  have hdiv_eq : N ^ (-d) * (X : ℝ) = (X : ℝ) / N ^ d := by
    rw [Real.rpow_neg hN_pos.le, div_eq_mul_inv, mul_comm]
  have hcomb1 : C_exc1 * N ^ ((4 : ℝ) - 5) * (X : ℝ) ≤ C_exc1 * ((X : ℝ) / N ^ d) := by
    rw [← hdiv_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hterm1 hX_pos.le) hCexc1.le
  have hcomb2 : C_exc2 * (N ^ ((3 / 2 : ℝ) - 290 * (51725 / 10 ^ 7 : ℝ)) * (Real.log N) ^ ((3 / 2 : ℝ))) * (X : ℝ) ≤
      (C_exc2 * C_log) * ((X : ℝ) / N ^ d) := by
    rw [← hdiv_eq]
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hterm2 hCexc2.le) hX_pos.le
    linarith
  dsimp only [C_exc]
  have hring : (C_exc1 + C_exc2 * C_log + 1) * (X : ℝ) / N ^ d =
      C_exc1 * ((X : ℝ) / N ^ d) + (C_exc2 * C_log) * ((X : ℝ) / N ^ d) + (X : ℝ) / N ^ d := by ring
  rw [hring]
  linarith

/-! ## 4. Unified Theorem 1 Wrapper (`U1`) -/

/-- **Theorem 1 Complete Transport Wrapper (Paper 4, Theorem 1(a)–(c)):**
Conjoins the parts of Theorem 1 under the affine (`b ∣ L`, nonzero multipliers coprime to `b`; claim C78 of
`fidelity.json`) and Gelfand spectral-radius hypotheses (no manual `v`, top-level `(T)` or external `hAzuma`), with
exponent gaps `δ + r η ≤ σ` and `0 < δ ≤ η D` in part (b):
1. **Part (a):** Finite-scale exceptional bound (both signed and positive shells)
   via the resolvent series `v = ∑_{j ≥ 0} (M_t / R)^j 1`.
2. **Part (b), positive-shell convention (Def. 16):** Conditional on positive-shell `(T)` ONLY,
   uniform fixed-height bound on `[1, X]`.
3. **Part (b), signed-shell convention (Def. 15):** Conditional on signed-shell `(T)` ONLY,
   uniform fixed-height bound on `[-X, X] \ {0}` and `[1, X]`.
4. **Part (c), unconditional for `T_10`:** Moving target `(log n)^{290}` on `(X, 2X]` with
   landing in `[y/4, y]` for `y = (log n)^{290}`, `O(√(N log N))` trajectory law (`N = log X`), centered clock
   `(log n - 290 log log n)/|μ|` for `μ = (1/30) log(3^8 · 5^5 · 7 / 2^{30})`,
   and exceptional count `≤ C_exc · X / (log X)^d`. -/
theorem thm1_complete_transport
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
    let μ10 : ℝ := (4 / 15 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 + (1 / 30 : ℝ) * Real.log 7 - Real.log 2
    -- Part (a): unconditional resolvent finite-scale bound (signed & positive shells)
    (∃ K_1a : ℝ, 0 < K_1a ∧
      (∀ (X : ℕ), 1 ≤ X → ∀ (Y : ℝ), 1 ≤ Y →
        let Shell : Finset ℤ := Finset.Ico (X : ℤ) (2 * (X : ℤ)) ∪ Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))
        (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊) (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤
          K_1a * (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * Y ^ (-σ)) ∧
      (∀ (X : ℕ), 1 ≤ X → ∀ (Y : ℝ), 1 ≤ Y →
        (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊) (Classical.decPred _)
          (Finset.Ico (X : ℤ) (2 * (X : ℤ)))).card : ℕ) : ℝ) ≤
          K_1a * (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * Y ^ (-σ))) ∧
    -- Part (b), positive-shell convention (Def. 16): conditional ONLY on positive-shell `(T)`
    (∀ {α D C_step C_TV C_late C_H C_w c_late δ η : ℝ},
      1 < α → 0 < D → 0 < C_step → 0 ≤ C_TV → 0 ≤ C_late →
      1 ≤ C_H → 0 ≤ C_w → 0 < c_late → 0 < δ → 0 < η →
      δ + (r : ℝ) * η ≤ σ → δ ≤ η * D →
      ∀ (suppS : ℝ → Finset ℤ) (wS : ℝ → ℤ → ℝ), (∀ (z : ℝ) (n : ℤ), 0 ≤ wS z n) →
      (∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), u ^ α ≤ (n : ℝ) ∧ (n : ℝ) ≤ u ^ (α ^ (2 : ℕ))) →
      (∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), wS (u ^ α) n ≤ C_w / ((n : ℝ) * Real.log u)) →
      (∀ v : ℝ, 2 ≤ v → ∀ E : Set (Option ℤ),
        pushforwardProb T ⌊v⌋ (suppS (v ^ (α ^ (2 : ℕ)))) (wS (v ^ (α ^ (2 : ℕ)))) E ≤
          pushforwardProb T ⌊v⌋ (suppS (v ^ α)) (wS (v ^ α)) E + C_TV * (Real.log v) ^ (-D)) →
      (∀ X' : ℕ, 2 ≤ X' → ∀ E : Set (Option ℤ),
        let x : ℝ := (X' : ℝ) ^ (1 / α)
        pushforwardProb T ⌊x⌋ (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) (harmonicShellWeight X') E ≤
          C_H * pushforwardProb T ⌊x⌋ (suppS (x ^ α)) (wS (x ^ α)) E + C_TV * (Real.log x) ^ (-D)) →
      (∀ v : ℝ, 2 ≤ v → ∑ n ∈ suppS (v ^ (α ^ (2 : ℕ))),
        @ite ℝ (staysAbove T ⌊v⌋ ⌈C_step * Real.log v⌉₊ n) (Classical.propDecidable _)
          (wS (v ^ (α ^ (2 : ℕ))) n) 0 ≤ C_late * v ^ (-c_late)) →
      (∀ X' : ℕ, 2 ≤ X' →
        let x : ℝ := (X' : ℝ) ^ (1 / α)
        ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
          @ite ℝ (staysAbove T ⌊x⌋ ⌈C_step * Real.log x⌉₊ n) (Classical.propDecidable _)
            (harmonicShellWeight X' n) 0 ≤ C_late * x ^ (-c_late)) →
      let C_dead : ℝ := max 2 (α ^ (2 : ℕ)) * lam⁻¹ + (Real.log 2)⁻¹ + (C_step + α) / (α - 1)
      ∃ K_δ : ℝ, 0 < K_δ ∧ ∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y →
        (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊)
          (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋)).card : ℕ) : ℝ) ≤ K_δ * X * Y ^ (-δ)) ∧
    -- Part (b), signed-shell convention (Def. 15): conditional ONLY on signed-shell `(T)`
    (∀ {α D C_step C_TV C_late C_H C_w c_late δ η : ℝ},
      1 < α → 0 < D → 0 < C_step → 0 ≤ C_TV → 0 ≤ C_late →
      1 ≤ C_H → 0 ≤ C_w → 0 < c_late → 0 < δ → 0 < η →
      δ + (r : ℝ) * η ≤ σ → δ ≤ η * D →
      ∀ (suppS : ℝ → Finset ℤ) (wS : ℝ → ℤ → ℝ), (∀ (z : ℝ) (n : ℤ), 0 ≤ wS z n) →
      (∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), u ^ α ≤ (|n| : ℝ) ∧ (|n| : ℝ) ≤ u ^ (α ^ (2 : ℕ))) →
      (∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), wS (u ^ α) n ≤ C_w / ((|n| : ℝ) * Real.log u)) →
      (∀ v : ℝ, 2 ≤ v → ∀ E : Set (Option ℤ),
        pushforwardProb T ⌊v⌋ (suppS (v ^ (α ^ (2 : ℕ)))) (wS (v ^ (α ^ (2 : ℕ)))) E ≤
          pushforwardProb T ⌊v⌋ (suppS (v ^ α)) (wS (v ^ α)) E + C_TV * (Real.log v) ^ (-D)) →
      (∀ X' : ℕ, 2 ≤ X' → ∀ E : Set (Option ℤ),
        let x : ℝ := (X' : ℝ) ^ (1 / α)
        let Shell : Finset ℤ := Finset.Ico (X' : ℤ) (2 * (X' : ℤ)) ∪ Finset.Ioc (-(2 * (X' : ℤ))) (-(X' : ℤ))
        let wH : ℤ → ℝ := fun n => (1 / (|n| : ℝ)) / (∑ m ∈ Shell, (1 / (|m| : ℝ)))
        pushforwardProb T ⌊x⌋ Shell wH E ≤
          C_H * pushforwardProb T ⌊x⌋ (suppS (x ^ α)) (wS (x ^ α)) E + C_TV * (Real.log x) ^ (-D)) →
      (∀ v : ℝ, 2 ≤ v → ∑ n ∈ suppS (v ^ (α ^ (2 : ℕ))),
        @ite ℝ (staysAbove T ⌊v⌋ ⌈C_step * Real.log v⌉₊ n) (Classical.propDecidable _)
          (wS (v ^ (α ^ (2 : ℕ))) n) 0 ≤ C_late * v ^ (-c_late)) →
      (∀ X' : ℕ, 2 ≤ X' →
        let x : ℝ := (X' : ℝ) ^ (1 / α)
        let Shell : Finset ℤ := Finset.Ico (X' : ℤ) (2 * (X' : ℤ)) ∪ Finset.Ioc (-(2 * (X' : ℤ))) (-(X' : ℤ))
        let wH : ℤ → ℝ := fun n => (1 / (|n| : ℝ)) / (∑ m ∈ Shell, (1 / (|m| : ℝ)))
        ∑ n ∈ Shell, @ite ℝ (staysAbove T ⌊x⌋ ⌈C_step * Real.log x⌉₊ n) (Classical.propDecidable _)
          (wH n) 0 ≤ C_late * x ^ (-c_late)) →
      let C_dead : ℝ := max 2 (α ^ (2 : ℕ)) * lam⁻¹ + (Real.log 2)⁻¹ + (C_step + α) / (α - 1)
      ∃ K_δ : ℝ, 0 < K_δ ∧
        (∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y →
          (((@Finset.filter ℤ (fun n => n ≠ 0 ∧ staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊ n)
            (Classical.decPred _) (Finset.Icc (-⌊X⌋) ⌊X⌋)).card : ℕ) : ℝ) ≤ K_δ * X * Y ^ (-δ)) ∧
        (∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y →
          (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊)
            (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋)).card : ℕ) : ℝ) ≤ K_δ * X * Y ^ (-δ))) ∧
    -- Part (c): unconditional decimal `T_10` moving-target descent and centered clock
    (∃ (d C_exc C_traj C_clk X0 : ℝ),
      0 < d ∧ 0 < C_exc ∧ 0 < C_traj ∧ 0 < C_clk ∧ 16 ≤ X0 ∧
      ∀ (X : ℕ), X0 ≤ (X : ℝ) →
        let N : ℝ := Real.log (X : ℝ)
        let Good : ℕ → Prop := fun n =>
          let y : ℝ := (Real.log (n : ℝ)) ^ (290 : ℕ)
          ∃ τ : ℕ,
            ((T10^[τ] n : ℕ) : ℝ) ≤ y ∧
            y / 4 ≤ ((T10^[τ] n : ℕ) : ℝ) ∧
            (∀ j < τ, y < ((T10^[j] n : ℕ) : ℝ)) ∧
            (∀ j ≤ τ, |Real.log ((T10^[j] n : ℕ) : ℝ) - (Real.log (n : ℝ) + μ10 * (j : ℝ))| ≤
              C_traj * Real.sqrt (N * Real.log N)) ∧
            |(τ : ℝ) - (Real.log (n : ℝ) - 290 * Real.log (Real.log (n : ℝ))) / (-μ10)| ≤
              C_clk * Real.sqrt (N * Real.log N)
        (((@Finset.filter ℕ (fun n => ¬ Good n) (Classical.decPred _) (Finset.Ioc X (2 * X))).card : ℕ) : ℝ) ≤
          C_exc * (X : ℝ) / N ^ d) := by
  refine ⟨?_, ?_, ?_, thm1c_unconditional_decimal_polylog_clock⟩
  · obtain ⟨_, _, K_1a, _, _, hK_pos, _, _, hS, hP⟩ :=
      thm1a_resolvent_finite_scale_bound T b L hb hL hbL a c ha_ne ha_cop ha_per hc_per
        hT_aff hC hc_bd r P hP Amax hAmax ha_bd ha_supp hlam hlam_lt ht hσ hR hContr hSpec
    exact ⟨K_1a, hK_pos, hS, hP⟩
  · intro _ _ _ _ _ _ _ _ _ _ hα hD hC_step hC_TV hC_late hC_H hC_w hc_late hδ hη hδ_gap hδD
      suppS wS hwS_nn hSuppS_pos hwS_bound hTV hNarrowPos hLateS hLateHPos
    exact thm1b_positive_shell_conditional_transport T b L hb hL hbL a c ha_ne ha_cop ha_per hc_per
      hT_aff hC hc_bd r P hP Amax hAmax ha_bd ha_supp hlam hlam_lt ht hσ hR hContr hSpec
      hα hD hC_step hC_TV hC_late hC_H hC_w hc_late hδ hη hδ_gap hδD
      suppS wS hwS_nn hSuppS_pos hwS_bound hTV hNarrowPos hLateS hLateHPos
  · intro _ _ _ _ _ _ _ _ _ _ hα hD hC_step hC_TV hC_late hC_H hC_w hc_late hδ hη hδ_gap hδD
      suppS wS hwS_nn hSuppS_range hwS_bound hTV hNarrowSigned hLateS hLateHSigned
    exact thm1b_signed_resolvent_conditional_transport T b L hb hL hbL a c ha_ne ha_cop ha_per hc_per
      hT_aff hC hc_bd r P hP Amax hAmax ha_bd ha_supp hlam hlam_lt ht hσ hR hContr hSpec
      hα hD hC_step hC_TV hC_late hC_H hC_w hc_late hδ hη hδ_gap hδD
      suppS wS hwS_nn hSuppS_range hwS_bound hTV hNarrowSigned hLateS hLateHSigned

end CollatzBarriers

/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers.Defs
public import CollatzBarriers.RecordOffsets
public import CollatzBarriers.SelfCollision
public import CollatzBarriers.OriginalReductions
public import CollatzBarriers.Thm5Bridge

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 5 End-to-End Reductions (Parts 5(a) and 5(b))

Pure-kernel Lean 4 formalization of the remaining intervening reductions in Paper 4,
Theorem 5 (*Quantitative Two-Window Band Transfer*):

1. `thm5a_concrete_T3_T10_two_window_transfer`: concrete instantiation of
   `two_window_conditional_shell_transfer` for both `T_3` (`isDec = false`, `r = 1`) and
   `T_10` (`isDec = true`, `r = 3`), deriving `hRec0`, `hRec_step`, `hFiber` (including
   concrete multiplier-product counts and record-fiber interval widths), small-`Y`
   absorption, and bounds for all real `X, Y ≥ 1` from the assumed atomic Subspace-Theorem shell input
   on concrete `A_{12}(ℓ)`, smooth support/weight bounds and one-sided `(T)`, with `h + r η ≤ g'` (`r = 1` or `3`) and `h ≤ η D`.
2. `thm5b_classical_shell_and_cumulative_reduction`: reductions of Theorem 5(b): `S_k ≤ |A_{12}(k)|` for `ε > 0`,
   `β ≥ 0`, `log_2(1 + 1/(3 · 2^k)) ≤ ε`, all five 14-bit correlated rounding shifts (`u = r - ρ k ∈ [0, 1)`,
   `v_m = β k - m ∈ [0, 1)`), and, conditionally, the slice bound `≤ 2^{64} (k + 1) 2^{V k}` from assumed direct,
   image and collision caps on any finite slice and map with `min(U, max((N + M_2)/2, (F + M_2)/2)) ≤ V`, slice
   summation (`V ≥ 0.943928`, `k ≥ 2^{40}` absorption), and passage from assumed bounds `S k ≤ 2^k` (all `k`),
   `S k ≤ 2^{b_{1w} k}` (large `k`) and `S k ≤ 2^{a k}` (off finitely many bands `[K_i, (150801/49597) K_i]`, as in
   the unrefereed companion Zenodo preprint *Two-Window Ineffective Upper Bound for Classical 3x+1 Collatz Infinite
   Stopping Times: N_T(X) = O(X^0.94476)*, v4, `doi:10.5281/zenodo.24758733`, Sec. 3, Proof of Theorems 1–2 and
   Lemma 14; referred to as Paper 1), to `∑ S k < 5 X^a` (`K ≥ 4`, `max(7/8, 0.94476) ≤ a ≤ b_{1w} ≤ 0.94995558`)
   for real `X ≥ 2^{2K}` outside every closed band `[2^{K_i}, 2^{3.06 K_i}]` (`K_i ∈ Ks`).

Generated and checked by AI systems.
-/

@[expose] public section

namespace CollatzBarriers

/-! ## 1. Helpers for Theorem 5(a) Concrete `T_3` / `T_10` Instantiation -/

private theorem T_map_step_aff (isDec : Bool) (x : ℤ) :
    (if isDec then T10Int x else T3Int x) * 2 =
      (if x % 2 = 0 then 1 else if isDec then x % 10 else 3) * x +
      (if x % 2 = 0 then 0 else 1) := by
  cases isDec with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, T3Int]
    split_ifs with hev <;> omega
  | true =>
    simp only [↓reduceIte, T10Int]
    split_ifs with hev
    · omega
    · have hxmod : x % 10 = 1 ∨ x % 10 = 3 ∨ x % 10 = 5 ∨ x % 10 = 7 ∨ x % 10 = 9 := by omega
      rcases hxmod with h | h | h | h | h <;> rw [h] <;> omega

private theorem T_map_pos_preserve (isDec : Bool) {x : ℤ} (hx : 1 ≤ x) :
    1 ≤ (if isDec then T10Int x else T3Int x) := by
  have haff := T_map_step_aff isDec x
  cases isDec with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at haff ⊢
    split_ifs at haff with hev <;> omega
  | true =>
    simp only [↓reduceIte] at haff ⊢
    split_ifs at haff with hev
    · omega
    · have : 1 ≤ x % 10 := by omega
      nlinarith

private theorem T_map_iter_pos (isDec : Bool) {n : ℤ} (hn : 1 ≤ n) (j : ℕ) :
    1 ≤ (if isDec then T10Int else T3Int)^[j] n := by
  induction j with
  | zero => exact hn
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := T_map_pos_preserve isDec ih
    cases isDec <;> simpa using this

private theorem a_step_bounds (isDec : Bool) (x : ℤ) :
    1 ≤ (if x % 2 = 0 then (1 : ℤ) else if isDec then x % 10 else 3) ∧
    (if x % 2 = 0 then (1 : ℤ) else if isDec then x % 10 else 3) ≤ (if isDec then 9 else 3) := by
  cases isDec with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> omega
  | true =>
    simp only [↓reduceIte]
    split_ifs with hev <;> omega

private theorem a_step_prime_factor (isDec : Bool) (x : ℤ) :
    if isDec then
      ∃ e3 e5 e7 : ℕ, (if x % 2 = 0 then (1 : ℤ) else x % 10) = (3 ^ e3 * 5 ^ e5 * 7 ^ e7 : ℕ)
    else
      ∃ e3 : ℕ, (if x % 2 = 0 then (1 : ℤ) else 3) = (3 ^ e3 : ℕ) := by
  cases isDec with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    split_ifs with hev
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  | true =>
    simp only [↓reduceIte]
    split_ifs with hev
    · exact ⟨0, 0, 0, by norm_num⟩
    · have hxmod : x % 10 = 1 ∨ x % 10 = 3 ∨ x % 10 = 5 ∨ x % 10 = 7 ∨ x % 10 = 9 := by omega
      rcases hxmod with h | h | h | h | h
      · exact ⟨0, 0, 0, by omega⟩
      · exact ⟨1, 0, 0, by omega⟩
      · exact ⟨0, 1, 0, by omega⟩
      · exact ⟨0, 0, 1, by omega⟩
      · exact ⟨2, 0, 0, by omega⟩

private theorem prod_a_step_factor (isDec : Bool) (T : ℤ → ℤ) (n : ℤ) (j : ℕ) :
    let a_step : ℤ → ℤ := fun x => if x % 2 = 0 then 1 else if isDec then x % 10 else 3
    if isDec then
      ∃ e3 e5 e7 : ℕ, (∏ i ∈ Finset.range j, a_step (T^[i] n)) = (3 ^ e3 * 5 ^ e5 * 7 ^ e7 : ℕ) ∧
        e3 ≤ 2 * j ∧ e5 ≤ j ∧ e7 ≤ j
    else
      ∃ e3 : ℕ, (∏ i ∈ Finset.range j, a_step (T^[i] n)) = (3 ^ e3 : ℕ) ∧ e3 ≤ j := by
  intro a_step
  cases isDec with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    induction j with
    | zero => exact ⟨0, by simp, le_rfl⟩
    | succ j ih =>
      obtain ⟨e3, he3, hle⟩ := ih
      rw [Finset.prod_range_succ, he3]
      have h1 := a_step_prime_factor false (T^[j] n)
      simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨d3, hd3⟩ := h1
      have hd3_le : d3 ≤ 1 := by
        split_ifs at hd3 with h
        · have : 3 ^ d3 = 1 := by exact_mod_cast hd3.symm
          by_contra hgt
          have : 3 ≤ 3 ^ d3 := le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
          omega
        · have : 3 ^ d3 = 3 := by exact_mod_cast hd3.symm
          by_contra hgt
          have : 9 ≤ 3 ^ d3 := le_trans (by decide : 9 ≤ 3 ^ 2) (Nat.pow_le_pow_right (by decide) (by omega))
          omega
      refine ⟨e3 + d3, ?_, by omega⟩
      have ha_eq : a_step (T^[j] n) = (3 ^ d3 : ℕ) := by simpa [a_step] using hd3
      rw [ha_eq, ← Nat.cast_mul, ← pow_add]
  | true =>
    simp only [↓reduceIte]
    induction j with
    | zero => exact ⟨0, 0, 0, by simp, le_rfl, le_rfl, le_rfl⟩
    | succ j ih =>
      obtain ⟨e3, e5, e7, hprod, h3, h5, h7⟩ := ih
      rw [Finset.prod_range_succ, hprod]
      have h1 : ∃ d3 d5 d7 : ℕ, a_step (T^[j] n) = (3 ^ d3 * 5 ^ d5 * 7 ^ d7 : ℕ) ∧
          d3 ≤ 2 ∧ d5 ≤ 1 ∧ d7 ≤ 1 := by
        dsimp only [a_step]
        simp only [↓reduceIte]
        split_ifs with hev
        · exact ⟨0, 0, 0, by norm_num, by omega, by omega, by omega⟩
        · have hm : T^[j] n % 10 = 1 ∨ T^[j] n % 10 = 3 ∨ T^[j] n % 10 = 5 ∨
              T^[j] n % 10 = 7 ∨ T^[j] n % 10 = 9 := by omega
          rcases hm with h | h | h | h | h
          · exact ⟨0, 0, 0, by omega, by omega, by omega, by omega⟩
          · exact ⟨1, 0, 0, by omega, by omega, by omega, by omega⟩
          · exact ⟨0, 1, 0, by omega, by omega, by omega, by omega⟩
          · exact ⟨0, 0, 1, by omega, by omega, by omega, by omega⟩
          · exact ⟨2, 0, 0, by omega, by omega, by omega, by omega⟩
      obtain ⟨d3, d5, d7, hd, hd3, hd5, hd7⟩ := h1
      refine ⟨e3 + d3, e5 + d5, e7 + d7, ?_, by omega, by omega, by omega⟩
      rw [hd, ← Nat.cast_mul]
      congr 1
      rw [pow_add, pow_add, pow_add]; ring

private theorem tower_guard_threshold {α η y : ℝ} (hα : 1 < α) (hη : 0 < η)
    (hy : max 2 ((2 * α / η) ^ (2 / η)) ≤ y) :
    y ≤ (Real.exp (y ^ η)) ^ (1 / α) := by
  have hy2 : 2 ≤ y := le_trans (le_max_left _ _) hy
  have hy_pos : 0 < y := by linarith
  have hy_ge1 : 1 ≤ y := by linarith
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
      rw [le_div_iff₀ hα_pos]
      have : (2 / η) * α = 2 * α / η := by ring
      linarith
    have hsq : (y ^ (η / 2) / α) * y ^ (η / 2) = y ^ η / α := by
      rw [div_mul_eq_mul_div, ← Real.rpow_add hy_pos, show η / 2 + η / 2 = η by ring]
    linarith
  rw [← Real.exp_mul, mul_one_div]
  calc y = Real.exp (Real.log y) := (Real.exp_log hy_pos).symm
    _ ≤ Real.exp (y ^ η / α) := Real.exp_le_exp.mpr hlog_le

set_option maxHeartbeats 600000 in
/-- Theorem 5(a) (U2) concrete instantiation of two-window conditional transfer for both `T_3`
(`isDec = false`, `r = 1`) and `T_10` (`isDec = true`, `r = 3`): derives `hRec0`, `hRec_step`,
`hFiber` (including concrete product count and fiber widths) and small-`Y` extension. Conditional on the atomic Subspace-Theorem
shell bound `|A_{12}(ℓ)| ≤ C_1 2^{(1 - g') ℓ}` (`ℓ ≥ k0`), smooth support and weight bounds and one-sided `(T)`, with `β ≥ 0`,
`1 + β ≤ ε⁻¹`, `0 < h ≤ η D` and `h + r η ≤ g'` (`r = 1` for `T_3`, `r = 3` for `T_10`), bounds late survivors in `[1, X]` by `K_h X Y^{-h}` for all real `X, Y ≥ 1`. -/
theorem thm5a_concrete_T3_T10_two_window_transfer
    (isDec : Bool)
    {ε β g' h η α D C_step C_TV C_late C_H C1 C_w c_late : ℝ}
    (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : 1 + β ≤ ε⁻¹) (hg' : 0 < g') (hh : 0 < h) (hη : 0 < η)
    (hα : 1 < α) (hD : 0 < D) (hC_step : 0 < C_step) (hC_TV : 0 ≤ C_TV) (hC_late : 0 ≤ C_late)
    (hC_H : 1 ≤ C_H) (hC1 : 0 ≤ C1) (hC_w : 0 ≤ C_w) (hc_late : 0 < c_late)
    (hh_gap : h + (if isDec then (3 : ℝ) else 1) * η ≤ g') (hhD : h ≤ η * D)
    (k0 : ℕ) :
    let T : ℤ → ℤ := if isDec then T10Int else T3Int
    let a_step : ℤ → ℤ := fun x => if x % 2 = 0 then 1 else if isDec then x % 10 else 3
    let D_coc : ℕ → ℤ → ℝ := fun t m => ∏ i ∈ Finset.range t, (a_step (T^[i] m) : ℝ)
    let A12 : ℕ → Finset ℤ := fun ℓ => @Finset.filter ℤ
      (fun m => ∀ i ≤ ℓ + ⌊β * (ℓ : ℝ)⌋₊, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ D_coc i m)
      (Classical.decPred _) (Finset.Ico ((2 ^ ℓ : ℕ) : ℤ) (2 * ((2 ^ ℓ : ℕ) : ℤ)))
    let IsRec : ℤ → ℕ → Prop := fun n j =>
      ∀ t < j, Real.logb 2 (D_coc j n) - (1 - ε) * (j : ℝ) <
        Real.logb 2 (D_coc t n) - (1 - ε) * (t : ℝ)
    let Lmax : ℕ → ℕ := fun X' => Nat.log 2 (4 * X') + 1
    let r_real : ℝ := if isDec then 3 else 1
    let C_h : ℝ := max 2 (α ^ (2 : ℕ)) * ε⁻¹ / Real.log 2 + (Real.log 2)⁻¹ + (C_step + α) / (α - 1)
    (∃ (Y_rec F0 : ℝ), 1 ≤ Y_rec ∧ 0 ≤ F0 ∧
      (∀ n : ℤ, IsRec n 0) ∧
      (∀ (X' : ℕ), 1 ≤ X' → ∀ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), ∀ j : ℕ,
        IsRec n j → Y_rec < (|T^[j] n| : ℝ) → (∀ ℓ < Lmax X', T^[j] n ∉ A12 ℓ) →
        (j : ℝ) ≤ ε⁻¹ * Real.logb 2 (4 * (X' : ℝ) / (|T^[j] n| : ℝ)) ∧
        ∃ j' : ℕ, j < j' ∧ IsRec n j' ∧
          (j' : ℝ) ≤ (j : ℝ) + (1 + β) * Real.logb 2 (|T^[j] n| : ℝ)) ∧
      (∀ (X' : ℕ), 1 ≤ X' → ∀ ℓ < Lmax X', ∀ m ∈ A12 ℓ,
        (((@Finset.filter ℤ (fun n => ∃ j : ℕ, IsRec n j ∧ T^[j] n = m) (Classical.decPred _)
            (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
          F0 * (1 + Real.log (X' : ℝ)) ^ r_real * (X' : ℝ) / (2 : ℝ) ^ ℓ)) ∧
    ((∀ ℓ : ℕ, k0 ≤ ℓ → ((A12 ℓ).card : ℝ) ≤ C1 * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ))) →
      ∀ (suppS : ℝ → Finset ℤ) (wS : ℝ → ℤ → ℝ),
        (∀ (z : ℝ) (n : ℤ), 0 ≤ wS z n) →
        (∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), u ^ α ≤ (n : ℝ) ∧ (n : ℝ) ≤ u ^ (α ^ (2 : ℕ))) →
        (∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), wS (u ^ α) n ≤ C_w / ((n : ℝ) * Real.log u)) →
        (∀ v : ℝ, 2 ≤ v → ∀ E : Set (Option ℤ),
          pushforwardProb T ⌊v⌋ (suppS (v ^ (α ^ (2 : ℕ)))) (wS (v ^ (α ^ (2 : ℕ)))) E ≤
            pushforwardProb T ⌊v⌋ (suppS (v ^ α)) (wS (v ^ α)) E + C_TV * (Real.log v) ^ (-D)) →
        (∀ X' : ℕ, 2 ≤ X' → ∀ E : Set (Option ℤ),
          let x : ℝ := (X' : ℝ) ^ (1 / α)
          pushforwardProb T ⌊x⌋ (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) (harmonicShellWeight X') E ≤
            C_H * pushforwardProb T ⌊x⌋ (suppS (x ^ α)) (wS (x ^ α)) E + C_TV * (Real.log x) ^ (-D)) →
        (∀ v : ℝ, 2 ≤ v →
          ∑ n ∈ suppS (v ^ (α ^ (2 : ℕ))),
            @ite ℝ (staysAbove T ⌊v⌋ ⌈C_step * Real.log v⌉₊ n) (Classical.propDecidable _)
              (wS (v ^ (α ^ (2 : ℕ))) n) 0 ≤ C_late * v ^ (-c_late)) →
        (∀ X' : ℕ, 2 ≤ X' →
          let x : ℝ := (X' : ℝ) ^ (1 / α)
          ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
            @ite ℝ (staysAbove T ⌊x⌋ ⌈C_step * Real.log x⌉₊ n) (Classical.propDecidable _)
              (harmonicShellWeight X' n) 0 ≤ C_late * x ^ (-c_late)) →
        ∃ K_h : ℝ, 0 < K_h ∧
          ∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y →
            (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_h * Real.log (2 * X)⌉₊)
              (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋)).card : ℕ) : ℝ) ≤ K_h * X * Y ^ (-h)) := by
  intro T a_step D_coc A12 IsRec Lmax r_real C_h
  let c_step : ℤ → ℤ := fun x => if x % 2 = 0 then 0 else 1
  let r_nat : ℕ := if isDec then 3 else 1
  have hr_eq : (r_nat : ℝ) = r_real := by cases isDec <;> simp [r_nat, r_real]
  have hr_nn : 0 ≤ r_real := by dsimp only [r_real]; split_ifs <;> norm_num
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let lam : ℝ := ε * Real.log 2
  have hlam_pos : 0 < lam := mul_pos hε hln2_pos
  let H_eps : ℝ := ((1 : ℝ) / 2) / (1 - Real.exp (-lam))
  have h1mexp_pos : 0 < 1 - Real.exp (-lam) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hH_pos : 0 < H_eps := div_pos (by norm_num) h1mexp_pos
  let U_map : ℤ → ℕ → ℝ := fun n t => Real.logb 2 (D_coc t n) - (1 - ε) * (t : ℝ)
  have hD_pos : ∀ t m, 0 < D_coc t m := by
    intro t m
    refine Finset.prod_pos fun i _ => ?_
    have h1 : (1 : ℤ) ≤ a_step (T^[i] m) := (a_step_bounds isDec (T^[i] m)).1
    exact_mod_cast (by omega : (0 : ℤ) < a_step (T^[i] m))
  have hD0 : ∀ m, D_coc 0 m = 1 := fun _ => by simp [D_coc]
  have hD_cocycle : ∀ j i n, D_coc (j + i) n = D_coc j n * D_coc i (T^[j] n) := by
    intro j i n
    dsimp only [D_coc]
    rw [Finset.prod_range_add]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [add_comm j k, Function.iterate_add_apply]
  have hrec_offset : ∀ (n : ℤ) (j : ℕ), IsRec n j →
      |((T^[j] n : ℤ) : ℝ) - (n : ℝ) * (D_coc j n / (2 : ℝ) ^ j)| ≤ H_eps := by
    intro n j hjrec
    have hstep_r : ∀ i : ℕ, ((T^[i + 1] n : ℤ) : ℝ) =
        ((a_step (T^[i] n) : ℝ) / 2) * ((T^[i] n : ℤ) : ℝ) + (c_step (T^[i] n) : ℝ) / 2 := by
      intro i
      rw [Function.iterate_succ_apply']
      have haff_z : T (T^[i] n) * 2 = a_step (T^[i] n) * T^[i] n + c_step (T^[i] n) := by
        cases isDec
        · simpa [T, a_step, c_step] using T_map_step_aff false (T^[i] n)
        · simpa [T, a_step, c_step] using T_map_step_aff true (T^[i] n)
      have haff : (T (T^[i] n) : ℝ) * 2 =
          (a_step (T^[i] n) : ℝ) * ((T^[i] n : ℤ) : ℝ) + (c_step (T^[i] n) : ℝ) := by
        exact_mod_cast haff_z
      linarith
    have hc_bd : ∀ i : ℕ, |(c_step (T^[i] n) : ℝ)| ≤ 1 := by
      intro i; dsimp only [c_step]; split_ifs <;> norm_num
    have hsuf : ∀ i < j,
        |∏ k ∈ Finset.Ico (i + 1) j, ((a_step (T^[k] n) : ℝ) / 2)| ≤
          Real.exp (-lam * ((j - 1 - i : ℕ) : ℝ)) := by
      intro i hij
      have hprod_pos : 0 < ∏ k ∈ Finset.Ico (i + 1) j, ((a_step (T^[k] n) : ℝ) / 2) := by
        refine Finset.prod_pos fun k _ => div_pos ?_ (by norm_num)
        have h1 : (1 : ℤ) ≤ a_step (T^[k] n) := (a_step_bounds isDec (T^[k] n)).1
        exact_mod_cast (by omega : (0 : ℤ) < a_step (T^[k] n))
      rw [abs_of_pos hprod_pos]
      have hprod_div : ∏ k ∈ Finset.Ico (i + 1) j, ((a_step (T^[k] n) : ℝ) / 2) =
          (D_coc j n / D_coc (i + 1) n) / (2 : ℝ) ^ (j - 1 - i) := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Nat.card_Ico]
        have hcard : j - (i + 1) = j - 1 - i := by omega
        rw [hcard]
        congr 1
        have hsplit : D_coc j n = D_coc (i + 1) n * ∏ k ∈ Finset.Ico (i + 1) j, (a_step (T^[k] n) : ℝ) := by
          dsimp only [D_coc]
          rw [← Finset.prod_range_mul_prod_Ico _ (by omega : i + 1 ≤ j)]
        rw [hsplit, mul_div_cancel_left₀ _ (hD_pos (i + 1) n).ne']
      rw [hprod_div]
      have hU_le : U_map n j ≤ U_map n (i + 1) := by
        by_cases heq : i + 1 = j
        · rw [heq]
        · exact (hjrec (i + 1) (by omega)).le
      have hlog_le : Real.logb 2 (D_coc j n / D_coc (i + 1) n) ≤
          (1 - ε) * ((j - 1 - i : ℕ) : ℝ) := by
        rw [Real.logb_div (hD_pos j n).ne' (hD_pos (i + 1) n).ne']
        dsimp only [U_map] at hU_le
        have hcast : ((j - 1 - i : ℕ) : ℝ) = (j : ℝ) - ((i + 1 : ℕ) : ℝ) := by
          rw [show j - 1 - i = j - (i + 1) by omega, Nat.cast_sub (by omega : i + 1 ≤ j)]
        rw [hcast]; linarith
      have hD_le : D_coc j n / D_coc (i + 1) n ≤ (2 : ℝ) ^ ((1 - ε) * ((j - 1 - i : ℕ) : ℝ)) := by
        have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
        rwa [Real.rpow_logb (by norm_num) (by norm_num) (div_pos (hD_pos j n) (hD_pos (i + 1) n))] at h1
      have hdiv_le : (D_coc j n / D_coc (i + 1) n) / (2 : ℝ) ^ (j - 1 - i) ≤
          (2 : ℝ) ^ (-ε * ((j - 1 - i : ℕ) : ℝ)) := by
        calc (D_coc j n / D_coc (i + 1) n) / (2 : ℝ) ^ (j - 1 - i)
            ≤ (2 : ℝ) ^ ((1 - ε) * ((j - 1 - i : ℕ) : ℝ)) / (2 : ℝ) ^ ((j - 1 - i : ℕ) : ℝ) := by
              rw [Real.rpow_natCast]; exact div_le_div_of_nonneg_right hD_le (by positivity)
          _ = (2 : ℝ) ^ (-ε * ((j - 1 - i : ℕ) : ℝ)) := by
              rw [← Real.rpow_sub (by norm_num)]; congr 1; ring
      have hexp_eq : (2 : ℝ) ^ (-ε * ((j - 1 - i : ℕ) : ℝ)) = Real.exp (-lam * ((j - 1 - i : ℕ) : ℝ)) := by
        rw [Real.rpow_def_of_pos (by norm_num)]; dsimp only [lam]; congr 1; ring
      rwa [← hexp_eq]
    have hbound := record_time_geometric_offset_bound (by norm_num : (0 : ℝ) < 2)
      (by norm_num : (0 : ℝ) ≤ 1) hlam_pos
      (fun i => (a_step (T^[i] n) : ℝ)) (fun i => (c_step (T^[i] n) : ℝ))
      (fun i => ((T^[i] n : ℤ) : ℝ)) hstep_r hc_bd j hsuf
    have hprod_eq : ∏ i ∈ Finset.range j, ((a_step (T^[i] n) : ℝ) / 2) = D_coc j n / (2 : ℝ) ^ j := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    simpa only [Function.iterate_zero_apply, hprod_eq] using hbound
  let C_E : ℝ := 2 * ε⁻¹ * (1 + Real.log 4) / Real.log 2 + 1
  have hCE_pos : 0 < C_E := by dsimp only [C_E]; positivity
  let F0 : ℝ := max (2 * H_eps + 2) (3 * (8 * H_eps + 4) * C_E ^ r_nat)
  have hF0_nn : 0 ≤ F0 := le_trans (by positivity) (le_max_left _ _)
  let Y_rec : ℝ := 2 * H_eps + 2
  have hYrec_ge1 : 1 ≤ Y_rec := by dsimp only [Y_rec]; linarith
  have hRec0_uncond : ∀ n : ℤ, IsRec n 0 := fun _ t ht => absurd ht (Nat.not_lt_zero t)
  have hRec_step_uncond : ∀ (X' : ℕ), 1 ≤ X' →
      ∀ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), ∀ j : ℕ,
        IsRec n j → Y_rec < (|T^[j] n| : ℝ) → (∀ ℓ < Lmax X', T^[j] n ∉ A12 ℓ) →
        (j : ℝ) ≤ ε⁻¹ * Real.logb 2 (4 * (X' : ℝ) / (|T^[j] n| : ℝ)) ∧
        ∃ j' : ℕ, j < j' ∧ IsRec n j' ∧ (j' : ℝ) ≤ (j : ℝ) + (1 + β) * Real.logb 2 (|T^[j] n| : ℝ) := by
    intro X' hX' n hnI j hjrec hmY hnoA
    have hn_lo : (X' : ℤ) ≤ n := (Finset.mem_Ico.mp hnI).1
    have hn_hi : n < 2 * (X' : ℤ) := (Finset.mem_Ico.mp hnI).2
    have hn1 : (1 : ℤ) ≤ n := le_trans (by exact_mod_cast hX') hn_lo
    have hm_pos_z : (1 : ℤ) ≤ T^[j] n := T_map_iter_pos isDec hn1 j
    set m : ℤ := T^[j] n
    have hm_abs : (|m| : ℝ) = (m : ℝ) := by
      have : (0 : ℤ) ≤ m := by omega
      exact_mod_cast abs_of_nonneg this
    have hm_ge2H : 2 * H_eps + 2 ≤ (|m| : ℝ) := hmY.le
    have hoff : |(m : ℝ) - (n : ℝ) * (D_coc j n / (2 : ℝ) ^ j)| ≤ H_eps := hrec_offset n j hjrec
    have hD_le_pow : D_coc j n / (2 : ℝ) ^ j ≤ 1 := by
      by_cases hj0 : j = 0
      · subst hj0; simp [D_coc]
      · have hU0 : U_map n j < U_map n 0 := hjrec 0 (by omega)
        dsimp only [U_map] at hU0
        simp only [hD0, Real.logb_one, Nat.cast_zero, mul_zero, sub_zero] at hU0
        have hlog_le : Real.logb 2 (D_coc j n) ≤ (j : ℝ) := by
          have : 0 ≤ ε * (j : ℝ) := by positivity
          linarith
        have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
        rw [Real.rpow_logb (by norm_num) (by norm_num) (hD_pos j n), Real.rpow_natCast] at h1
        exact (div_le_one (by positivity)).mpr h1
    have hm_le_4X' : (|m| : ℝ) ≤ 4 * (X' : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * D_coc j n := by
      have htri := abs_sub_abs_le_abs_sub (m : ℝ) ((n : ℝ) * (D_coc j n / (2 : ℝ) ^ j))
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < n)
      have hprod_abs : |(n : ℝ) * (D_coc j n / (2 : ℝ) ^ j)| = (n : ℝ) * (D_coc j n / (2 : ℝ) ^ j) :=
        abs_of_pos (mul_pos hn_pos_r (div_pos (hD_pos j n) (by positivity)))
      rw [hprod_abs] at htri
      have hn_hi_r : (n : ℝ) ≤ 2 * (X' : ℝ) := by exact_mod_cast hn_hi.le
      have hm_eq_abs : |(m : ℝ)| = (|m| : ℝ) := by
        rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ m)), ← hm_abs]
      rw [hm_eq_abs] at htri
      have hm_half : (|m| : ℝ) / 2 ≤ (|m| : ℝ) - H_eps := by linarith
      have h2 : (|m| : ℝ) / 2 ≤ 2 * (X' : ℝ) * (D_coc j n / (2 : ℝ) ^ j) := by
        have : (n : ℝ) * (D_coc j n / (2 : ℝ) ^ j) ≤ 2 * (X' : ℝ) * (D_coc j n / (2 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_right hn_hi_r (div_nonneg (hD_pos j n).le (by positivity))
        linarith
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
      have : 4 * (X' : ℝ) * ((2 : ℝ) ^ j)⁻¹ * D_coc j n =
          2 * (2 * (X' : ℝ) * (D_coc j n / (2 : ℝ) ^ j)) := by ring
      linarith
    have hm_lt_4X' : m.toNat ≤ 4 * X' := by
      have hm_le_r : (m : ℝ) ≤ 4 * (X' : ℝ) := by
        have h1 : 4 * (X' : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * D_coc j n =
            4 * (X' : ℝ) * (D_coc j n / (2 : ℝ) ^ j) := by
          rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]; ring
        rw [hm_abs] at hm_le_4X'
        rw [h1] at hm_le_4X'
        nlinarith [show (0 : ℝ) ≤ 4 * (X' : ℝ) by positivity]
      have hm_nat_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
      have : (m.toNat : ℝ) ≤ (4 * X' : ℝ) := by
        have hm_r : (m.toNat : ℝ) = (m : ℝ) := by exact_mod_cast hm_nat_eq
        linarith
      exact_mod_cast this
    let k : ℕ := Nat.log 2 m.toNat
    have hk_lt : k < Lmax X' := Nat.lt_succ_of_le (Nat.log_mono_right hm_lt_4X')
    have h2k_le_m : ((2 ^ k : ℕ) : ℤ) ≤ m := by
      have h1 : 2 ^ k ≤ m.toNat := Nat.pow_log_le_self 2 (by omega)
      have h2 : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
      rw [← h2]; exact_mod_cast h1
    have hm_lt_2k : m < 2 * ((2 ^ k : ℕ) : ℤ) := by
      have h1 : m.toNat < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) m.toNat
      have h2 : (m.toNat : ℤ) = m := Int.toNat_of_nonneg (by omega)
      rw [pow_succ'] at h1
      rw [← h2]; exact_mod_cast h1
    have h2k_le_r : (2 : ℝ) ^ (k : ℝ) ≤ (|m| : ℝ) := by
      rw [hm_abs, Real.rpow_natCast]; exact_mod_cast h2k_le_m
    have hfail : ¬ ∀ i ≤ k + ⌊β * (k : ℝ)⌋₊, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ D_coc i m := by
      intro hall
      exact hnoA k hk_lt (by simp only [A12, Finset.mem_filter, Finset.mem_Ico]; exact ⟨⟨h2k_le_m, hm_lt_2k⟩, hall⟩)
    have hstep_res := (two_window_A12_concrete_record_step T D_coc hD_pos hD0 hD_cocycle
      hε hβ0 n j k hjrec).2 X' hX' h2k_le_r hm_le_4X'
    exact ⟨hstep_res.1, hstep_res.2 hfail⟩
  have hFiber_uncond : ∀ (X' : ℕ), 1 ≤ X' → ∀ ℓ < Lmax X', ∀ m ∈ A12 ℓ,
      (((@Finset.filter ℤ (fun n => ∃ j : ℕ, IsRec n j ∧ T^[j] n = m) (Classical.decPred _)
        (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
        F0 * (1 + Real.log (X' : ℝ)) ^ r_real * (X' : ℝ) / (2 : ℝ) ^ ℓ := by
    intro X' hX' ℓ _ m hmA
    have hm_Ico : ((2 ^ ℓ : ℕ) : ℤ) ≤ m ∧ m < 2 * ((2 ^ ℓ : ℕ) : ℤ) := by
      simp only [A12, Finset.mem_filter, Finset.mem_Ico] at hmA
      exact hmA.1
    have h2l_le_m : (2 : ℝ) ^ ℓ ≤ (m : ℝ) := by exact_mod_cast hm_Ico.1
    have h2l_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le h2l_pos h2l_le_m
    have hX'_ge1 : (1 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'
    have hX'_pos : (0 : ℝ) < (X' : ℝ) := by linarith
    have hlogX'_nn : 0 ≤ Real.log (X' : ℝ) := Real.log_nonneg hX'_ge1
    have hlog1_ge1 : (1 : ℝ) ≤ (1 + Real.log (X' : ℝ)) ^ r_real :=
      Real.one_le_rpow (by linarith) hr_nn
    by_cases hm_small : (m : ℝ) < 2 * H_eps + 2
    · have hcard_le : ((@Finset.filter ℤ (fun n => ∃ j : ℕ, IsRec n j ∧ T^[j] n = m)
          (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℝ) ≤ (X' : ℝ) := by
        have h1 := Finset.card_le_card (@Finset.filter_subset ℤ
          (fun n => ∃ j : ℕ, IsRec n j ∧ T^[j] n = m) (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))))
        have h2 : (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))).card = X' := by
          rw [Int.card_Ico]; omega
        rw [h2] at h1; exact_mod_cast h1
      have h2l_le_2H : (2 : ℝ) ^ ℓ ≤ 2 * H_eps + 2 := le_trans h2l_le_m hm_small.le
      have hF0_ge : 2 * H_eps + 2 ≤ F0 := le_max_left _ _
      calc ((@Finset.filter ℤ (fun n => ∃ j : ℕ, IsRec n j ∧ T^[j] n = m)
            (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℝ)
          ≤ (X' : ℝ) := hcard_le
        _ = (2 : ℝ) ^ ℓ * (X' : ℝ) / (2 : ℝ) ^ ℓ := by field_simp [h2l_pos.ne']
        _ ≤ (2 * H_eps + 2) * (X' : ℝ) / (2 : ℝ) ^ ℓ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2l_le_2H hX'_pos.le) h2l_pos.le
        _ ≤ F0 * (1 + Real.log (X' : ℝ)) ^ r_real * (X' : ℝ) / (2 : ℝ) ^ ℓ := by
            apply div_le_div_of_nonneg_right _ h2l_pos.le
            have : 2 * H_eps + 2 ≤ F0 * (1 + Real.log (X' : ℝ)) ^ r_real := by nlinarith
            exact mul_le_mul_of_nonneg_right this hX'_pos.le
    · push Not at hm_small
      classical
      let Fib := @Finset.filter ℤ (fun n => ∃ j : ℕ, IsRec n j ∧ T^[j] n = m)
        (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))
      by_cases hFib_emp : Fib.Nonempty
      · let Jmax : ℕ := ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊
        have hJ_bound : ∀ n ∈ Fib, ∀ j : ℕ, IsRec n j → T^[j] n = m → j ≤ Jmax := by
          intro n hnF j hjrec hTm
          have hnI : n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)) := by
            simp only [Fib, Finset.mem_filter] at hnF; exact hnF.1
          have hn_lo := (Finset.mem_Ico.mp hnI).1
          have hn_hi := (Finset.mem_Ico.mp hnI).2
          have hoff := hrec_offset n j hjrec
          rw [hTm] at hoff
          have hm_abs : |(m : ℝ)| = (m : ℝ) := abs_of_pos hm_pos
          have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < n)
          have htri := abs_sub_abs_le_abs_sub (m : ℝ) ((n : ℝ) * (D_coc j n / (2 : ℝ) ^ j))
          rw [hm_abs, abs_of_pos (mul_pos hn_pos_r (div_pos (hD_pos j n) (by positivity)))] at htri
          have hn_hi_r : (n : ℝ) ≤ 2 * (X' : ℝ) := by exact_mod_cast hn_hi.le
          have hm_le_4 : (m : ℝ) ≤ 4 * (X' : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * D_coc j n := by
            rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
            have h1 : (n : ℝ) * (D_coc j n / (2 : ℝ) ^ j) ≤ 2 * (X' : ℝ) * (D_coc j n / (2 : ℝ) ^ j) :=
              mul_le_mul_of_nonneg_right hn_hi_r (div_nonneg (hD_pos j n).le (by positivity))
            have h2 : 4 * (X' : ℝ) * ((2 : ℝ) ^ j)⁻¹ * D_coc j n =
                2 * (2 * (X' : ℝ) * (D_coc j n / (2 : ℝ) ^ j)) := by ring
            linarith
          have hj_le_r : (j : ℝ) ≤ ε⁻¹ * Real.logb 2 (4 * (X' : ℝ) / (m : ℝ)) := by
            by_cases hj0 : j = 0
            · subst hj0; simp only [Nat.cast_zero]
              have hm_le_4X : (m : ℝ) ≤ 4 * (X' : ℝ) := by
                simp only [Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one, hD0] at hm_le_4
                exact hm_le_4
              exact mul_nonneg (inv_nonneg.mpr hε.le)
                (Real.logb_nonneg (by norm_num) ((one_le_div hm_pos).mpr hm_le_4X))
            · have hU0 := hjrec 0 (by omega)
              simp only [hD0, Real.logb_one, Nat.cast_zero, mul_zero, sub_zero] at hU0
              have hD_le : D_coc j n ≤ (2 : ℝ) ^ ((1 - ε) * (j : ℝ)) := by
                have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by linarith : Real.logb 2 (D_coc j n) ≤ (1 - ε) * (j : ℝ))
                rwa [Real.rpow_logb (by norm_num) (by norm_num) (hD_pos j n)] at h1
              have h2ej : (m : ℝ) ≤ 4 * (X' : ℝ) * (2 : ℝ) ^ (-ε * (j : ℝ)) := by
                calc (m : ℝ) ≤ 4 * (X' : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * D_coc j n := hm_le_4
                  _ ≤ 4 * (X' : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ ((1 - ε) * (j : ℝ)) :=
                      mul_le_mul_of_nonneg_left hD_le (by positivity)
                  _ = 4 * (X' : ℝ) * (2 : ℝ) ^ (-ε * (j : ℝ)) := by
                      rw [mul_assoc, ← Real.rpow_add (by norm_num)]; congr 2; ring
              have hpow : (2 : ℝ) ^ (ε * (j : ℝ)) ≤ 4 * (X' : ℝ) / (m : ℝ) := by
                rw [le_div_iff₀ hm_pos]
                have hpos : (0 : ℝ) < (2 : ℝ) ^ (ε * (j : ℝ)) := by positivity
                have hmul := mul_le_mul_of_nonneg_right h2ej hpos.le
                rw [mul_assoc, ← Real.rpow_add (by norm_num),
                  show -ε * (j : ℝ) + ε * (j : ℝ) = 0 by ring, Real.rpow_zero, mul_one] at hmul
                linarith
              have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow
              rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
              have := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hε.le)
              rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at this
          have hlog_mono : Real.logb 2 (4 * (X' : ℝ) / (m : ℝ)) ≤ Real.logb 2 (4 * (X' : ℝ)) := by
            apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
            exact div_le_self (by positivity) (by linarith)
          have hj_le_J : (j : ℝ) ≤ ε⁻¹ * Real.logb 2 (4 * (X' : ℝ)) :=
            hj_le_r.trans (mul_le_mul_of_nonneg_left hlog_mono (inv_nonneg.mpr hε.le))
          exact Nat.le_floor hj_le_J
        let ProdSet : Finset ℕ :=
          if isDec then
            ((Finset.range (2 * Jmax + 1)) ×ˢ ((Finset.range (Jmax + 1)) ×ˢ (Finset.range (Jmax + 1)))).image
              (fun p => 3 ^ p.1 * 5 ^ p.2.1 * 7 ^ p.2.2)
          else
            (Finset.range (Jmax + 1)).image (fun e => 3 ^ e)
        have hProd_card : (ProdSet.card : ℝ) ≤ ((2 * Jmax + 1 : ℕ) : ℝ) ^ r_nat := by
          cases isDec with
          | false =>
            simp only [ProdSet, r_nat, Bool.false_eq_true, ↓reduceIte, pow_one]
            have h1 : ((Finset.range (Jmax + 1)).image (fun e => 3 ^ e)).card ≤ Jmax + 1 :=
              Finset.card_image_le.trans (by simp)
            have h2 : Jmax + 1 ≤ 2 * Jmax + 1 := by omega
            exact_mod_cast h1.trans h2
          | true =>
            simp only [ProdSet, r_nat, ↓reduceIte]
            have h1 : (((Finset.range (2 * Jmax + 1)) ×ˢ
                ((Finset.range (Jmax + 1)) ×ˢ (Finset.range (Jmax + 1)))).image
                (fun p => 3 ^ p.1 * 5 ^ p.2.1 * 7 ^ p.2.2)).card ≤
                (2 * Jmax + 1) * ((Jmax + 1) * (Jmax + 1)) := by
              refine Finset.card_image_le.trans ?_
              simp [Finset.card_product]
            have h2 : (2 * Jmax + 1) * ((Jmax + 1) * (Jmax + 1)) ≤ (2 * Jmax + 1) ^ 3 := by
              have : Jmax + 1 ≤ 2 * Jmax + 1 := by omega
              calc (2 * Jmax + 1) * ((Jmax + 1) * (Jmax + 1))
                  ≤ (2 * Jmax + 1) * ((2 * Jmax + 1) * (2 * Jmax + 1)) :=
                    Nat.mul_le_mul_left _ (Nat.mul_le_mul this this)
                _ = (2 * Jmax + 1) ^ 3 := by ring
            exact_mod_cast h1.trans h2
        let FibA : ℕ → Finset ℕ := fun A =>
          @Finset.filter ℕ (fun n_nat => ∃ j ≤ Jmax, IsRec (n_nat : ℤ) j ∧ T^[j] (n_nat : ℤ) = m ∧
              D_coc j (n_nat : ℤ) = (A : ℝ))
            (Classical.decPred _) (Finset.Ico X' (2 * X'))
        have hFib_le_sum : Fib.card ≤ ∑ A ∈ ProdSet, (FibA A).card := by
          have hmap : Fib.image Int.toNat ⊆ ProdSet.biUnion FibA := by
            intro n_nat hn_im
            obtain ⟨n, hnF, rfl⟩ := Finset.mem_image.mp hn_im
            have hnF' := hnF
            simp only [Fib, Finset.mem_filter] at hnF'
            obtain ⟨hnI, j, hjrec, hTm⟩ := hnF'
            have hn_lo := (Finset.mem_Ico.mp hnI).1
            have hn_hi := (Finset.mem_Ico.mp hnI).2
            have hn_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
            have hjJ := hJ_bound n hnF j hjrec hTm
            have hfac := prod_a_step_factor isDec T n j
            cases isDec with
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hfac
              obtain ⟨e3, he3, he3_le⟩ := hfac
              refine Finset.mem_biUnion.mpr ⟨3 ^ e3, ?_, ?_⟩
              · simp only [ProdSet, Bool.false_eq_true, ↓reduceIte, Finset.mem_image, Finset.mem_range]
                exact ⟨e3, by omega, rfl⟩
              · simp only [FibA, Finset.mem_filter, Finset.mem_Ico]
                refine ⟨⟨by omega, by omega⟩, j, hjJ, by rwa [hn_eq], by rwa [hn_eq], ?_⟩
                rw [hn_eq]; dsimp only [D_coc, a_step]
                simp only [Bool.false_eq_true, ↓reduceIte]
                rw [← Int.cast_prod, he3]; norm_cast
            | true =>
              simp only [↓reduceIte] at hfac
              obtain ⟨e3, e5, e7, hprod, h3, h5, h7⟩ := hfac
              refine Finset.mem_biUnion.mpr ⟨3 ^ e3 * 5 ^ e5 * 7 ^ e7, ?_, ?_⟩
              · simp only [ProdSet, ↓reduceIte, Finset.mem_image, Finset.mem_product, Finset.mem_range]
                refine ⟨(e3, (e5, e7)), ⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega⟩, rfl⟩
              · simp only [FibA, Finset.mem_filter, Finset.mem_Ico]
                refine ⟨⟨by omega, by omega⟩, j, hjJ, by rwa [hn_eq], by rwa [hn_eq], ?_⟩
                rw [hn_eq]; dsimp only [D_coc, a_step]
                simp only [↓reduceIte]
                rw [← Int.cast_prod, hprod]; norm_cast
          have hinj : Set.InjOn Int.toNat (Fib : Set ℤ) := by
            intro x hx y hy hxy
            have hx' := Finset.mem_coe.mp hx; simp only [Fib, Finset.mem_filter] at hx'
            have hy' := Finset.mem_coe.mp hy; simp only [Fib, Finset.mem_filter] at hy'
            have hx1 : (0 : ℤ) ≤ x := le_trans (by positivity) (Finset.mem_Ico.mp hx'.1).1
            have hy1 : (0 : ℤ) ≤ y := le_trans (by positivity) (Finset.mem_Ico.mp hy'.1).1
            have hx_eq := Int.toNat_of_nonneg hx1
            have hy_eq := Int.toNat_of_nonneg hy1
            omega
          calc Fib.card = (Fib.image Int.toNat).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (ProdSet.biUnion FibA).card := Finset.card_le_card hmap
            _ ≤ ∑ A ∈ ProdSet, (FibA A).card := Finset.card_biUnion_le
        have hFibA_bd : ∀ A ∈ ProdSet, ((FibA A).card : ℝ) ≤ 3 * (8 * H_eps + 4) * (X' : ℝ) / (m : ℝ) := by
          intro A _
          by_cases hA_ne : (FibA A).Nonempty
          · obtain ⟨n0, hn0⟩ := hA_ne
            have hn0' := hn0; simp only [FibA, Finset.mem_filter] at hn0'
            obtain ⟨hn0I, j0, hj0_le, hj0_rec, hj0_m, hD0_eq⟩ := hn0'
            have hA_pos : (0 : ℝ) < (A : ℝ) := hD0_eq ▸ hD_pos j0 (n0 : ℤ)
            have hA_abs : |(A : ℝ)| = (A : ℝ) := abs_of_pos hA_pos
            have hm_abs : |(m : ℝ)| = (m : ℝ) := abs_of_pos hm_pos
            have hA_abs_pos : (0 : ℝ) < |(A : ℝ)| := by rwa [hA_abs]
            have hm_abs_ge : 2 * H_eps + 2 ≤ |(m : ℝ)| := by rwa [hm_abs]
            let Jset : Finset ℕ := @Finset.filter ℕ (fun j =>
              ∃ n ∈ Finset.Ico X' (2 * X'), IsRec (n : ℤ) j ∧ T^[j] (n : ℤ) = m ∧ D_coc j (n : ℤ) = (A : ℝ))
              (Classical.decPred _) (Finset.range (Jmax + 1))
            have hJset_ne : Jset.Nonempty := by
              refine ⟨j0, ?_⟩
              simp only [Jset, Finset.mem_filter, Finset.mem_range]
              exact ⟨by omega, n0, hn0I, hj0_rec, hj0_m, hD0_eq⟩
            have hJset_card : Jset.card ≤ 3 := by
              let jmin := Jset.min' hJset_ne
              let jmax := Jset.max' hJset_ne
              have hjmin_mem := Jset.min'_mem hJset_ne
              have hjmax_mem := Jset.max'_mem hJset_ne
              have hj_le : jmin ≤ jmax := Finset.min'_le Jset jmax hjmax_mem
              simp only [Jset, Finset.mem_filter] at hjmin_mem hjmax_mem
              obtain ⟨n1, hn1I, h1r, h1m, h1D⟩ := hjmin_mem.2
              obtain ⟨n2, hn2I, h2r, h2m, h2D⟩ := hjmax_mem.2
              have hoff1 := hrec_offset (n1 : ℤ) jmin h1r; rw [h1m, h1D] at hoff1
              have hoff2 := hrec_offset (n2 : ℤ) jmax h2r; rw [h2m, h2D] at hoff2
              have hbr1 := record_fiber_power_bracket (b := 2) (H := H_eps) (X := (X' : ℝ))
                (by norm_num) hH_pos.le hX'_pos hA_abs_pos
                (by exact_mod_cast (Finset.mem_Ico.mp hn1I).1)
                (by exact_mod_cast (Finset.mem_Ico.mp hn1I).2.le) hm_abs_ge hoff1
              have hbr2 := record_fiber_power_bracket (b := 2) (H := H_eps) (X := (X' : ℝ))
                (by norm_num) hH_pos.le hX'_pos hA_abs_pos
                (by exact_mod_cast (Finset.mem_Ico.mp hn2I).1)
                (by exact_mod_cast (Finset.mem_Ico.mp hn2I).2.le) hm_abs_ge hoff2
              have hgap := record_fiber_exponent_gap_le_two (b := 2) (by norm_num)
                (div_pos (mul_pos hX'_pos hA_abs_pos) (by linarith))
                hj_le hbr1.1 hbr2.2.1 hbr1.2.2
              have hsub : Jset ⊆ Finset.Icc jmin (jmin + 2) := by
                intro j hj
                have hlo := Finset.min'_le Jset j hj
                have hhi := Finset.le_max' Jset j hj
                exact Finset.mem_Icc.mpr ⟨hlo, by omega⟩
              calc Jset.card ≤ (Finset.Icc jmin (jmin + 2)).card := Finset.card_le_card hsub
                _ = 3 := by rw [Nat.card_Icc]; omega
            let FibAj : ℕ → Finset ℕ := fun j =>
              @Finset.filter ℕ (fun n_nat => IsRec (n_nat : ℤ) j ∧ T^[j] (n_nat : ℤ) = m ∧
                D_coc j (n_nat : ℤ) = (A : ℝ)) (Classical.decPred _) (Finset.Ico X' (2 * X'))
            have hFibA_sub : FibA A ⊆ Jset.biUnion FibAj := by
              intro n hn
              simp only [FibA, Finset.mem_filter] at hn
              obtain ⟨hnI, j, hjJ, hjr, hjm, hjD⟩ := hn
              refine Finset.mem_biUnion.mpr ⟨j, ?_, ?_⟩
              · simp only [Jset, Finset.mem_filter, Finset.mem_range]
                exact ⟨by omega, n, hnI, hjr, hjm, hjD⟩
              · simp only [FibAj, Finset.mem_filter]
                exact ⟨hnI, hjr, hjm, hjD⟩
            have hFibAj_bd : ∀ j ∈ Jset, ((FibAj j).card : ℝ) ≤ (8 * H_eps + 4) * (X' : ℝ) / (m : ℝ) := by
              intro j _
              by_cases hne : (FibAj j).Nonempty
              · let nlo := (FibAj j).min' hne
                let nhi := (FibAj j).max' hne
                have hnlo_m := Finset.min'_mem (FibAj j) hne
                have hnhi_m := Finset.max'_mem (FibAj j) hne
                simp only [FibAj, Finset.mem_filter] at hnlo_m hnhi_m
                obtain ⟨hnloI, hlor, hlom, hloD⟩ := hnlo_m
                obtain ⟨hnhiI, hhir, hhim, hhiD⟩ := hnhi_m
                have hoff1 := hrec_offset (nlo : ℤ) j hlor; rw [hlom, hloD] at hoff1
                have hoff2 := hrec_offset (nhi : ℤ) j hhir; rw [hhim, hhiD] at hoff2
                have hbr := record_fiber_power_bracket (b := 2) (H := H_eps) (X := (X' : ℝ))
                  (by norm_num) hH_pos.le hX'_pos hA_abs_pos
                  (by exact_mod_cast (Finset.mem_Ico.mp hnloI).1)
                  (by exact_mod_cast (Finset.mem_Ico.mp hnloI).2.le) hm_abs_ge hoff1
                have hwid := record_fiber_start_interval_width (b := 2) (H := H_eps) (X := (X' : ℝ))
                  (by norm_num) hH_pos.le hA_abs_pos hm_abs_ge hbr.2.1 hoff1 hoff2
                have hlo_le_hi : nlo ≤ nhi := Finset.min'_le _ nhi (Finset.max'_mem _ hne)
                have hle_diff : ((nhi - nlo : ℕ) : ℝ) ≤ 8 * H_eps * (X' : ℝ) / (m : ℝ) := by
                  have habs : |(nlo : ℝ) - (nhi : ℝ)| = ((nhi - nlo : ℕ) : ℝ) := by
                    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hlo_le_hi)),
                      Nat.cast_sub hlo_le_hi]
                  have hwid_le := hwid.1.trans hwid.2
                  push_cast at hwid_le
                  rw [habs, hm_abs] at hwid_le
                  exact hwid_le
                have hsub : FibAj j ⊆ Finset.Icc nlo nhi := fun n hn =>
                  Finset.mem_Icc.mpr ⟨Finset.min'_le _ n hn, Finset.le_max' _ n hn⟩
                have hcard_le : ((FibAj j).card : ℝ) ≤ ((nhi - nlo : ℕ) : ℝ) + 1 := by
                  have h1 : (FibAj j).card ≤ nhi + 1 - nlo := by
                    simpa [Nat.card_Icc] using Finset.card_le_card hsub
                  have h2 : nhi + 1 - nlo = (nhi - nlo) + 1 := by omega
                  rw [h2] at h1
                  exact_mod_cast h1
                have hm_le_4X : (m : ℝ) ≤ 4 * (X' : ℝ) := by
                  have hD_le1 : (A : ℝ) / (2 : ℝ) ^ j ≤ 1 := by
                    rw [← hloD]
                    by_cases hj0 : j = 0
                    · subst hj0; simp [D_coc]
                    · have hU0 := hlor 0 (by omega)
                      simp only [hD0, Real.logb_one, Nat.cast_zero, mul_zero, sub_zero] at hU0
                      have hlog_le : Real.logb 2 (D_coc j (nlo : ℤ)) ≤ (j : ℝ) := by
                        have : 0 ≤ ε * (j : ℝ) := by positivity
                        linarith
                      have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
                      rw [Real.rpow_logb (by norm_num) (by norm_num) (hD_pos j (nlo : ℤ)),
                        Real.rpow_natCast] at h1
                      exact (div_le_one (by positivity)).mpr h1
                  have hnlo_pos : 0 < nlo := lt_of_lt_of_le (by omega : 0 < X') (Finset.mem_Ico.mp hnloI).1
                  have htri := abs_sub_abs_le_abs_sub (m : ℝ) ((nlo : ℝ) * ((A : ℝ) / (2 : ℝ) ^ j))
                  rw [hm_abs, abs_of_pos (mul_pos (by exact_mod_cast hnlo_pos) (by positivity))] at htri
                  have hnlo_hi : (nlo : ℝ) ≤ 2 * (X' : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hnloI).2.le
                  have hmul_le : (nlo : ℝ) * ((A : ℝ) / (2 : ℝ) ^ j) ≤ 2 * (X' : ℝ) := by
                    calc (nlo : ℝ) * ((A : ℝ) / (2 : ℝ) ^ j)
                        ≤ (nlo : ℝ) * 1 := mul_le_mul_of_nonneg_left hD_le1 (by positivity)
                      _ = (nlo : ℝ) := mul_one _
                      _ ≤ 2 * (X' : ℝ) := hnlo_hi
                  have hoff1' : |(m : ℝ) - (nlo : ℝ) * ((A : ℝ) / (2 : ℝ) ^ j)| ≤ H_eps := by
                    simpa only [Int.cast_natCast] using hoff1
                  linarith
                have hone_le : (1 : ℝ) ≤ 4 * (X' : ℝ) / (m : ℝ) := (one_le_div hm_pos).mpr hm_le_4X
                have : 8 * H_eps * (X' : ℝ) / (m : ℝ) + 4 * (X' : ℝ) / (m : ℝ) =
                    (8 * H_eps + 4) * (X' : ℝ) / (m : ℝ) := by ring
                linarith
              · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
                positivity
            have hcard_un : ((FibA A).card : ℝ) ≤ ∑ j ∈ Jset, ((FibAj j).card : ℝ) := by
              have h1 := (Finset.card_le_card hFibA_sub).trans Finset.card_biUnion_le
              exact_mod_cast h1
            calc ((FibA A).card : ℝ) ≤ ∑ j ∈ Jset, ((FibAj j).card : ℝ) := hcard_un
              _ ≤ ∑ _j ∈ Jset, ((8 * H_eps + 4) * (X' : ℝ) / (m : ℝ)) := Finset.sum_le_sum hFibAj_bd
              _ = (Jset.card : ℝ) * ((8 * H_eps + 4) * (X' : ℝ) / (m : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ 3 * ((8 * H_eps + 4) * (X' : ℝ) / (m : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hJset_card) (by positivity)
              _ = 3 * (8 * H_eps + 4) * (X' : ℝ) / (m : ℝ) := by ring
          · rw [Finset.not_nonempty_iff_eq_empty.mp hA_ne, Finset.card_empty, Nat.cast_zero]
            positivity
        have h2J_le : ((2 * Jmax + 1 : ℕ) : ℝ) ≤ C_E * (1 + Real.log (X' : ℝ)) := by
          have hJ_r : (Jmax : ℝ) ≤ ε⁻¹ * Real.logb 2 (4 * (X' : ℝ)) :=
            Nat.floor_le (mul_nonneg (inv_nonneg.mpr hε.le)
              (Real.logb_nonneg (by norm_num) (by linarith)))
          have hlog4X : Real.log (4 * (X' : ℝ)) ≤ (1 + Real.log 4) * (1 + Real.log (X' : ℝ)) := by
            rw [Real.log_mul (by norm_num) hX'_pos.ne']
            have hln4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            nlinarith
          have h1 : 2 * (Jmax : ℝ) + 1 ≤
              (2 * ε⁻¹ * (1 + Real.log 4) / Real.log 2) * (1 + Real.log (X' : ℝ)) + 1 := by
            unfold Real.logb at hJ_r
            have hcoef_nn : 0 ≤ 2 * ε⁻¹ / Real.log 2 := by positivity
            have hmul := mul_le_mul_of_nonneg_left hlog4X hcoef_nn
            have hl : 2 * ε⁻¹ / Real.log 2 * Real.log (4 * (X' : ℝ)) =
                2 * (ε⁻¹ * (Real.log (4 * (X' : ℝ)) / Real.log 2)) := by ring
            have hr : 2 * ε⁻¹ / Real.log 2 * ((1 + Real.log 4) * (1 + Real.log (X' : ℝ))) =
                (2 * ε⁻¹ * (1 + Real.log 4) / Real.log 2) * (1 + Real.log (X' : ℝ)) := by ring
            linarith
          have hcast : ((2 * Jmax + 1 : ℕ) : ℝ) = 2 * (Jmax : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          dsimp only [C_E]
          nlinarith
        have hProd_pow : (ProdSet.card : ℝ) ≤ C_E ^ r_nat * (1 + Real.log (X' : ℝ)) ^ r_real := by
          rw [← hr_eq, Real.rpow_natCast]
          calc (ProdSet.card : ℝ) ≤ ((2 * Jmax + 1 : ℕ) : ℝ) ^ r_nat := hProd_card
            _ ≤ (C_E * (1 + Real.log (X' : ℝ))) ^ r_nat := pow_le_pow_left₀ (by positivity) h2J_le r_nat
            _ = C_E ^ r_nat * (1 + Real.log (X' : ℝ)) ^ r_nat := mul_pow _ _ _
        have hm_ge_2l : (X' : ℝ) / (m : ℝ) ≤ (X' : ℝ) / (2 : ℝ) ^ ℓ :=
          div_le_div_of_nonneg_left hX'_pos.le h2l_pos h2l_le_m
        have hF0_ge : 3 * (8 * H_eps + 4) * C_E ^ r_nat ≤ F0 := le_max_right _ _
        calc (Fib.card : ℝ) ≤ ∑ A ∈ ProdSet, ((FibA A).card : ℝ) := by exact_mod_cast hFib_le_sum
          _ ≤ ∑ _A ∈ ProdSet, (3 * (8 * H_eps + 4) * (X' : ℝ) / (m : ℝ)) := Finset.sum_le_sum hFibA_bd
          _ = (ProdSet.card : ℝ) * (3 * (8 * H_eps + 4) * (X' : ℝ) / (m : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (C_E ^ r_nat * (1 + Real.log (X' : ℝ)) ^ r_real) *
                (3 * (8 * H_eps + 4) * (X' : ℝ) / (2 : ℝ) ^ ℓ) := by
              refine mul_le_mul hProd_pow ?_ (by positivity) (by positivity)
              have h3 : 0 ≤ 3 * (8 * H_eps + 4) := by positivity
              calc 3 * (8 * H_eps + 4) * (X' : ℝ) / (m : ℝ)
                  = 3 * (8 * H_eps + 4) * ((X' : ℝ) / (m : ℝ)) := by ring
                _ ≤ 3 * (8 * H_eps + 4) * ((X' : ℝ) / (2 : ℝ) ^ ℓ) :=
                    mul_le_mul_of_nonneg_left hm_ge_2l h3
                _ = 3 * (8 * H_eps + 4) * (X' : ℝ) / (2 : ℝ) ^ ℓ := by ring
          _ = (3 * (8 * H_eps + 4) * C_E ^ r_nat) * (1 + Real.log (X' : ℝ)) ^ r_real * (X' : ℝ) / (2 : ℝ) ^ ℓ := by ring
          _ ≤ F0 * (1 + Real.log (X' : ℝ)) ^ r_real * (X' : ℝ) / (2 : ℝ) ^ ℓ := by
              apply div_le_div_of_nonneg_right _ h2l_pos.le
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right hF0_ge (Real.rpow_nonneg (by linarith) _)) hX'_pos.le
      · change ((Fib.card : ℕ) : ℝ) ≤ _
        rw [Finset.not_nonempty_iff_eq_empty.mp hFib_emp, Finset.card_empty, Nat.cast_zero]
        positivity
  refine ⟨⟨Y_rec, F0, hYrec_ge1, hF0_nn, hRec0_uncond, hRec_step_uncond, hFiber_uncond⟩, ?_⟩
  intro hA12_shell suppS wS hwS_nn hSuppS_range hwS_bound hTV hNarrow hLateS hLateH
  let Y0 : ℝ := max (2 * H_eps + 3) (max 3 ((2 * α / η) ^ (2 / η) + 1))
  have hY0_ge3 : 3 ≤ Y0 := le_trans (le_max_left _ _) (le_max_right _ _)
  have hY0_pos : 0 < Y0 := by linarith
  let C_shell : ℝ := max C1 ((2 : ℝ) ^ (g' * (k0 : ℝ)))
  let C_base0 : ℝ := ((2 : ℝ) ^ g' / (1 - (2 : ℝ) ^ (-g'))) * (F0 * (1 + α ^ (2 : ℕ)) ^ r_real) * C_shell
  let C_base : ℝ := max 1 (C_w * ((α ^ (2 : ℕ) - α) / Real.log 2 + 2 * α)) * C_base0
  let m_late : ℕ := ⌈h / η⌉₊
  let K_late : ℝ := (m_late.factorial : ℝ) * (α / c_late) ^ m_late
  let K_shell : ℝ := max C_base
    (2 * (C_H * (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) +
      C_late * K_late / (1 - Real.exp (-(c_late * (α - 1) / α)))) + C_TV * α ^ D + C_late * K_late))
  let K_h : ℝ := max (2 * K_shell * (2 : ℝ) ^ h) (Y0 ^ h) + 1
  have hKh_pos : 0 < K_h := by
    have : 0 ≤ max (2 * K_shell * (2 : ℝ) ^ h) (Y0 ^ h) :=
      le_trans (Real.rpow_pos_of_pos hY0_pos h).le (le_max_right _ _)
    linarith
  refine ⟨K_h, hKh_pos, fun X Y hX1 hY1 => ?_⟩
  have hX_pos : 0 < X := by linarith
  have hY_pos : 0 < Y := by linarith
  by_cases hY_small : Y < Y0
  · have hcard_le_X : (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_h * Real.log (2 * X)⌉₊)
          (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋)).card : ℕ) : ℝ) ≤ X := by
      have h1 : (@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_h * Real.log (2 * X)⌉₊)
          (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋)).card ≤ (Finset.Icc (1 : ℤ) ⌊X⌋).card :=
        Finset.card_le_card (@Finset.filter_subset ℤ (staysAbove T ⌊Y⌋ ⌈C_h * Real.log (2 * X)⌉₊)
          (Classical.decPred _) _)
      have h2 : ((Finset.Icc (1 : ℤ) ⌊X⌋).card : ℝ) ≤ X := by
        rw [Int.card_Icc]
        have hfl_nn : (0 : ℤ) ≤ ⌊X⌋ := Int.floor_nonneg.mpr hX_pos.le
        have hto : ((⌊X⌋ + 1 - 1).toNat : ℝ) = (⌊X⌋ : ℝ) := by
          have : ((⌊X⌋ + 1 - 1).toNat : ℤ) = ⌊X⌋ := by omega
          exact_mod_cast this
        rw [hto]
        exact Int.floor_le X
      exact le_trans (by exact_mod_cast h1) h2
    have h1_le : (1 : ℝ) ≤ Y0 ^ h * Y ^ (-h) := by
      rw [Real.rpow_neg hY_pos.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hY_pos h)]
      exact Real.rpow_le_rpow hY_pos.le hY_small.le hh.le
    have hY0_le_Kh : Y0 ^ h ≤ K_h := le_trans (le_max_right _ _) (by dsimp only [K_h]; linarith)
    calc (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_h * Real.log (2 * X)⌉₊)
            (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋)).card : ℕ) : ℝ)
        ≤ X := hcard_le_X
      _ ≤ X * (Y0 ^ h * Y ^ (-h)) := by nlinarith
      _ = Y0 ^ h * X * Y ^ (-h) := by ring
      _ ≤ K_h * X * Y ^ (-h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hY0_le_Kh hX_pos.le)
            (Real.rpow_pos_of_pos hY_pos (-h)).le
  · push Not at hY_small
    let Y_int : ℤ := ⌊Y⌋
    have hYint_ge_sub : Y - 1 ≤ (Y_int : ℝ) := (Int.sub_one_lt_floor Y).le
    have hYint_ge2H : 2 * H_eps + 2 ≤ (Y_int : ℝ) := by
      have : 2 * H_eps + 3 ≤ Y := le_trans (le_max_left _ _) hY_small
      linarith
    have hYint_ge2 : (2 : ℝ) ≤ (Y_int : ℝ) := by
      have : 3 ≤ Y := le_trans hY0_ge3 hY_small
      linarith
    have hYint_ge1_z : (1 : ℤ) ≤ Y_int := by exact_mod_cast (by linarith : (1 : ℝ) ≤ (Y_int : ℝ))
    have hYint_guard : (Y_int : ℝ) ≤ (Real.exp ((Y_int : ℝ) ^ η)) ^ (1 / α) := by
      apply tower_guard_threshold hα hη
      refine max_le hYint_ge2 ?_
      have : (2 * α / η) ^ (2 / η) + 1 ≤ Y :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY_small
      linarith
    have hZ_ge2 : (2 : ℝ) ≤ (Real.exp ((Y_int : ℝ) ^ η)) ^ (1 / α) := le_trans hYint_ge2 hYint_guard
    have hZ_gt1 : (1 : ℝ) < (Real.exp ((Y_int : ℝ) ^ η)) ^ (1 / α) := by linarith
    have htransfer := (two_window_conditional_shell_transfer T hYint_ge1_z hε hβ hg' hh hr_nn hη
      hα hD hC_step hC_TV hC_late hC_H hF0_nn hC1 hC_w hc_late hh_gap hhD hYint_guard
      k0 A12 (fun ℓ => @Finset.filter_subset ℤ _ (Classical.decPred _) _) hA12_shell IsRec Lmax
      (fun _ _ _ n _ => hRec0_uncond n)
      (fun X' hX' _ n hn j hjrec hmY hnoA =>
        hRec_step_uncond X' hX' n hn j hjrec (lt_of_le_of_lt hYint_ge2H hmY) hnoA)
      (fun X' hX' _ ℓ hℓ m hm => hFiber_uncond X' hX' ℓ hℓ m hm)
      suppS wS hwS_nn
      (fun u hu_gt _ n hn => hSuppS_range u (lt_trans hZ_gt1 hu_gt) n hn)
      (fun u hu_gt _ n hn => hwS_bound u (lt_trans hZ_gt1 hu_gt) n hn)
      (fun v hv E => hTV v (le_trans hZ_ge2 hv) E)
      (fun X' hX' E => hNarrow X' (by
        have hZ2 : (2 : ℝ) ≤ Real.exp ((Y_int : ℝ) ^ η) := by
          have : (Y_int : ℝ) ≤ Real.exp ((Y_int : ℝ) ^ η) := by
            calc (Y_int : ℝ) ≤ (Real.exp ((Y_int : ℝ) ^ η)) ^ (1 / α) := hYint_guard
              _ ≤ (Real.exp ((Y_int : ℝ) ^ η)) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (by positivity))
                    ((div_le_one (by linarith)).mpr hα.le)
              _ = Real.exp ((Y_int : ℝ) ^ η) := Real.rpow_one _
          linarith
        have : (2 : ℝ) < (X' : ℝ) := lt_of_le_of_lt hZ2 hX'
        exact_mod_cast this.le) E)
      (fun v hv => hLateS v (le_trans hZ_ge2 hv))
      (fun X' hX' => hLateH X' (by
        have hZ2 : (2 : ℝ) ≤ Real.exp ((Y_int : ℝ) ^ η) := by
          have : (Y_int : ℝ) ≤ Real.exp ((Y_int : ℝ) ^ η) := by
            calc (Y_int : ℝ) ≤ (Real.exp ((Y_int : ℝ) ^ η)) ^ (1 / α) := hYint_guard
              _ ≤ (Real.exp ((Y_int : ℝ) ^ η)) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (Real.one_le_exp (by positivity))
                    ((div_le_one (by linarith)).mpr hα.le)
              _ = Real.exp ((Y_int : ℝ) ^ η) := Real.rpow_one _
          linarith
        have : (2 : ℝ) < (X' : ℝ) := lt_of_le_of_lt hZ2 hX'
        exact_mod_cast this.le))).2.2
    let Xn : ℕ := ⌊X⌋₊
    have hXn1 : 1 ≤ Xn := Nat.le_floor (by simpa using hX1)
    have hXn_eq : (Xn : ℤ) = ⌊X⌋ := by
      symm
      refine Int.floor_eq_iff.mpr ⟨?_, ?_⟩
      · exact_mod_cast Nat.floor_le hX_pos.le
      · exact_mod_cast Nat.lt_floor_add_one X
    have hXn_le_X : (Xn : ℝ) ≤ X := Nat.floor_le hX_pos.le
    have hCh_nn : 0 ≤ C_h := by
      dsimp only [C_h]
      have h1 : 0 ≤ max 2 (α ^ (2 : ℕ)) * ε⁻¹ / Real.log 2 := by
        have : (0 : ℝ) ≤ max 2 (α ^ (2 : ℕ)) := le_trans (by norm_num) (le_max_left _ _)
        positivity
      have h2 : 0 ≤ (Real.log 2)⁻¹ := by positivity
      have h3 : 0 ≤ (C_step + α) / (α - 1) := div_nonneg (by linarith) (by linarith)
      linarith
    have hdead_le : ⌈C_h * Real.log (2 * (Xn : ℝ))⌉₊ ≤ ⌈C_h * Real.log (2 * X)⌉₊ := by
      apply Nat.ceil_mono
      apply mul_le_mul_of_nonneg_left _ hCh_nn
      exact Real.log_le_log (by positivity) (by linarith)
    have hsub_dead : @Finset.filter ℤ (staysAbove T Y_int ⌈C_h * Real.log (2 * X)⌉₊)
          (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋) ⊆
        @Finset.filter ℤ (staysAbove T Y_int ⌈C_h * Real.log (2 * (Xn : ℝ))⌉₊)
          (Classical.decPred _) (Finset.Icc (1 : ℤ) (Xn : ℤ)) := by
      intro n hn
      rw [← hXn_eq] at hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, fun j hj => hn.2 j (le_trans hj hdead_le)⟩
    have hY_half : Y / 2 ≤ (Y_int : ℝ) := by
      have : 2 ≤ Y := le_trans (by linarith : (2 : ℝ) ≤ 3) (le_trans hY0_ge3 hY_small)
      linarith
    have hYpow_le : (Y_int : ℝ) ^ (-h) ≤ (2 : ℝ) ^ h * Y ^ (-h) := by
      have h1 : (Y_int : ℝ) ^ (-h) ≤ (Y / 2) ^ (-h) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by positivity)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) h)
          (Real.rpow_le_rpow (by positivity) hY_half hh.le)
      have h2 : (Y / 2) ^ (-h) = (2 : ℝ) ^ h * Y ^ (-h) := by
        rw [Real.div_rpow hY_pos.le (by norm_num), Real.rpow_neg hY_pos.le,
          Real.rpow_neg (by norm_num), div_inv_eq_mul, mul_comm]
      linarith
    have hKshell_nn : 0 ≤ K_shell := by
      have hC_shell_nn : 0 ≤ C_shell := le_trans hC1 (le_max_left _ _)
      have h1m2g_pos : 0 < 1 - (2 : ℝ) ^ (-g') :=
        sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
      have hCb0_nn : 0 ≤ C_base0 := by
        dsimp only [C_base0]
        exact mul_nonneg (mul_nonneg (div_nonneg (by positivity) h1m2g_pos.le)
          (mul_nonneg hF0_nn (Real.rpow_nonneg (by positivity) _))) hC_shell_nn
      exact le_trans (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hCb0_nn) (le_max_left _ _)
    have h2Ks_le : 2 * K_shell * (2 : ℝ) ^ h ≤ K_h := le_trans (le_max_left _ _) (by dsimp only [K_h]; linarith)
    calc (((@Finset.filter ℤ (staysAbove T Y_int ⌈C_h * Real.log (2 * X)⌉₊)
            (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋)).card : ℕ) : ℝ)
        ≤ (((@Finset.filter ℤ (staysAbove T Y_int ⌈C_h * Real.log (2 * (Xn : ℝ))⌉₊)
            (Classical.decPred _) (Finset.Icc (1 : ℤ) (Xn : ℤ))).card : ℕ) : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub_dead
      _ ≤ 2 * K_shell * (Xn : ℝ) * (Y_int : ℝ) ^ (-h) := htransfer Xn hXn1
      _ ≤ 2 * K_shell * X * ((2 : ℝ) ^ h * Y ^ (-h)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hXn_le_X (by positivity))
            hYpow_le (Real.rpow_pos_of_pos (by linarith) _).le (by positivity)
      _ = (2 * K_shell * (2 : ℝ) ^ h) * X * Y ^ (-h) := by ring
      _ ≤ K_h * X * Y ^ (-h) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2Ks_le hX_pos.le)
            (Real.rpow_pos_of_pos hY_pos (-h)).le

/-! ## 2. Theorem 5(b) Intervening Classical Reductions -/

private theorem T3_oddCount_succ (i n : ℕ) :
    T3OddCount (i + 1) n = T3OddCount i n + (if T3^[i] n % 2 = 1 then 1 else 0) := by
  unfold T3OddCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

private theorem T3_iter_upper_of_stays_ge {n : ℕ} (hn1 : 1 ≤ n)
    (hge : ∀ j : ℕ, 1 ≤ j → n ≤ T3^[j] n) (i : ℕ) :
    (T3^[i] n : ℝ) ≤
      (n : ℝ) * (3 : ℝ) ^ (T3OddCount i n) * (2 : ℝ) ^ (-(i : ℝ)) *
        (1 + 1 / (3 * (n : ℝ))) ^ i := by
  induction i with
  | zero => simp [T3OddCount]
  | succ i ih =>
    rw [T3_oddCount_succ, Function.iterate_succ_apply']
    have hx_ge_n : n ≤ T3^[i] n := by
      cases i with
      | zero => exact le_rfl
      | succ i' => exact hge (i' + 1) (by omega)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hx_pos : (0 : ℝ) < (T3^[i] n : ℝ) := lt_of_lt_of_le hn_pos (by exact_mod_cast hx_ge_n)
    have h1p_ge1 : (1 : ℝ) ≤ 1 + 1 / (3 * (n : ℝ)) := by
      have : (0 : ℝ) ≤ 1 / (3 * (n : ℝ)) := by positivity
      linarith
    by_cases hev : T3^[i] n % 2 = 0
    · have hodd : ¬ (T3^[i] n % 2 = 1) := by omega
      rw [if_neg hodd, add_zero]
      have hstep : (T3 (T3^[i] n) : ℝ) = (T3^[i] n : ℝ) / 2 := by
        have hT : T3 (T3^[i] n) = T3^[i] n / 2 := by rw [T3, if_pos hev]
        rw [hT]
        have : 2 * (T3^[i] n / 2) = T3^[i] n := by omega
        have hr : (2 : ℝ) * ((T3^[i] n / 2 : ℕ) : ℝ) = (T3^[i] n : ℝ) := by exact_mod_cast this
        linarith
      rw [hstep]
      have hpow2 : (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(i : ℝ)) / 2 := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add (by norm_num),
          Real.rpow_neg_one, div_eq_mul_inv]
      rw [hpow2, pow_succ]
      calc (T3^[i] n : ℝ) / 2
          ≤ ((n : ℝ) * (3 : ℝ) ^ (T3OddCount i n) * (2 : ℝ) ^ (-(i : ℝ)) *
              (1 + 1 / (3 * (n : ℝ))) ^ i) / 2 := div_le_div_of_nonneg_right ih (by norm_num)
        _ = (n : ℝ) * (3 : ℝ) ^ (T3OddCount i n) * ((2 : ℝ) ^ (-(i : ℝ)) / 2) *
              (1 + 1 / (3 * (n : ℝ))) ^ i := by ring
        _ ≤ (n : ℝ) * (3 : ℝ) ^ (T3OddCount i n) * ((2 : ℝ) ^ (-(i : ℝ)) / 2) *
              ((1 + 1 / (3 * (n : ℝ))) ^ i * (1 + 1 / (3 * (n : ℝ)))) := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ 1 + 1 / (3 * (n : ℝ))) i]
    · have hodd : T3^[i] n % 2 = 1 := by omega
      rw [if_pos hodd]
      have hstep : (T3 (T3^[i] n) : ℝ) = (3 * (T3^[i] n : ℝ) + 1) / 2 := by
        have hT : T3 (T3^[i] n) = (3 * T3^[i] n + 1) / 2 := by rw [T3, if_neg hev]
        rw [hT]
        have : 2 * ((3 * T3^[i] n + 1) / 2) = 3 * T3^[i] n + 1 := by omega
        have hr : (2 : ℝ) * (((3 * T3^[i] n + 1) / 2 : ℕ) : ℝ) = 3 * (T3^[i] n : ℝ) + 1 := by
          exact_mod_cast this
        linarith
      rw [hstep]
      have hfac : (3 * (T3^[i] n : ℝ) + 1) / 2 ≤ (3 / 2 : ℝ) * (1 + 1 / (3 * (n : ℝ))) * (T3^[i] n : ℝ) := by
        have h1 : 1 / (3 * (T3^[i] n : ℝ)) ≤ 1 / (3 * (n : ℝ)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity)
            (mul_le_mul_of_nonneg_left (by exact_mod_cast hx_ge_n) (by norm_num))
        have h2 : (3 * (T3^[i] n : ℝ) + 1) / 2 =
            (3 / 2 : ℝ) * (1 + 1 / (3 * (T3^[i] n : ℝ))) * (T3^[i] n : ℝ) := by
          field_simp [hx_pos.ne']
        rw [h2]
        nlinarith
      have hpow2 : (2 : ℝ) ^ (-((i + 1 : ℕ) : ℝ)) = (2 : ℝ) ^ (-(i : ℝ)) / 2 := by
        rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add (by norm_num),
          Real.rpow_neg_one, div_eq_mul_inv]
      rw [hpow2, pow_succ, pow_succ]
      calc (3 * (T3^[i] n : ℝ) + 1) / 2
          ≤ (3 / 2 : ℝ) * (1 + 1 / (3 * (n : ℝ))) * (T3^[i] n : ℝ) := hfac
        _ ≤ (3 / 2 : ℝ) * (1 + 1 / (3 * (n : ℝ))) *
              ((n : ℝ) * (3 : ℝ) ^ (T3OddCount i n) * (2 : ℝ) ^ (-(i : ℝ)) *
                (1 + 1 / (3 * (n : ℝ))) ^ i) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ = (n : ℝ) * ((3 : ℝ) ^ (T3OddCount i n) * 3) * ((2 : ℝ) ^ (-(i : ℝ)) / 2) *
              ((1 + 1 / (3 * (n : ℝ))) ^ i * (1 + 1 / (3 * (n : ℝ)))) := by ring

/-- Theorem 5(b) (U3) reductions, where `S_k = #{n ∈ [2^k, 2^{k+1}) : ∀ j ≥ 1, n ≤ T_3^[j] n}` and `A_{12}(k)` is the set of `n` in the same
shell with `2^{(1-ε) i} ≤ 3^{T3OddCount i n}` for all `i ≤ k + ⌊β k⌋`: (1) `S_k ≤ |A_{12}(k)|` whenever `ε > 0`, `β ≥ 0` and
`log_2(1 + 1/(3 · 2^k)) ≤ ε` (including `k ≥ 2^{40}` at `ε = 10^{-7}`); (2) all five 14-bit rounding
shifts, and the slice bound `≤ 2^{64} (k + 1) 2^{V k}` for any finite slice and map with assumed
direct, image and collision caps and `min(U, max((N + M_2)/2, (F + M_2)/2)) ≤ V`; (3) from such
slice bounds, slice coverage and tail `≤ 2^{0.943928 k}` with `0.943928 ≤ V`, the bound
`S_k ≤ 2^{a k}` if `k ≥ 2^{40}`, `V + 4 · 10^{-9} ≤ a`; (4) for `K ≥ 4`, `max(7/8, 0.94476) ≤ a ≤ b_{1w} ≤ 0.94995558` and any
`S k ≤ 2^k` with, for `k ≥ K`, `S k ≤ 2^{b_{1w} k}` and, off finitely many bands
`[K_i, (150801/49597) K_i]`, `S k ≤ 2^{a k}`: `∑_{k ≤ ⌊log_2 ⌊X⌋₊⌋} S k < 5 X^a` for real
`X ≥ 2^{2K}` outside all closed bands `[2^{K_i}, 2^{3.06 K_i}]` (`K_i ∈ Ks`). -/
theorem thm5b_classical_shell_and_cumulative_reduction :
    (∀ (k : ℕ) {ε β : ℝ}, 0 < ε → 0 ≤ β → Real.logb 2 (1 + 1 / (3 * (2 : ℝ) ^ k)) ≤ ε →
      (∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (∀ j : ℕ, 1 ≤ j → n ≤ T3^[j] n) →
        ∀ i : ℕ, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ (3 : ℝ) ^ (T3OddCount i n)) ∧
      ((@Finset.filter ℕ (fun n => ∀ j : ℕ, 1 ≤ j → n ≤ T3^[j] n) (Classical.decPred _)
          (Finset.Ico (2 ^ k) (2 ^ (k + 1)))).card) ≤
        ((@Finset.filter ℕ
          (fun n => ∀ i ≤ k + ⌊β * (k : ℝ)⌋₊, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ (3 : ℝ) ^ (T3OddCount i n))
          (Classical.decPred _) (Finset.Ico (2 ^ k) (2 ^ (k + 1)))).card)) ∧
    (∀ k : ℕ, 2 ^ 40 ≤ k → Real.logb 2 (1 + 1 / (3 * (2 : ℝ) ^ k)) ≤ (1 : ℝ) / 10 ^ 7) ∧
    (∀ (k : ℕ), 1 ≤ k →
      ∀ {mx my mw1 mw0 mq mz2 : ℕ},
        1 ≤ mx → mx < 2 ^ 14 → 1 ≤ my → my < 2 ^ 14 →
        1 ≤ mw1 → mw1 < 2 ^ 14 → 1 ≤ mw0 → mw0 < 2 ^ 14 →
        1 ≤ mq → mq < 2 ^ 14 → 2 ^ 13 ≤ mz2 → mz2 < 2 ^ 14 →
        let x : ℝ := (mx : ℝ) / (2 ^ 14 : ℝ)
        let y : ℝ := (my : ℝ) / (2 ^ 14 : ℝ)
        let w1 : ℝ := (mw1 : ℝ) / (2 ^ 14 : ℝ)
        let w0 : ℝ := (mw0 : ℝ) / (2 ^ 14 : ℝ)
        let q : ℝ := (mq : ℝ) / (2 ^ 14 : ℝ)
        let z2 : ℝ := (mz2 : ℝ) / (2 ^ 14 : ℝ)
        ∀ {u vm p ε χ ρ ℓ A J t β m2 j L_rem s' : ℝ},
          0 ≤ u → u < 1 → 0 ≤ vm → vm < 1 → 0 < p → p < 1 → 0 < ε → ε < 1 → 0 < χ → χ < 1 →
          j ≤ J * (k : ℝ) → L_rem - j ≤ (ℓ - J) * (k : ℝ) → m2 * (k : ℝ) - p * (1 - ε) * vm ≤ s' →
          binaryTiltEnt (ρ * (k : ℝ) + u) (A * (k : ℝ) + p * u) x ≤ binaryTiltEnt ρ A x * (k : ℝ) + 14 ∧
          binaryTiltEnt (ℓ * (k : ℝ) - u) (J * (k : ℝ) - p * u) y ≤ binaryTiltEnt ℓ J y * (k : ℝ) ∧
          binaryTiltEnt j (t * (k : ℝ)) w1 ≤ binaryTiltEnt J t w1 * (k : ℝ) ∧
          binaryTiltEnt (L_rem - j) (t * (k : ℝ)) w0 ≤ binaryTiltEnt (ℓ - J) t w0 * (k : ℝ) ∧
          (2 * Real.sqrt (q * (1 - q))) ^ (χ * (ℓ * (k : ℝ) - u)) ≤
            (2 * Real.sqrt (q * (1 - q))) ^ (χ * ℓ * (k : ℝ)) * (2 : ℝ) ^ (7 : ℝ) ∧
          binaryTiltEnt (β * (k : ℝ) - vm) s' z2 ≤ binaryTiltEnt β m2 z2 * (k : ℝ)) ∧
    (∀ {α β_menu : Type*} [DecidableEq β_menu] (A_slice : Finset α) (f : α → β_menu) (k : ℕ)
      {U N F M2 V : ℝ},
      min U (max ((N + M2) / 2) ((F + M2) / 2)) ≤ V →
      (A_slice.card : ℝ) ≤ (2 : ℝ) ^ (U * (k : ℝ) + 56) →
      ((A_slice.image f).card : ℝ) ≤ (2 : ℝ) ^ (M2 * (k : ℝ) + 28) →
      (collisionCount A_slice f : ℝ) ≤
        13 * ((k + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (N * (k : ℝ) + 84) + (2 : ℝ) ^ (F * (k : ℝ) + 98) →
      (A_slice.card : ℝ) ≤ (2 : ℝ) ^ 64 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (V * (k : ℝ))) ∧
    (∀ (k : ℕ) (S S_tail : Finset ℕ) (Slice : ℕ → ℕ → Finset ℕ) {V a : ℝ},
      (943928 : ℝ) / 10 ^ 6 ≤ V →
      S ⊆ S_tail ∪ (Finset.range (k + 1)).biUnion (fun s => (Finset.range (k + 1)).biUnion (fun sr => Slice s sr)) →
      (S_tail.card : ℝ) ≤ (2 : ℝ) ^ (((943928 : ℝ) / 10 ^ 6) * (k : ℝ)) →
      (∀ s ≤ k, ∀ sr ≤ k, ((Slice s sr).card : ℝ) ≤ (2 : ℝ) ^ 64 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (V * (k : ℝ))) →
      (S.card : ℝ) ≤ (2 : ℝ) ^ 65 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (V * (k : ℝ)) ∧
      (2 ^ 40 ≤ k → V + (4 : ℝ) / 10 ^ 9 ≤ a → (S.card : ℝ) ≤ (2 : ℝ) ^ (a * (k : ℝ)))) ∧
    (∀ (K : ℕ), 4 ≤ K → ∀ {a b1w : ℝ},
      (7 / 8 : ℝ) ≤ a → (94476 : ℝ) / 10 ^ 5 ≤ a → a ≤ b1w → b1w ≤ (94995558 : ℝ) / 10 ^ 8 →
      ∀ (S : ℕ → ℕ) (Ks : Finset ℕ),
        (∀ k : ℕ, S k ≤ 2 ^ k) →
        (∀ k : ℕ, K ≤ k → (S k : ℝ) ≤ (2 : ℝ) ^ (b1w * (k : ℝ))) →
        (∀ k : ℕ, K ≤ k → (∀ Ki ∈ Ks, k < Ki ∨ (150801 / 49597 : ℝ) * (Ki : ℝ) < (k : ℝ)) →
          (S k : ℝ) ≤ (2 : ℝ) ^ (a * (k : ℝ))) →
        ∀ (X : ℝ), (2 : ℝ) ^ (2 * K) ≤ X →
          (∀ Ki ∈ Ks, X < (2 : ℝ) ^ Ki ∨ (2 : ℝ) ^ ((306 / 100 : ℝ) * (Ki : ℝ)) < X) →
          ∑ k ∈ Finset.range (Nat.log 2 ⌊X⌋₊ + 1), (S k : ℝ) < 5 * X ^ a) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Part 1: Diagonal-to-prefix inclusion `S_k ≤ |A_{12}(k)|`
    intro k ε β hε _ hlog_le
    have hmain : ∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (∀ j : ℕ, 1 ≤ j → n ≤ T3^[j] n) →
        ∀ i : ℕ, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ (3 : ℝ) ^ (T3OddCount i n) := by
      intro n hn hge i
      have h2k_le : 2 ^ k ≤ n := (Finset.mem_Ico.mp hn).1
      have hn1 : 1 ≤ n := le_trans (Nat.one_le_pow k 2 (by decide)) h2k_le
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
      have hup := T3_iter_upper_of_stays_ge hn1 hge i
      have hge_i : (n : ℝ) ≤ (T3^[i] n : ℝ) := by
        cases i with
        | zero => simp
        | succ i' => exact_mod_cast hge (i' + 1) (by omega)
      have h1_le_prod : (1 : ℝ) ≤
          (3 : ℝ) ^ (T3OddCount i n) * (2 : ℝ) ^ (-(i : ℝ)) * (1 + 1 / (3 * (n : ℝ))) ^ i := by
        have : (n : ℝ) * 1 ≤ (n : ℝ) *
            ((3 : ℝ) ^ (T3OddCount i n) * (2 : ℝ) ^ (-(i : ℝ)) * (1 + 1 / (3 * (n : ℝ))) ^ i) := by
          linarith
        exact le_of_mul_le_mul_left this hn_pos
      have hfac_le : (1 + 1 / (3 * (n : ℝ))) ≤ (2 : ℝ) ^ ε := by
        have hmono : 1 + 1 / (3 * (n : ℝ)) ≤ 1 + 1 / (3 * (2 : ℝ) ^ k) := by
          have h2kr : (2 : ℝ) ^ k ≤ (n : ℝ) := by exact_mod_cast h2k_le
          linarith [div_le_div_of_nonneg_left zero_le_one (by positivity : (0 : ℝ) < 3 * (2 : ℝ) ^ k)
            (mul_le_mul_of_nonneg_left h2kr (by norm_num))]
        have h2e : 1 + 1 / (3 * (2 : ℝ) ^ k) ≤ (2 : ℝ) ^ ε := by
          have h1 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le
          rwa [Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at h1
        exact hmono.trans h2e
      have hpow_le : (1 + 1 / (3 * (n : ℝ))) ^ i ≤ (2 : ℝ) ^ (ε * (i : ℝ)) := by
        calc (1 + 1 / (3 * (n : ℝ))) ^ i ≤ ((2 : ℝ) ^ ε) ^ i :=
              pow_le_pow_left₀ (by positivity) hfac_le i
          _ = (2 : ℝ) ^ (ε * (i : ℝ)) := by
              rw [← Real.rpow_natCast ((2 : ℝ) ^ ε) i, ← Real.rpow_mul (by norm_num)]
      have hcomb : (1 : ℝ) ≤ (3 : ℝ) ^ (T3OddCount i n) * (2 : ℝ) ^ (-(i : ℝ)) * (2 : ℝ) ^ (ε * (i : ℝ)) :=
        h1_le_prod.trans (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      have h2eq : (2 : ℝ) ^ (-(i : ℝ)) * (2 : ℝ) ^ (ε * (i : ℝ)) =
          ((2 : ℝ) ^ ((1 - ε) * (i : ℝ)))⁻¹ := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_neg (by norm_num)]
        congr 1; ring
      rw [mul_assoc, h2eq] at hcomb
      have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) ((1 - ε) * (i : ℝ))
      have hmul := mul_le_mul_of_nonneg_right hcomb hpos.le
      rw [one_mul, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one] at hmul
      exact hmul
    refine ⟨hmain, Finset.card_le_card fun n hn => ?_⟩
    simp only [Finset.mem_filter] at hn ⊢
    exact ⟨hn.1, fun i _ => hmain n hn.1 hn.2 i⟩
  · -- Part 2: `k ≥ 2^40 → log_2(1 + 1/(3 · 2^k)) ≤ 10^{-7}`
    intro k hk
    have hk_ge30 : 30 ≤ k := le_trans (by decide : 30 ≤ 2 ^ 40) hk
    have h2k_ge : (2 : ℝ) ^ (30 : ℕ) ≤ (2 : ℝ) ^ k :=
      pow_le_pow_right₀ (by norm_num) hk_ge30
    have hln2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog_le : Real.log (1 + 1 / (3 * (2 : ℝ) ^ k)) ≤ 1 / (3 * (2 : ℝ) ^ k) := by
      have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 1 / (3 * (2 : ℝ) ^ k))
      linarith
    unfold Real.logb
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    calc Real.log (1 + 1 / (3 * (2 : ℝ) ^ k))
        ≤ 1 / (3 * (2 : ℝ) ^ k) := hlog_le
      _ ≤ 1 / (3 * (2 : ℝ) ^ (30 : ℕ)) :=
          div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      _ ≤ ((1 : ℝ) / 10 ^ 7) * (1 / 2) := by norm_num
      _ ≤ ((1 : ℝ) / 10 ^ 7) * Real.log 2 := by linarith
  · -- Part 3: All five 14-bit correlated rounding shifts
    intro k hk mx my mw1 mw0 mq mz2 hmx1 hmx2 hmy1 hmy2 hmw1_1 hmw1_2 hmw0_1 hmw0_2
      hmq1 hmq2 hmz2_1 hmz2_2 x y w1 w0 q z2 u vm p ε χ ρ ℓ A J t β m2 j L_rem s'
      hu0 hu1 hvm0 hvm1 hp0 hp1 hε0 hε1 hχ0 hχ1 hjJ hL_rem hs'
    have hbx := classical_14bit_tilt_bounds hmx1 hmx2
    have hby := classical_14bit_tilt_bounds hmy1 hmy2
    have hbw1 := classical_14bit_tilt_bounds hmw1_1 hmw1_2
    have hbw0 := classical_14bit_tilt_bounds hmw0_1 hmw0_2
    have hbq := classical_14bit_tilt_bounds hmq1 hmq2
    have hlog_neg_14 : ∀ {m : ℕ}, 1 ≤ m → m < 2 ^ 14 →
        0 < -Real.logb 2 ((m : ℝ) / (2 ^ 14 : ℝ)) ∧
        -Real.logb 2 ((m : ℝ) / (2 ^ 14 : ℝ)) ≤ 14 ∧
        0 < -Real.logb 2 (1 - (m : ℝ) / (2 ^ 14 : ℝ)) ∧
        -Real.logb 2 (1 - (m : ℝ) / (2 ^ 14 : ℝ)) ≤ 14 := by
      intro m hm1 hm2
      have hb := classical_14bit_tilt_bounds hm1 hm2
      set z : ℝ := (m : ℝ) / (2 ^ 14 : ℝ)
      have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      have hm2_r : (m : ℝ) < (2 ^ 14 : ℝ) := by exact_mod_cast hm2
      have hz_pos : 0 < z := div_pos (by linarith) (by norm_num)
      have hz_lt1 : z < 1 := (div_lt_one (by norm_num)).mpr hm2_r
      have h1mz_pos : 0 < 1 - z := by linarith
      have h1mz_lt1 : 1 - z < 1 := by linarith
      have hz_ge : (2 : ℝ) ^ (-(14 : ℝ)) ≤ z := by
        rw [Real.rpow_neg (by norm_num), show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, inv_eq_one_div]
        exact div_le_div_of_nonneg_right hm1_r (by norm_num)
      have hlogz_le : -Real.logb 2 z ≤ 14 := by
        have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hz_ge
        rw [Real.logb_rpow (by norm_num) (by norm_num)] at this
        linarith
      have hlogz_neg : Real.logb 2 z < 0 := Real.logb_neg (by norm_num) hz_pos hz_lt1
      have hlog1mz_neg : Real.logb 2 (1 - z) < 0 := Real.logb_neg (by norm_num) h1mz_pos h1mz_lt1
      exact ⟨by linarith, hlogz_le, by linarith, hb.1⟩
    obtain ⟨hx_p, hx_14, h1x_p, h1x_14⟩ := hlog_neg_14 hmx1 hmx2
    obtain ⟨hy_p, _, h1y_p, _⟩ := hlog_neg_14 hmy1 hmy2
    obtain ⟨_, _, h1w1_p, _⟩ := hlog_neg_14 hmw1_1 hmw1_2
    obtain ⟨_, _, h1w0_p, _⟩ := hlog_neg_14 hmw0_1 hmw0_2
    obtain ⟨hz2_p, _, h1z2_p, _⟩ := hlog_neg_14 (le_trans (by decide : 1 ≤ 2 ^ 13) hmz2_1) hmz2_2
    change -Real.logb 2 x ≤ 14 at hx_14
    change -Real.logb 2 (1 - x) ≤ 14 at h1x_14
    change 0 < -Real.logb 2 y at hy_p
    change 0 < -Real.logb 2 (1 - y) at h1y_p
    change 0 < -Real.logb 2 (1 - w1) at h1w1_p
    change 0 < -Real.logb 2 (1 - w0) at h1w0_p
    change 0 < -Real.logb 2 z2 at hz2_p
    change 0 < -Real.logb 2 (1 - z2) at h1z2_p
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- (a) Prefix shift +u, +p u -> ≤ +14
      unfold binaryTiltEnt
      have hexp : -(A * (k : ℝ) + p * u) * Real.logb 2 x -
            ((ρ * (k : ℝ) + u) - (A * (k : ℝ) + p * u)) * Real.logb 2 (1 - x) =
          (-A * Real.logb 2 x - (ρ - A) * Real.logb 2 (1 - x)) * (k : ℝ) +
          (p * u) * (-Real.logb 2 x) + ((1 - p) * u) * (-Real.logb 2 (1 - x)) := by ring
      rw [hexp]
      have hpu : 0 ≤ p * u := mul_nonneg hp0.le hu0
      have h1pu : 0 ≤ (1 - p) * u := mul_nonneg (by linarith) hu0
      have h1 : (p * u) * (-Real.logb 2 x) ≤ (p * u) * 14 := mul_le_mul_of_nonneg_left hx_14 hpu
      have h2 : ((1 - p) * u) * (-Real.logb 2 (1 - x)) ≤ ((1 - p) * u) * 14 :=
        mul_le_mul_of_nonneg_left h1x_14 h1pu
      linarith
    · -- (b) Suffix shift -u, -p u -> ≤ 0
      unfold binaryTiltEnt
      have hexp : -(J * (k : ℝ) - p * u) * Real.logb 2 y -
            ((ℓ * (k : ℝ) - u) - (J * (k : ℝ) - p * u)) * Real.logb 2 (1 - y) =
          (-J * Real.logb 2 y - (ℓ - J) * Real.logb 2 (1 - y)) * (k : ℝ) -
          (p * u) * (-Real.logb 2 y) - ((1 - p) * u) * (-Real.logb 2 (1 - y)) := by ring
      rw [hexp]
      have h1 : 0 ≤ (p * u) * (-Real.logb 2 y) := mul_nonneg (mul_nonneg hp0.le hu0) hy_p.le
      have h2 : 0 ≤ ((1 - p) * u) * (-Real.logb 2 (1 - y)) :=
        mul_nonneg (mul_nonneg (by linarith) hu0) h1y_p.le
      linarith
    · -- (c1) Close switches w1: j ≤ J k
      unfold binaryTiltEnt
      have hexp : -(t * (k : ℝ)) * Real.logb 2 w1 - (j - t * (k : ℝ)) * Real.logb 2 (1 - w1) =
          (-t * Real.logb 2 w1 - (J - t) * Real.logb 2 (1 - w1)) * (k : ℝ) -
          (J * (k : ℝ) - j) * (-Real.logb 2 (1 - w1)) := by ring
      rw [hexp]
      have h1 : 0 ≤ (J * (k : ℝ) - j) * (-Real.logb 2 (1 - w1)) := mul_nonneg (by linarith) h1w1_p.le
      linarith
    · -- (c2) Close switches w0: L_rem - j ≤ (ℓ - J) k
      unfold binaryTiltEnt
      have hexp : -(t * (k : ℝ)) * Real.logb 2 w0 - ((L_rem - j) - t * (k : ℝ)) * Real.logb 2 (1 - w0) =
          (-t * Real.logb 2 w0 - ((ℓ - J) - t) * Real.logb 2 (1 - w0)) * (k : ℝ) -
          ((ℓ - J) * (k : ℝ) - (L_rem - j)) * (-Real.logb 2 (1 - w0)) := by ring
      rw [hexp]
      have h1 : 0 ≤ ((ℓ - J) * (k : ℝ) - (L_rem - j)) * (-Real.logb 2 (1 - w0)) :=
        mul_nonneg (by linarith) h1w0_p.le
      linarith
    · -- (d) Distant pairs: λ(q)^{χ(ℓk - u)} ≤ λ(q)^{χℓk} * 2^7
      set lamQ : ℝ := 2 * Real.sqrt (q * (1 - q))
      have hlamQ_gt : (2 : ℝ) ^ (-(7 : ℝ)) < lamQ := hbq.2.2
      have hlamQ_pos : 0 < lamQ := lt_trans (by positivity) hlamQ_gt
      have hsplit : lamQ ^ (χ * (ℓ * (k : ℝ) - u)) =
          lamQ ^ (χ * ℓ * (k : ℝ)) * lamQ ^ (-(χ * u)) := by
        rw [← Real.rpow_add hlamQ_pos]; congr 1; ring
      rw [hsplit]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_pos_of_pos hlamQ_pos _).le
      have hχu_le1 : χ * u ≤ 1 := by
        calc χ * u ≤ 1 * 1 := mul_le_mul hχ1.le hu1.le hu0 zero_le_one
          _ = 1 := one_mul 1
      have h1 : lamQ ^ (-(χ * u)) ≤ ((2 : ℝ) ^ (-(7 : ℝ))) ^ (-(χ * u)) := by
        rw [Real.rpow_neg hlamQ_pos.le, Real.rpow_neg (by positivity)]
        exact inv_anti₀ (by positivity) (Real.rpow_le_rpow (by positivity) hlamQ_gt.le (by positivity))
      have h2 : ((2 : ℝ) ^ (-(7 : ℝ))) ^ (-(χ * u)) ≤ (2 : ℝ) ^ (7 : ℝ) := by
        rw [← Real.rpow_mul (by norm_num)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      exact h1.trans h2
    · -- (e) Menu: z2 ≥ 1/2, m = β k - vm, s' ≥ m2 k - p(1-ε) vm
      unfold binaryTiltEnt
      have hz2_ge_half : (1 / 2 : ℝ) ≤ z2 := by
        dsimp only [z2]
        have : (2 ^ 13 : ℝ) ≤ (mz2 : ℝ) := by exact_mod_cast hmz2_1
        linarith [show (2 ^ 14 : ℝ) = 2 * (2 ^ 13 : ℝ) by norm_num]
      have hz2_pos : 0 < z2 := by linarith
      have h1mz2_pos : 0 < 1 - z2 := by
        dsimp only [z2]
        have : (mz2 : ℝ) < (2 ^ 14 : ℝ) := by exact_mod_cast hmz2_2
        linarith [show (0 : ℝ) < (2 ^ 14 : ℝ) by norm_num]
      have hlog_mono_z2 : Real.logb 2 (1 - z2) ≤ Real.logb 2 z2 :=
        Real.logb_le_logb_of_le (by norm_num) h1mz2_pos (by linarith)
      have hstep1 : -s' * Real.logb 2 z2 - ((β * (k : ℝ) - vm) - s') * Real.logb 2 (1 - z2) ≤
          -(m2 * (k : ℝ) - p * (1 - ε) * vm) * Real.logb 2 z2 -
          ((β * (k : ℝ) - vm) - (m2 * (k : ℝ) - p * (1 - ε) * vm)) * Real.logb 2 (1 - z2) := by
        have hdiff : (-s' * Real.logb 2 z2 - ((β * (k : ℝ) - vm) - s') * Real.logb 2 (1 - z2)) -
            (-(m2 * (k : ℝ) - p * (1 - ε) * vm) * Real.logb 2 z2 -
             ((β * (k : ℝ) - vm) - (m2 * (k : ℝ) - p * (1 - ε) * vm)) * Real.logb 2 (1 - z2)) =
            (s' - (m2 * (k : ℝ) - p * (1 - ε) * vm)) * (Real.logb 2 (1 - z2) - Real.logb 2 z2) := by ring
        have hnp : (s' - (m2 * (k : ℝ) - p * (1 - ε) * vm)) *
            (Real.logb 2 (1 - z2) - Real.logb 2 z2) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
        linarith
      have hstep2 : -(m2 * (k : ℝ) - p * (1 - ε) * vm) * Real.logb 2 z2 -
          ((β * (k : ℝ) - vm) - (m2 * (k : ℝ) - p * (1 - ε) * vm)) * Real.logb 2 (1 - z2) =
          (-m2 * Real.logb 2 z2 - (β - m2) * Real.logb 2 (1 - z2)) * (k : ℝ) -
          (p * (1 - ε) * vm) * (-Real.logb 2 z2) -
          ((1 - p * (1 - ε)) * vm) * (-Real.logb 2 (1 - z2)) := by ring
      have hp1e_nn : 0 ≤ p * (1 - ε) := mul_nonneg hp0.le (by linarith)
      have hp1e_le1 : p * (1 - ε) ≤ 1 := by
        calc p * (1 - ε) ≤ 1 * 1 := mul_le_mul hp1.le (by linarith) (by linarith) zero_le_one
          _ = 1 := one_mul 1
      have h1mp1e_nn : 0 ≤ 1 - p * (1 - ε) := by linarith
      have ht1 : 0 ≤ (p * (1 - ε) * vm) * (-Real.logb 2 z2) :=
        mul_nonneg (mul_nonneg hp1e_nn hvm0) hz2_p.le
      have ht2 : 0 ≤ ((1 - p * (1 - ε)) * vm) * (-Real.logb 2 (1 - z2)) :=
        mul_nonneg (mul_nonneg h1mp1e_nn hvm0) h1z2_p.le
      linarith
  · -- Part 4: Direct + full-collision Cauchy–Schwarz slice bound ≤ 2^64 (k+1) 2^{V k}
    intro α β_menu _ A_slice f k U N F M2 V hV hdir hmenu hcoll
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1_ge1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
    rcases min_le_iff.mp hV with hUV | hmaxV
    · have h2Uk : (2 : ℝ) ^ (U * (k : ℝ) + 56) = (2 : ℝ) ^ 56 * (2 : ℝ) ^ (U * (k : ℝ)) := by
        rw [Real.rpow_add (by norm_num), show (56 : ℝ) = ((56 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, mul_comm]
      have hUk_le : (2 : ℝ) ^ (U * (k : ℝ)) ≤ (2 : ℝ) ^ (V * (k : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hUV hk_nn)
      have h56_le : (2 : ℝ) ^ (56 : ℕ) ≤ (2 : ℝ) ^ (64 : ℕ) * ((k + 1 : ℕ) : ℝ) := by
        have : (2 : ℝ) ^ (56 : ℕ) ≤ (2 : ℝ) ^ (64 : ℕ) := by norm_num
        nlinarith
      calc (A_slice.card : ℝ) ≤ (2 : ℝ) ^ (U * (k : ℝ) + 56) := hdir
        _ = (2 : ℝ) ^ (56 : ℕ) * (2 : ℝ) ^ (U * (k : ℝ)) := h2Uk
        _ ≤ ((2 : ℝ) ^ (64 : ℕ) * ((k + 1 : ℕ) : ℝ)) * (2 : ℝ) ^ (V * (k : ℝ)) :=
            mul_le_mul h56_le hUk_le (by positivity) (by positivity)
    · have hNM : (N + M2) / 2 ≤ V := le_trans (le_max_left _ _) hmaxV
      have hFM : (F + M2) / 2 ≤ V := le_trans (le_max_right _ _) hmaxV
      set P : ℝ := max N F
      have hPM : P + M2 ≤ 2 * V := by
        have h1 : P ≤ 2 * V - M2 := max_le (by linarith) (by linarith)
        linarith
      have h2Nk : (2 : ℝ) ^ (N * (k : ℝ) + 84) ≤ (2 : ℝ) ^ (84 : ℕ) * (2 : ℝ) ^ (P * (k : ℝ)) := by
        rw [Real.rpow_add (by norm_num), show (84 : ℝ) = ((84 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right (le_max_left N F) hk_nn)) (by positivity)
      have h2Fk : (2 : ℝ) ^ (F * (k : ℝ) + 98) ≤ (2 : ℝ) ^ (98 : ℕ) * (2 : ℝ) ^ (P * (k : ℝ)) := by
        rw [Real.rpow_add (by norm_num), show (98 : ℝ) = ((98 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, mul_comm]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right (le_max_right N F) hk_nn)) (by positivity)
      have hcoll_le : (collisionCount A_slice f : ℝ) ≤
          ((k + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (99 : ℕ) * (2 : ℝ) ^ (P * (k : ℝ)) := by
        have hk1_sq : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 := by nlinarith
        have hconst : (13 : ℝ) * (2 : ℝ) ^ (84 : ℕ) + (2 : ℝ) ^ (98 : ℕ) ≤ (2 : ℝ) ^ (99 : ℕ) := by
          norm_num
        have h1 : 13 * ((k + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (N * (k : ℝ) + 84) ≤
            13 * ((k + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ (84 : ℕ) * (2 : ℝ) ^ (P * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left h2Nk (by positivity)
        have h2 : (2 : ℝ) ^ (F * (k : ℝ) + 98) ≤
            ((k + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ (98 : ℕ) * (2 : ℝ) ^ (P * (k : ℝ))) := by
          have := h2Fk
          nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ (98 : ℕ) * (2 : ℝ) ^ (P * (k : ℝ)) by positivity]
        calc (collisionCount A_slice f : ℝ)
            ≤ 13 * ((k + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (N * (k : ℝ) + 84) +
                (2 : ℝ) ^ (F * (k : ℝ) + 98) := hcoll
          _ ≤ 13 * ((k + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ (84 : ℕ) * (2 : ℝ) ^ (P * (k : ℝ))) +
                ((k + 1 : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ (98 : ℕ) * (2 : ℝ) ^ (P * (k : ℝ))) :=
              add_le_add h1 h2
          _ = ((k + 1 : ℕ) : ℝ) ^ 2 * ((13 : ℝ) * (2 : ℝ) ^ (84 : ℕ) + (2 : ℝ) ^ (98 : ℕ)) *
                (2 : ℝ) ^ (P * (k : ℝ)) := by ring
          _ ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (99 : ℕ) * (2 : ℝ) ^ (P * (k : ℝ)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hconst (by positivity))
                (by positivity)
      have hmenu_rw : (2 : ℝ) ^ (M2 * (k : ℝ) + 28) = (2 : ℝ) ^ (28 : ℕ) * (2 : ℝ) ^ (M2 * (k : ℝ)) := by
        rw [Real.rpow_add (by norm_num), show (28 : ℝ) = ((28 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, mul_comm]
      have hcs : ((A_slice.card : ℝ)) ^ 2 ≤
          ((A_slice.image f).card : ℝ) * (collisionCount A_slice f : ℝ) := by
        exact_mod_cast cauchy_schwarz_two_window_bound A_slice f
      have hsq : ((A_slice.card : ℝ)) ^ 2 ≤
          ((2 : ℝ) ^ (64 : ℕ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (V * (k : ℝ))) ^ 2 := by
        have hPM_pow : (2 : ℝ) ^ (M2 * (k : ℝ)) * (2 : ℝ) ^ (P * (k : ℝ)) ≤
            ((2 : ℝ) ^ (V * (k : ℝ))) ^ 2 := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (V * (k : ℝ))) 2,
            ← Real.rpow_mul (by norm_num)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast; nlinarith
        have h28_99 : (2 : ℝ) ^ (28 : ℕ) * (2 : ℝ) ^ (99 : ℕ) ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 2 := by
          norm_num
        calc ((A_slice.card : ℝ)) ^ 2
            ≤ ((A_slice.image f).card : ℝ) * (collisionCount A_slice f : ℝ) := hcs
          _ ≤ ((2 : ℝ) ^ (28 : ℕ) * (2 : ℝ) ^ (M2 * (k : ℝ))) *
                (((k + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (99 : ℕ) * (2 : ℝ) ^ (P * (k : ℝ))) :=
              mul_le_mul (hmenu_rw ▸ hmenu) hcoll_le (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ (28 : ℕ) * (2 : ℝ) ^ (99 : ℕ)) * ((k + 1 : ℕ) : ℝ) ^ 2 *
                ((2 : ℝ) ^ (M2 * (k : ℝ)) * (2 : ℝ) ^ (P * (k : ℝ))) := by ring
          _ ≤ ((2 : ℝ) ^ (64 : ℕ)) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 *
                ((2 : ℝ) ^ (V * (k : ℝ))) ^ 2 :=
              mul_le_mul (mul_le_mul_of_nonneg_right h28_99 (by positivity)) hPM_pow
                (by positivity) (by positivity)
          _ = ((2 : ℝ) ^ (64 : ℕ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (V * (k : ℝ))) ^ 2 := by ring
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
  · -- Part 5: Slice summation with cover-wide common exponent V ≥ 0.943928 + k ≥ 2^40 absorption
    intro k S S_tail Slice V a hV hS_sub htail hslice
    have hcard_le_nat : S.card ≤ S_tail.card +
        ∑ s ∈ Finset.range (k + 1), ∑ sr ∈ Finset.range (k + 1), (Slice s sr).card := by
      calc S.card ≤ (S_tail ∪ (Finset.range (k + 1)).biUnion
              (fun s => (Finset.range (k + 1)).biUnion (fun sr => Slice s sr))).card :=
            Finset.card_le_card hS_sub
        _ ≤ S_tail.card + ((Finset.range (k + 1)).biUnion
              (fun s => (Finset.range (k + 1)).biUnion (fun sr => Slice s sr))).card :=
            Finset.card_union_le _ _
        _ ≤ S_tail.card + ∑ s ∈ Finset.range (k + 1),
              ((Finset.range (k + 1)).biUnion (fun sr => Slice s sr)).card :=
            Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ S_tail.card + ∑ s ∈ Finset.range (k + 1), ∑ sr ∈ Finset.range (k + 1), (Slice s sr).card :=
            Nat.add_le_add_left (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le) _
    have hsum_bd : (S.card : ℝ) ≤ (2 : ℝ) ^ (65 : ℕ) * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (V * (k : ℝ)) := by
      have hcard_r : (S.card : ℝ) ≤ (S_tail.card : ℝ) +
          ∑ s ∈ Finset.range (k + 1), ∑ sr ∈ Finset.range (k + 1), ((Slice s sr).card : ℝ) := by
        exact_mod_cast hcard_le_nat
      have hslices : ∑ s ∈ Finset.range (k + 1), ∑ sr ∈ Finset.range (k + 1), ((Slice s sr).card : ℝ) ≤
          (2 : ℝ) ^ (64 : ℕ) * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (V * (k : ℝ)) := by
        calc ∑ s ∈ Finset.range (k + 1), ∑ sr ∈ Finset.range (k + 1), ((Slice s sr).card : ℝ)
            ≤ ∑ _s ∈ Finset.range (k + 1), ∑ _sr ∈ Finset.range (k + 1),
                ((2 : ℝ) ^ (64 : ℕ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (V * (k : ℝ))) := by
              refine Finset.sum_le_sum fun s hs => Finset.sum_le_sum fun sr hsr => ?_
              exact hslice s (Nat.lt_succ_iff.mp (Finset.mem_range.mp hs))
                sr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hsr))
          _ = ((k + 1 : ℕ) : ℝ) * (((k + 1 : ℕ) : ℝ) *
                ((2 : ℝ) ^ (64 : ℕ) * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (V * (k : ℝ)))) := by
              simp [Finset.sum_const]
          _ = (2 : ℝ) ^ (64 : ℕ) * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (V * (k : ℝ)) := by ring
      have htail_le : (S_tail.card : ℝ) ≤
          (2 : ℝ) ^ (64 : ℕ) * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (V * (k : ℝ)) := by
        have h1 : (2 : ℝ) ^ (((943928 : ℝ) / 10 ^ 6) * (k : ℝ)) ≤ (2 : ℝ) ^ (V * (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right hV (Nat.cast_nonneg k))
        have hcoef : (1 : ℝ) ≤ (2 : ℝ) ^ (64 : ℕ) * ((k + 1 : ℕ) : ℝ) ^ 3 := by
          have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
          have hpow : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ hk1
          have h264 : (1 : ℝ) ≤ (2 : ℝ) ^ (64 : ℕ) := by norm_num
          nlinarith
        calc (S_tail.card : ℝ) ≤ (2 : ℝ) ^ (((943928 : ℝ) / 10 ^ 6) * (k : ℝ)) := htail
          _ ≤ (2 : ℝ) ^ (V * (k : ℝ)) := h1
          _ ≤ ((2 : ℝ) ^ (64 : ℕ) * ((k + 1 : ℕ) : ℝ) ^ 3) * (2 : ℝ) ^ (V * (k : ℝ)) :=
              le_mul_of_one_le_left (by positivity) hcoef
      have h65 : (2 : ℝ) ^ (64 : ℕ) + (2 : ℝ) ^ (64 : ℕ) = (2 : ℝ) ^ (65 : ℕ) := by norm_num
      nlinarith
    refine ⟨hsum_bd, fun hk40 ha => ?_⟩
    have hk_r : (2 : ℝ) ^ (40 : ℕ) ≤ (k : ℝ) := by exact_mod_cast hk40
    have habs := classical_prefactor_absorbed_beyond_2_pow_40 hk_r
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hpre_eq : (2 : ℝ) ^ (65 : ℕ) * ((k + 1 : ℕ) : ℝ) ^ 3 =
        (2 : ℝ) ^ (65 + 3 * Real.logb 2 ((k : ℝ) + 1)) := by
      rw [Real.rpow_add (by norm_num), show (65 : ℝ) = ((65 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, mul_comm 3 (Real.logb 2 ((k : ℝ) + 1)),
        Real.rpow_mul (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) hk1_pos,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_add, Nat.cast_one]
    have hpre_le : (2 : ℝ) ^ (65 : ℕ) * ((k + 1 : ℕ) : ℝ) ^ 3 ≤
        (2 : ℝ) ^ ((4 : ℝ) / 10 ^ 9 * (k : ℝ)) := by
      rw [hpre_eq]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) habs.le
    calc (S.card : ℝ) ≤ ((2 : ℝ) ^ (65 : ℕ) * ((k + 1 : ℕ) : ℝ) ^ 3) * (2 : ℝ) ^ (V * (k : ℝ)) := hsum_bd
      _ ≤ (2 : ℝ) ^ ((4 : ℝ) / 10 ^ 9 * (k : ℝ)) * (2 : ℝ) ^ (V * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hpre_le (by positivity)
      _ = (2 : ℝ) ^ ((V + (4 : ℝ) / 10 ^ 9) * (k : ℝ)) := by
          rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (a * (k : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num)
            (mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg k))
  · -- Part 6: Passage from companion Paper 1 (unrefereed Zenodo preprint doi:10.5281/zenodo.24758733, Sec. 3 / Lem. 14) exceptional bands to N_{T3}(X) < 5 X^a
    intro K hK a b1w ha78 ha944 hab hb1w S Ks hStriv hSb1w hSgood X hX2K hKs
    have hX_pos : (0 : ℝ) < X := lt_of_lt_of_le (by positivity) hX2K
    have ha_pos : (0 : ℝ) < a := by linarith
    have hb_pos : (0 : ℝ) < b1w := by linarith
    have hXa_pos : (0 : ℝ) < X ^ a := Real.rpow_pos_of_pos hX_pos a
    set L : ℕ := Nat.log 2 ⌊X⌋₊
    have h2L_le_X : (2 : ℝ) ^ L ≤ X := by
      have hX_ge1 : (1 : ℝ) ≤ X := le_trans (by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ (2 * K) := one_le_pow₀ (by norm_num)
        exact this) hX2K
      have hfl_pos : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by simpa using hX_ge1)
      have h1 : 2 ^ L ≤ ⌊X⌋₊ := Nat.pow_log_le_self 2 (by omega)
      exact le_trans (by exact_mod_cast h1) (Nat.floor_le hX_pos.le)
    -- Helper: geometric series bound ∑_{k ∈ range (M + 1)} (2^r)^k ≤ (1 / (1 - 2^{-r})) * 2^{r M}
    have hgeom : ∀ (M : ℕ) {r : ℝ}, 0 < r →
        ∑ k ∈ Finset.range (M + 1), (2 : ℝ) ^ (r * (k : ℝ)) ≤
          (1 / (1 - (2 : ℝ) ^ (-r))) * (2 : ℝ) ^ (r * (M : ℝ)) := by
      intro M r hr
      have h2r_gt1 : (1 : ℝ) < (2 : ℝ) ^ r := Real.one_lt_rpow (by norm_num) hr
      have h2r_pos : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      have hsum_eq : ∑ k ∈ Finset.range (M + 1), (2 : ℝ) ^ (r * (k : ℝ)) =
          ∑ k ∈ Finset.range (M + 1), ((2 : ℝ) ^ r) ^ k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Real.rpow_natCast ((2 : ℝ) ^ r) k, ← Real.rpow_mul (by norm_num)]
      rw [hsum_eq, geom_sum_eq h2r_gt1.ne']
      have hden_pos : (0 : ℝ) < (2 : ℝ) ^ r - 1 := by linarith
      have h1m_eq : (1 - (2 : ℝ) ^ (-r)) * (2 : ℝ) ^ r = (2 : ℝ) ^ r - 1 := by
        rw [sub_mul, one_mul, Real.rpow_neg (by norm_num), inv_mul_cancel₀ h2r_pos.ne']
      have h1m_pos : (0 : ℝ) < 1 - (2 : ℝ) ^ (-r) := by
        have := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2) (by linarith : -r < 0)
        linarith
      have hpow_M1 : ((2 : ℝ) ^ r) ^ (M + 1) = (2 : ℝ) ^ r * (2 : ℝ) ^ (r * (M : ℝ)) := by
        rw [pow_succ', ← Real.rpow_natCast ((2 : ℝ) ^ r) M, ← Real.rpow_mul (by norm_num)]
      rw [hpow_M1, div_le_iff₀ hden_pos]
      have hrhs : 1 / (1 - (2 : ℝ) ^ (-r)) * (2 : ℝ) ^ (r * (M : ℝ)) * ((2 : ℝ) ^ r - 1) =
          (2 : ℝ) ^ r * (2 : ℝ) ^ (r * (M : ℝ)) := by
        rw [← h1m_eq]; field_simp [h1m_pos.ne']
      linarith
    -- Every bad k ∈ range (L + 1) with k ≥ K satisfies b1w * k < a * log_2 X, hence k ≤ M_bad
    set M_bad : ℕ := ⌊(a / b1w) * Real.logb 2 X⌋₊
    have hterm_le : ∀ k ∈ Finset.range (L + 1),
        (S k : ℝ) ≤
          (if k < K then (2 : ℝ) ^ k else 0) +
          (2 : ℝ) ^ (a * (k : ℝ)) +
          (if k ≤ M_bad then (2 : ℝ) ^ (b1w * (k : ℝ)) else 0) := by
      intro k hk
      by_cases hkK : k < K
      · rw [if_pos hkK]
        have h1 : (S k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hStriv k
        have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (a * (k : ℝ)) := by positivity
        have h3 : (0 : ℝ) ≤ if k ≤ M_bad then (2 : ℝ) ^ (b1w * (k : ℝ)) else 0 := by
          split_ifs <;> positivity
        linarith
      · rw [if_neg hkK, zero_add]
        push Not at hkK
        by_cases hgood : ∀ Ki ∈ Ks, k < Ki ∨ (150801 / 49597 : ℝ) * (Ki : ℝ) < (k : ℝ)
        · have h1 := hSgood k hkK hgood
          have h2 : (0 : ℝ) ≤ if k ≤ M_bad then (2 : ℝ) ^ (b1w * (k : ℝ)) else 0 := by
            split_ifs <;> positivity
          linarith
        · push Not at hgood
          obtain ⟨Ki, hKi_mem, hKi_le_k, hk_le_rat⟩ := hgood
          have hKi_pos : 0 < Ki := by
            by_contra h0
            have hKi0 : Ki = 0 := by omega
            subst hKi0
            simp only [Nat.cast_zero, mul_zero] at hk_le_rat
            have hk0 : k = 0 := by
              have : (k : ℝ) ≤ 0 := hk_le_rat
              have : k ≤ 0 := by exact_mod_cast this
              omega
            omega
          have hk_le_L : k ≤ L := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          have h2Ki_le_X : (2 : ℝ) ^ Ki ≤ X :=
            le_trans (pow_le_pow_right₀ (by norm_num) (le_trans hKi_le_k hk_le_L)) h2L_le_X
          have hX_gt_306 : (2 : ℝ) ^ ((306 / 100 : ℝ) * (Ki : ℝ)) < X := by
            rcases hKs Ki hKi_mem with hlt | hgt
            · linarith
            · exact hgt
          have hlogX_gt : (306 / 100 : ℝ) * (Ki : ℝ) < Real.logb 2 X := by
            have h := Real.logb_lt_logb (b := 2) (by norm_num) (by positivity) hX_gt_306
            rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
          have hcoef_lt : (94995558 / 10 ^ 8 : ℝ) * (150801 / 49597 : ℝ) <
              (306 / 100 : ℝ) * (94476 / 10 ^ 5 : ℝ) := by norm_num
          have hKi_pos_r : (0 : ℝ) < (Ki : ℝ) := by exact_mod_cast hKi_pos
          have hprod_lt : b1w * (k : ℝ) < a * Real.logb 2 X := by
            calc b1w * (k : ℝ) ≤ (94995558 / 10 ^ 8 : ℝ) * ((150801 / 49597 : ℝ) * (Ki : ℝ)) :=
                  mul_le_mul hb1w hk_le_rat (Nat.cast_nonneg k) (by positivity)
              _ = ((94995558 / 10 ^ 8 : ℝ) * (150801 / 49597 : ℝ)) * (Ki : ℝ) := by ring
              _ < ((306 / 100 : ℝ) * (94476 / 10 ^ 5 : ℝ)) * (Ki : ℝ) :=
                  mul_lt_mul_of_pos_right hcoef_lt hKi_pos_r
              _ ≤ (306 / 100 : ℝ) * a * (Ki : ℝ) := by nlinarith
              _ = a * ((306 / 100 : ℝ) * (Ki : ℝ)) := by ring
              _ < a * Real.logb 2 X := mul_lt_mul_of_pos_left hlogX_gt ha_pos
          have hk_le_M : k ≤ M_bad := by
            apply Nat.le_floor
            rw [div_mul_eq_mul_div, le_div_iff₀ hb_pos]; linarith
          rw [if_pos hk_le_M]
          have h1 := hSb1w k hkK
          have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ (a * (k : ℝ)) := by positivity
          linarith
    have hsum_split : ∑ k ∈ Finset.range (L + 1), (S k : ℝ) ≤
        (∑ k ∈ Finset.range (L + 1), if k < K then (2 : ℝ) ^ k else 0) +
        (∑ k ∈ Finset.range (L + 1), (2 : ℝ) ^ (a * (k : ℝ))) +
        (∑ k ∈ Finset.range (L + 1), if k ≤ M_bad then (2 : ℝ) ^ (b1w * (k : ℝ)) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum hterm_le
    -- Bound Term 1: < 2^K ≤ (1/8) X^a
    have hT1 : (∑ k ∈ Finset.range (L + 1), if k < K then (2 : ℝ) ^ k else 0) < (1 / 8 : ℝ) * X ^ a := by
      have hle_rangeK : (∑ k ∈ Finset.range (L + 1), if k < K then (2 : ℝ) ^ k else 0) ≤
          ∑ k ∈ Finset.range K, (2 : ℝ) ^ k := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
        exact Finset.mem_range.mpr (Finset.mem_filter.mp hk).2
      have hgeom2 : ∑ k ∈ Finset.range K, (2 : ℝ) ^ k = (2 : ℝ) ^ K - 1 := by
        rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; ring
      have h2K_le : (2 : ℝ) ^ K ≤ (1 / 8 : ℝ) * X ^ a := by
        have h1 : (2 : ℝ) ^ (K + 3) ≤ (2 : ℝ) ^ (2 * a * (K : ℝ)) := by
          rw [← Real.rpow_natCast (2 : ℝ) (K + 3)]
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          have hKr : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
          push_cast; nlinarith
        have h2 : (2 : ℝ) ^ (2 * a * (K : ℝ)) ≤ X ^ a := by
          have hpow := Real.rpow_le_rpow (by positivity) hX2K ha_pos.le
          rw [← Real.rpow_natCast (2 : ℝ) (2 * K), ← Real.rpow_mul (by norm_num)] at hpow
          have : ((2 * K : ℕ) : ℝ) * a = 2 * a * (K : ℝ) := by push_cast; ring
          rwa [← this]
        have h3 : (2 : ℝ) ^ (K + 3) = 8 * (2 : ℝ) ^ K := by rw [pow_add]; ring
        linarith
      linarith
    -- Bound Term 2: ≤ (11/5) X^a
    have hinv_le : ∀ {r : ℝ}, (7 / 8 : ℝ) ≤ r → 1 / (1 - (2 : ℝ) ^ (-r)) ≤ (11 / 5 : ℝ) := by
      intro r hr
      have h2r : (2 : ℝ) ^ (-r) ≤ (2 : ℝ) ^ (-(7 / 8 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h611 : (2 : ℝ) ^ (-(7 / 8 : ℝ)) < (6 / 11 : ℝ) := by
        have hpow8 : ((2 : ℝ) ^ (-(7 / 8 : ℝ))) ^ (8 : ℕ) < (6 / 11 : ℝ) ^ (8 : ℕ) := by
          rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(7 / 8 : ℝ))) 8, ← Real.rpow_mul (by norm_num),
            show -(7 / 8 : ℝ) * ((8 : ℕ) : ℝ) = -((7 : ℕ) : ℝ) by norm_num,
            Real.rpow_neg (by norm_num), Real.rpow_natCast]
          norm_num
        exact lt_of_pow_lt_pow_left₀ 8 (by norm_num) hpow8
      have h1m_ge : (5 / 11 : ℝ) < 1 - (2 : ℝ) ^ (-r) := by linarith
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hT2 : ∑ k ∈ Finset.range (L + 1), (2 : ℝ) ^ (a * (k : ℝ)) ≤ (11 / 5 : ℝ) * X ^ a := by
      have h1 := hgeom L ha_pos
      have h2La : (2 : ℝ) ^ (a * (L : ℝ)) ≤ X ^ a := by
        rw [mul_comm a (L : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
        exact Real.rpow_le_rpow (by positivity) h2L_le_X ha_pos.le
      calc ∑ k ∈ Finset.range (L + 1), (2 : ℝ) ^ (a * (k : ℝ))
          ≤ (1 / (1 - (2 : ℝ) ^ (-a))) * (2 : ℝ) ^ (a * (L : ℝ)) := h1
        _ ≤ (11 / 5 : ℝ) * X ^ a :=
            mul_le_mul (hinv_le ha78) h2La (by positivity) (by norm_num)
    -- Bound Term 3: ≤ (11/5) X^a
    have hT3 : (∑ k ∈ Finset.range (L + 1), if k ≤ M_bad then (2 : ℝ) ^ (b1w * (k : ℝ)) else 0) ≤
        (11 / 5 : ℝ) * X ^ a := by
      have hle_M : (∑ k ∈ Finset.range (L + 1), if k ≤ M_bad then (2 : ℝ) ^ (b1w * (k : ℝ)) else 0) ≤
          ∑ k ∈ Finset.range (M_bad + 1), (2 : ℝ) ^ (b1w * (k : ℝ)) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => by positivity)
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hk).2)
      have h1 := hgeom M_bad hb_pos
      have h2Mb : (2 : ℝ) ^ (b1w * (M_bad : ℝ)) ≤ X ^ a := by
        have hX_ge1 : (1 : ℝ) ≤ X := le_trans (one_le_pow₀ (by norm_num)) hX2K
        have hM_le : (M_bad : ℝ) ≤ (a / b1w) * Real.logb 2 X :=
          Nat.floor_le (mul_nonneg (div_nonneg ha_pos.le hb_pos.le) (Real.logb_nonneg (by norm_num) hX_ge1))
        have hexp : b1w * (M_bad : ℝ) ≤ a * Real.logb 2 X := by
          have := mul_le_mul_of_nonneg_left hM_le hb_pos.le
          have hr : b1w * (a / b1w * Real.logb 2 X) = a * Real.logb 2 X := by field_simp [hb_pos.ne']
          linarith
        calc (2 : ℝ) ^ (b1w * (M_bad : ℝ)) ≤ (2 : ℝ) ^ (a * Real.logb 2 X) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
          _ = ((2 : ℝ) ^ (Real.logb 2 X)) ^ a := by rw [mul_comm, Real.rpow_mul (by norm_num)]
          _ = X ^ a := by rw [Real.rpow_logb (by norm_num) (by norm_num) hX_pos]
      calc (∑ k ∈ Finset.range (L + 1), if k ≤ M_bad then (2 : ℝ) ^ (b1w * (k : ℝ)) else 0)
          ≤ ∑ k ∈ Finset.range (M_bad + 1), (2 : ℝ) ^ (b1w * (k : ℝ)) := hle_M
        _ ≤ (1 / (1 - (2 : ℝ) ^ (-b1w))) * (2 : ℝ) ^ (b1w * (M_bad : ℝ)) := h1
        _ ≤ (11 / 5 : ℝ) * X ^ a :=
            mul_le_mul (hinv_le (le_trans ha78 hab)) h2Mb (by positivity) (by norm_num)
    linarith

end CollatzBarriers

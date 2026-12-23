/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers.Defs
public import CollatzBarriers.SparseEdits
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Nat.Log

import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Find
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Monotone.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Original finite reduction arguments

Statements and pure-kernel proofs of the 11 original finite reduction theorems.
Generated and checked by AI systems.
-/

@[expose] public section

namespace CollatzBarriers

theorem oscillation_step_from_defect_identity
    {Wz Wz' Wy Wy' W2y W2y' Ry Ry' R2y R2y' ω Δ : ℝ}
    (h : 3 * Wz = 2 * Wy - W2y + 2 * Ry - R2y)
    (h' : 3 * Wz' = 2 * Wy' - W2y' + 2 * Ry' - R2y')
    (hWy : |Wy - Wy'| ≤ ω) (hW2y : |W2y - W2y'| ≤ ω)
    (hRy : |Ry - Ry'| ≤ Δ) (hR2y : |R2y - R2y'| ≤ Δ) :
    Wz - Wz' ≤ ω + Δ := by
  obtain ⟨a1, a2⟩ := abs_le.mp hWy
  obtain ⟨b1, b2⟩ := abs_le.mp hW2y
  obtain ⟨c1, c2⟩ := abs_le.mp hRy
  obtain ⟨d1, d2⟩ := abs_le.mp hR2y
  linarith

theorem decimal_odd_successor_le_seven_halves {r : ℕ} (hr : r % 2 = 1) :
    ∃ i ∈ ({1, 2} : Finset ℕ), 2 * T10^[i] r ≤ 7 * r + 1 := by
  have hr2 : ¬ r % 2 = 0 := by omega
  have hT : T10 r = ((r % 10) * r + 1) / 2 := by
    unfold T10
    rw [if_neg hr2]
  have hd : r % 10 = 1 ∨ r % 10 = 3 ∨ r % 10 = 5 ∨ r % 10 = 7 ∨ r % 10 = 9 := by
    omega
  rcases hd with h | h | h | h | h
  · exact ⟨1, by simp, by rw [Function.iterate_one, hT, h]; omega⟩
  · exact ⟨1, by simp, by rw [Function.iterate_one, hT, h]; omega⟩
  · exact ⟨1, by simp, by rw [Function.iterate_one, hT, h]; omega⟩
  · exact ⟨1, by simp, by rw [Function.iterate_one, hT, h]; omega⟩
  · refine ⟨2, by simp, ?_⟩
    rw [show T10^[2] r = T10 (T10 r) from rfl, hT, h]
    by_cases hx : (9 * r + 1) / 2 % 2 = 0
    · unfold T10
      rw [if_pos hx]
      omega
    · have hx10 : (9 * r + 1) / 2 % 10 = 1 := by omega
      unfold T10
      rw [if_neg hx, hx10, one_mul]
      omega

private theorem least_T3_shape_of_escape {a : ℕ} (ha : 1 ≤ a)
    (hesc : ∀ j : ℕ, T3^[j] a ≠ 1)
    (hmin : ∀ n : ℕ, 1 ≤ n → n < a → ∃ j : ℕ, T3^[j] n = 1) :
    a % 2 = 1 ∧ 7 ≤ a ∧ a % 3 ≠ 2 ∧ 3 * (4 * a + 1) + 1 = 4 * (3 * a + 1) ∧
    T3^[3] (4 * a + 1) = T3 a := by
  have hne1 : a ≠ 1 := by
    rintro rfl
    exact hesc 0 rfl
  -- a smaller successor of `a` would carry `a` to `1`
  have hsucc : ∀ n : ℕ, 1 ≤ n → n < a → T3 a = n → False := by
    intro n hn1 hna hT
    obtain ⟨j, hj⟩ := hmin n hn1 hna
    exact hesc (j + 1) (by rw [Function.iterate_succ_apply, hT]; exact hj)
  have hodd : a % 2 = 1 := by
    by_contra h
    have h0 : a % 2 = 0 := by omega
    exact hsucc (a / 2) (by omega) (by omega) (by unfold T3; rw [if_pos h0])
  -- a smaller predecessor of `a` would reach `1` through `a`
  have hpred : ∀ n : ℕ, 3 ≤ n → n < a → T3 n = a → False := by
    intro n hn3 hna hT
    obtain ⟨j, hj⟩ := hmin n (by omega) hna
    cases j with
    | zero =>
      rw [Function.iterate_zero, id] at hj
      omega
    | succ j =>
      rw [Function.iterate_succ_apply, hT] at hj
      exact hesc j hj
  have hmod3 : a % 3 ≠ 2 := by
    intro h
    have hn : ¬ (2 * a - 1) / 3 % 2 = 0 := by omega
    refine hpred ((2 * a - 1) / 3) (by omega) (by omega) ?_
    unfold T3
    rw [if_neg hn]
    omega
  have hne3 : a ≠ 3 := by
    rintro rfl
    exact hesc 5 (by decide)
  refine ⟨hodd, by omega, hmod3, by ring, ?_⟩
  show T3 (T3 (T3 (4 * a + 1))) = T3 a
  have c1 : ¬ (4 * a + 1) % 2 = 0 := by omega
  have c2 : (6 * a + 2) % 2 = 0 := by omega
  have c3 : (3 * a + 1) % 2 = 0 := by omega
  have c4 : ¬ a % 2 = 0 := by omega
  have e1 : T3 (4 * a + 1) = 6 * a + 2 := by
    unfold T3
    rw [if_neg c1]
    omega
  have e2 : T3 (6 * a + 2) = 3 * a + 1 := by
    unfold T3
    rw [if_pos c2]
    omega
  have e3 : T3 (3 * a + 1) = T3 a := by
    unfold T3
    rw [if_pos c3, if_neg c4]
  rw [e1, e2, e3]

theorem least_T3_exception_shape {a : ℕ} (ha : 1 ≤ a)
    (hmin : ∀ n : ℕ, 1 ≤ n → n < a → ∃ j : ℕ, T3^[j] n = 1) :
    (∃ j : ℕ, T3^[j] a = 1) ∨
    (a % 2 = 1 ∧ 7 ≤ a ∧ a % 3 ≠ 2 ∧ 3 * (4 * a + 1) + 1 = 4 * (3 * a + 1) ∧
      T3^[3] (4 * a + 1) = T3 a) := by
  by_cases h : ∃ j : ℕ, T3^[j] a = 1
  · exact Or.inl h
  · right
    exact least_T3_shape_of_escape ha (fun j hj => h ⟨j, hj⟩) hmin

theorem classical_prefactor_absorbed_beyond_2_pow_40 {k : ℝ}
    (hk : (2 : ℝ) ^ (40 : ℕ) ≤ k) :
    65 + 3 * Real.logb 2 (k + 1) < 4 / 10 ^ 9 * k := by
  have hc : (0 : ℝ) < 2 ^ (40 : ℕ) := by positivity
  have hk1 : 0 < k + 1 := by linarith
  have hlog2 := Real.log_two_gt_d9
  have hq : 0 < (k + 1) / 2 ^ (40 : ℕ) := div_pos hk1 hc
  have h1 := Real.log_le_sub_one_of_pos hq
  rw [Real.log_div hk1.ne' hc.ne', Real.log_pow] at h1
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (k + 1) / 2 ^ (40 : ℕ) := ⟨_, rfl⟩
  rw [← hu] at h1
  have hku : k + 1 = u * 2 ^ (40 : ℕ) := by rw [hu, div_mul_cancel₀ _ hc.ne']
  norm_num at hku h1 hk
  have hu1 : 1 ≤ u := by linarith
  have hl2 : 0 < Real.log 2 := by linarith
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = Real.logb 2 (k + 1) := ⟨_, rfl⟩
  have hyl : y * Real.log 2 = Real.log (k + 1) := by
    rw [hy, Real.logb, div_mul_cancel₀ _ hl2.ne']
  have hyu : y < 40 + 2 * u := by
    by_contra hcon
    push_neg at hcon
    have h2 := mul_le_mul_of_nonneg_right hcon hl2.le
    have h3 : u * 0.6931471803 < u * Real.log 2 :=
      mul_lt_mul_of_pos_left hlog2 (by linarith)
    nlinarith
  rw [← hy]
  linarith

theorem scale_tower_geometric_sums {α D B : ℝ} (hα : 1 < α) (hD : 0 < D)
    (hB : 0 < B) (L : ℕ → ℝ) (hL : ∀ i : ℕ, α ^ ((i : ℝ) - 1) * B ≤ L i) :
    (∀ j : ℕ, ∑ i ∈ Finset.range j, L i ^ (-D) ≤
      α ^ D * B ^ (-D) / (1 - α ^ (-D))) ∧
    (∀ j : ℕ, ∑ i ∈ Finset.range (j + 1), α ^ i ≤ α / (α - 1) * α ^ j) := by
  have hα0 : 0 < α := by linarith
  have hr0 : 0 < α ^ (-D) := Real.rpow_pos_of_pos hα0 _
  have hr1 : α ^ (-D) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hα (by linarith)
  refine ⟨fun j => ?_, fun j => ?_⟩
  · have hterm : ∀ i ∈ Finset.range j,
        L i ^ (-D) ≤ α ^ D * B ^ (-D) * (α ^ (-D)) ^ i := by
      intro i _
      have hpos : 0 < α ^ ((i : ℝ) - 1) * B := by positivity
      calc L i ^ (-D) ≤ (α ^ ((i : ℝ) - 1) * B) ^ (-D) :=
            Real.rpow_le_rpow_of_nonpos hpos (hL i) (by linarith)
        _ = α ^ D * B ^ (-D) * (α ^ (-D)) ^ i := by
            rw [Real.mul_rpow (by positivity) hB.le, ← Real.rpow_mul hα0.le,
              ← Real.rpow_natCast, ← Real.rpow_mul hα0.le,
              show ((i : ℝ) - 1) * -D = D + -D * (i : ℝ) by ring,
              Real.rpow_add hα0]
            ring
    calc ∑ i ∈ Finset.range j, L i ^ (-D)
        ≤ ∑ i ∈ Finset.range j, α ^ D * B ^ (-D) * (α ^ (-D)) ^ i :=
          Finset.sum_le_sum hterm
      _ = α ^ D * B ^ (-D) * ∑ i ∈ Finset.range j, (α ^ (-D)) ^ i := by
          rw [Finset.mul_sum]
      _ ≤ α ^ D * B ^ (-D) * ((α ^ (-D)) ^ 0 / (1 - α ^ (-D))) := by
          have hC : 0 ≤ α ^ D * B ^ (-D) := by positivity
          apply mul_le_mul_of_nonneg_left _ hC
          rw [Finset.range_eq_Ico]
          exact geom_sum_Ico_le_of_lt_one hr0.le hr1
      _ = α ^ D * B ^ (-D) / (1 - α ^ (-D)) := by rw [pow_zero]; ring
  · have hα1 : 0 < α - 1 := by linarith
    rw [geom_sum_eq hα.ne',
      show α / (α - 1) * α ^ j = α ^ (j + 1) / (α - 1) by rw [pow_succ]; ring]
    exact div_le_div_of_nonneg_right (by linarith) hα1.le

theorem unrestricted_oscillation_gap {k : ℕ} {s : ℝ} (ω : ℕ → ℝ)
    (R : Fin (2 * 3 ^ k) → ℝ) (hR_sum : ∑ x, R x = 0)
    (hR_low : ∀ x, -(24 * (1 - s)) ≤ R x) (h0 : ω 0 = 1) (hk : ω k = 0)
    (hstep : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∃ x y, ω (j - 1) ≤ ω j + (R x - R y)) :
    1 ≤ 48 * (k : ℝ) * 3 ^ k * (1 - s) := by
  -- every defect value is at most `(2·3^k - 1)·24(1-s)`
  have hup : ∀ x, R x + 24 * (1 - s) ≤ (2 * 3 ^ k : ℝ) * (24 * (1 - s)) := by
    intro x
    have h1 : R x + 24 * (1 - s) ≤ ∑ y, (R y + 24 * (1 - s)) :=
      Finset.single_le_sum (f := fun y => R y + 24 * (1 - s))
        (fun y _ => by linarith [hR_low y]) (Finset.mem_univ x)
    rw [Finset.sum_add_distrib, hR_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at h1
    push_cast at h1
    linarith
  have hterm : ∀ j ∈ Finset.range k,
      ω j - ω (j + 1) ≤ (2 * 3 ^ k : ℝ) * (24 * (1 - s)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    obtain ⟨x, y, hxy⟩ := hstep (j + 1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hxy
    have hx := hup x
    have hy := hR_low y
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_range_sub', Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    h0, hk] at hsum
  linarith

theorem inverse_stem_first_entry_bound {M a : ℕ} (ha1 : 1 ≤ a) (haM : a ≤ M)
    (ha2 : a % 2 = 1) (ha3 : a % 3 ≠ 0) :
    ∃ v b : ℕ, 1 ≤ v ∧ 3 * b + 1 = 2 ^ v * a ∧ M < b ∧ b ≤ 16 * M + 5 ∧
      b % 2 = 1 ∧ b % 3 ≠ 0 := by
  -- climbing `b ↦ 4b + 1` (that is `v ↦ v + 2`) first passes `M` at a value at most `4M + 1`
  have climb : ∀ n b v : ℕ, M + 1 - b ≤ n → 1 ≤ v → 3 * b + 1 = 2 ^ v * a →
      b ≤ 4 * M + 1 → ∃ v' b' : ℕ, 1 ≤ v' ∧ 3 * b' + 1 = 2 ^ v' * a ∧ M < b' ∧
        b' ≤ 4 * M + 1 := by
    intro n
    induction n with
    | zero =>
      intro b v hn hv he hb
      exact ⟨v, b, hv, he, by omega, hb⟩
    | succ n ih =>
      intro b v hn hv he hb
      by_cases hMb : M < b
      · exact ⟨v, b, hv, he, hMb, hb⟩
      · refine ih (4 * b + 1) (v + 2) (by omega) (by omega) ?_ (by omega)
        rw [show 2 ^ (v + 2) * a = 4 * (2 ^ v * a) by ring, ← he]
        ring
  have start : ∃ v b : ℕ, 1 ≤ v ∧ 3 * b + 1 = 2 ^ v * a ∧ b ≤ 4 * M + 1 := by
    by_cases h2 : a % 3 = 2
    · exact ⟨1, (2 * a - 1) / 3, le_rfl, by rw [pow_one]; omega, by omega⟩
    · refine ⟨2, (4 * a - 1) / 3, by norm_num, ?_, by omega⟩
      rw [show (2 : ℕ) ^ 2 = 4 by norm_num]
      omega
  obtain ⟨v0, b0, hv0, he0, hb0⟩ := start
  obtain ⟨v, b, hv, he, hMb, hb⟩ := climb (M + 1) b0 v0 (by omega) hv0 he0 hb0
  have hodd : b % 2 = 1 := by
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    have h2 : 2 ^ (w + 1) * a = 2 * (2 ^ w * a) := by ring
    omega
  by_cases h3 : b % 3 = 0
  · refine ⟨v + 2, 4 * b + 1, by omega, ?_, by omega, by omega, by omega, by omega⟩
    rw [show 2 ^ (v + 2) * a = 4 * (2 ^ v * a) by ring, ← he]
    ring
  · exact ⟨v, b, hv, he, hMb, by omega, hodd, h3⟩

private theorem spineT_le_succ {t0 : ℕ} (ht : 2 ≤ t0) (j : ℕ) :
    spineT t0 j ≤ spineT t0 (j + 1) := by
  have h := spineT_ge_two ht j
  show spineT t0 j ≤ 3 * spineT t0 j / 2
  omega

private theorem spineT_two_pow {t0 : ℕ} (ht : 2 ≤ t0) (m : ℕ) :
    2 ^ (m + 1) ≤ spineT t0 (2 * m) := by
  induction m with
  | zero => show 2 ^ 1 ≤ t0; omega
  | succ m ih =>
    have h := spineT_ge_two ht (2 * m)
    have hd : 2 * spineT t0 (2 * m) ≤ spineT t0 (2 * m + 2) := by
      show 2 * spineT t0 (2 * m) ≤ 3 * (3 * spineT t0 (2 * m) / 2) / 2
      omega
    rw [show 2 * (m + 1) = 2 * m + 2 by ring, pow_succ]
    omega

theorem spine_dyadic_preimage_count {t0 : ℕ} (ht : 2 ≤ t0) (X : ℕ) :
    {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∃ e j : ℕ, n = 2 ^ e * spineS t0 j}.ncard ≤
      4 * (Nat.log 2 X + 1) ^ 2 := by
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 X := ⟨_, rfl⟩
  rw [← hL]
  obtain ⟨F, hF⟩ : ∃ F : Finset ℕ, F = (Finset.range (L + 1) ×ˢ
      Finset.range (2 * L + 2)).image (fun p : ℕ × ℕ => 2 ^ p.1 * spineS t0 p.2) :=
    ⟨_, rfl⟩
  have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∃ e j : ℕ, n = 2 ^ e * spineS t0 j} ⊆
      (F : Set ℕ) := by
    rintro n ⟨_, hnX, e, j, rfl⟩
    have hs1 : 1 ≤ spineS t0 j := by unfold spineS; omega
    have he : 2 ^ e ≤ X := le_trans (Nat.le_mul_of_pos_right _ hs1) hnX
    have hel : e ≤ L := hL ▸ Nat.le_log_of_pow_le (by norm_num) he
    have hsX : spineS t0 j ≤ X :=
      le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hnX
    have h2m : spineT t0 (2 * (j / 2)) ≤ spineT t0 j :=
      monotone_nat_of_le_succ (spineT_le_succ ht) (by omega)
    have hp := spineT_two_pow ht (j / 2)
    have hpX : 2 ^ (j / 2 + 1) ≤ X := by unfold spineS at hsX; omega
    have hml : j / 2 + 1 ≤ L := hL ▸ Nat.le_log_of_pow_le (by norm_num) hpX
    rw [hF, Finset.coe_image]
    refine ⟨(e, j), ?_, rfl⟩
    simp only [Finset.coe_product, Set.mem_prod, Finset.coe_range, Set.mem_Iio]
    omega
  calc _ ≤ (F : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = F.card := Set.ncard_coe_finset _
    _ ≤ (Finset.range (L + 1) ×ˢ Finset.range (2 * L + 2)).card := by
        rw [hF]; exact Finset.card_image_le
    _ = (L + 1) * (2 * L + 2) := by
        rw [Finset.card_product, Finset.card_range, Finset.card_range]
    _ ≤ 4 * (L + 1) ^ 2 := by
        rw [show (L + 1) * (2 * L + 2) = 2 * (L + 1) ^ 2 by ring]
        omega

private theorem spine_iter_edit {t0 : ℕ} (F : ℕ → ℕ)
    (hF : ∀ i : ℕ, F (spineS t0 i) = spineS t0 (i + 1)) (j i : ℕ) :
    F^[i] (spineS t0 j) = spineS t0 (j + i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, hF,
      (by omega : j + (i + 1) = j + i + 1)]

private theorem spine_orbit_floor_eq {t0 j : ℕ} (G : ℕ → ℕ) (n : ℕ)
    (h : 1 ≤ n ∧ n ≤ spineS t0 j ∧ ∀ i : ℕ, spineS t0 j ≤ G^[i] n) :
    n = spineS t0 j := by
  have h0 := h.2.2 0
  simp only [Function.iterate_zero, id_eq] at h0
  omega

theorem sparse_spine_diagonal_jump {t0 : ℕ} (ht : 2 ≤ t0) (j : ℕ) (F : ℕ → ℕ)
    (hF : ∀ i : ℕ, F (spineS t0 i) = spineS t0 (i + 1)) :
    {n : ℕ | 1 ≤ n ∧ n ≤ spineS t0 j ∧ ∀ i : ℕ, spineS t0 j ≤ F^[i] n}.ncard = 1 ∧
    {n : ℕ | 1 ≤ n ∧ n ≤ spineS t0 j ∧ ∀ i : ℕ, spineS t0 j ≤ T3^[i] n}.ncard = 0 ∧
    {n : ℕ | 1 ≤ n ∧ n ≤ spineS t0 j ∧ ∀ i : ℕ, spineS t0 j ≤ T10^[i] n}.ncard = 0 := by
  have hmono : Monotone (spineS t0) :=
    monotone_nat_of_le_succ fun m => le_of_lt (spineS_properties ht m).2.2.2.2.1
  have hcon := spine_original_maps_contract ht j
  refine ⟨?_, ?_, ?_⟩
  · have hset : {n : ℕ | 1 ≤ n ∧ n ≤ spineS t0 j ∧
        ∀ i : ℕ, spineS t0 j ≤ F^[i] n} = {spineS t0 j} := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
      constructor
      · exact spine_orbit_floor_eq F n
      · rintro rfl
        refine ⟨by unfold spineS; omega, le_rfl, fun i => ?_⟩
        rw [spine_iter_edit F hF j i]
        exact hmono (Nat.le_add_right j i)
    rw [hset, Set.ncard_singleton]
  · have hset : {n : ℕ | 1 ≤ n ∧ n ≤ spineS t0 j ∧
        ∀ i : ℕ, spineS t0 j ≤ T3^[i] n} = ∅ := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have hn := spine_orbit_floor_eq T3 n h
      have h2 := h.2.2 2
      rw [hn] at h2
      omega
    rw [hset, Set.ncard_empty]
  · have hset : {n : ℕ | 1 ≤ n ∧ n ≤ spineS t0 j ∧
        ∀ i : ℕ, spineS t0 j ≤ T10^[i] n} = ∅ := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      have hn := spine_orbit_floor_eq T10 n h
      have h4 := h.2.2 4
      rw [hn] at h4
      omega
    rw [hset, Set.ncard_empty]

/-- **Sparse-Edit Orbit Agreement and `O((log X)^2)` Discrepancy Bound (Paper 4, Theorem 8):**
For any `t0 ≥ 2` and any original map `G` that halves even integers and never sends an odd integer
to a multiple of `105` (covering BOTH `T3` and `T10` by `no_odd_predecessor_mul_105`), if `F`
agrees with `G` off the sparse spine `{spineS t0 j}`, then:
1. Every start `n` outside `{2^e · spineS t0 j}` has identical forward orbit `F^[k] n = G^[k] n`
   for all `k : ℕ`;
2. On every prefix `[1, X]`, at most `4 (⌊log_2 X⌋ + 1)^2` starts have any difference between
   their `F`- and `G`-orbits (leaving every fixed-`Y` limiting minimum law unchanged). -/
theorem sparse_spine_edit_orbit_agreement {t0 : ℕ} (ht : 2 ≤ t0) (G F : ℕ → ℕ)
    (hG_even : ∀ m : ℕ, m % 2 = 0 → G m = m / 2)
    (hG_odd : ∀ m : ℕ, m % 2 = 1 → ¬ (105 ∣ G m))
    (hagree : ∀ m : ℕ, (∀ j : ℕ, m ≠ spineS t0 j) → F m = G m) :
    (∀ n : ℕ, (∀ e j : ℕ, n ≠ 2 ^ e * spineS t0 j) → ∀ k : ℕ, F^[k] n = G^[k] n) ∧
    (∀ X : ℕ, {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∃ k : ℕ, F^[k] n ≠ G^[k] n}.ncard ≤
      4 * (Nat.log 2 X + 1) ^ 2) := by
  have hpoint : ∀ n : ℕ, (∀ e j : ℕ, n ≠ 2 ^ e * spineS t0 j) → ∀ k : ℕ, F^[k] n = G^[k] n := by
    intro n hn
    have havoid : ∀ k e j : ℕ, G^[k] n ≠ 2 ^ e * spineS t0 j := by
      intro k
      induction k with
      | zero =>
        intro e j
        simpa using hn e j
      | succ k ih =>
        intro e j heq
        rw [Function.iterate_succ_apply'] at heq
        by_cases hev : G^[k] n % 2 = 0
        · have hdiv := hG_even (G^[k] n) hev
          rw [hdiv] at heq
          apply ih (e + 1) j
          rw [pow_succ', mul_assoc]
          omega
        · have hodd : G^[k] n % 2 = 1 := by omega
          have hdvd105 : 105 ∣ G (G^[k] n) := by
            rw [heq]
            exact dvd_mul_of_dvd_right (spineS_properties ht j).1 (2 ^ e)
          exact hG_odd (G^[k] n) hodd hdvd105
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      apply hagree
      intro j
      simpa using havoid k 0 j
  refine ⟨hpoint, fun X => ?_⟩
  have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∃ k : ℕ, F^[k] n ≠ G^[k] n} ⊆
      {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∃ e j : ℕ, n = 2 ^ e * spineS t0 j} := by
    rintro n ⟨h1, h2, k, hne⟩
    refine ⟨h1, h2, ?_⟩
    by_contra hno
    push Not at hno
    exact hne (hpoint n hno k)
  have hfin : {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∃ e j : ℕ, n = 2 ^ e * spineS t0 j}.Finite :=
    (Finset.Icc 1 X).finite_toSet.subset (fun _ h => Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩)
  exact (Set.ncard_le_ncard hsub hfin).trans (spine_dyadic_preimage_count ht X)

private theorem spineS_strictMono {t0 : ℕ} (ht : 2 ≤ t0) : StrictMono (spineS t0) :=
  strictMono_nat_of_lt_succ fun j => (spineS_properties ht j).2.2.2.2.1

private theorem findSpineIndexAux_some {t0 n b j : ℕ}
    (h : findSpineIndexAux t0 n b = some j) : spineS t0 j = n := by
  induction b with
  | zero =>
    unfold findSpineIndexAux at h
    by_cases heq : spineS t0 0 = n
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ heq
    · simp only [heq, ↓reduceIte, reduceCtorEq] at h
  | succ b ih =>
    unfold findSpineIndexAux at h
    by_cases heq : spineS t0 (b + 1) = n
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      exact h ▸ heq
    · simp only [heq, ↓reduceIte] at h
      exact ih h

private theorem findSpineIndexAux_of_eq {t0 n b j : ℕ} (ht : 2 ≤ t0)
    (hjb : j ≤ b) (h : spineS t0 j = n) : findSpineIndexAux t0 n b = some j := by
  induction b with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0
    unfold findSpineIndexAux
    simp only [h, ↓reduceIte]
  | succ b ih =>
    unfold findSpineIndexAux
    by_cases heq : spineS t0 (b + 1) = n
    · simp only [heq, ↓reduceIte]
      have hjeq : b + 1 = j := (spineS_strictMono ht).injective (heq.trans h.symm)
      rw [hjeq]
    · simp only [heq, ↓reduceIte]
      have hjb' : j ≤ b := by
        have hne : j ≠ b + 1 := fun h1 => heq (h1 ▸ h)
        omega
      exact ih hjb'

/-- **Explicit Exponent-1 Comparison Map Escaping Tail `≤ 6 X / Y` (Paper 4, Theorem 8):**
For every `t0 ≥ 2`, `X : ℕ`, and `Y ≥ 1`, the explicit comparison map `spineComparisonMap t0`
(sending `spineS t0 j ↦ spineS t0 (j + 1)`, evens to `n / 2`, and non-spine odds to `1`):
1. Advances every spine point `spineS t0 j ↦ spineS t0 (j + 1)` (so `spineS t0 0` escapes);
2. Restricts every start staying strictly above `Y` to `{2^e · spineS t0 j : Y < spineS t0 j}`;
3. Obeys the exponent-1 tail bound `E(X, Y) ≤ 6 X / Y` on `[1, X]`. -/
theorem comparison_map_escaping_tail_le_six {t0 : ℕ} (ht : 2 ≤ t0) (X Y : ℕ) (hY : 1 ≤ Y) :
    (∀ j : ℕ, spineComparisonMap t0 (spineS t0 j) = spineS t0 (j + 1)) ∧
    (∀ n : ℕ, (∀ k : ℕ, Y < (spineComparisonMap t0)^[k] n) →
      ∃ e j : ℕ, n = 2 ^ e * spineS t0 j ∧ Y < spineS t0 j) ∧
    (({n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ k : ℕ, Y < (spineComparisonMap t0)^[k] n}.ncard : ℝ) ≤
      6 * (X : ℝ) / (Y : ℝ)) := by
  have hjle : ∀ j : ℕ, j ≤ spineS t0 j := (spineS_strictMono ht).id_le
  have hsp : ∀ j : ℕ, spineComparisonMap t0 (spineS t0 j) = spineS t0 (j + 1) := by
    intro j
    unfold spineComparisonMap
    rw [findSpineIndexAux_of_eq ht (hjle j) rfl]
  have hnonsp : ∀ n : ℕ, (∀ j : ℕ, spineS t0 j ≠ n) →
      spineComparisonMap t0 n = if n % 2 = 0 then n / 2 else 1 := by
    intro n hno
    unfold spineComparisonMap
    cases hres : findSpineIndexAux t0 n n with
    | none => rfl
    | some j => exact absurd (findSpineIndexAux_some hres) (hno j)
  have hchar : ∀ n : ℕ, (∀ k : ℕ, Y < (spineComparisonMap t0)^[k] n) →
      ∃ e j : ℕ, n = 2 ^ e * spineS t0 j ∧ Y < spineS t0 j := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro hstay
      have hnY : Y < n := by simpa using hstay 0
      by_cases hex : ∃ j : ℕ, spineS t0 j = n
      · obtain ⟨j, rfl⟩ := hex
        exact ⟨0, j, by simp, hnY⟩
      · push Not at hex
        have hstep := hnonsp n hex
        by_cases hev : n % 2 = 0
        · simp only [hev, ↓reduceIte] at hstep
          have hlt : n / 2 < n := by omega
          have hstay' : ∀ k : ℕ, Y < (spineComparisonMap t0)^[k] (n / 2) := by
            intro k
            have hk1 := hstay (k + 1)
            rw [Function.iterate_succ_apply, hstep] at hk1
            exact hk1
          obtain ⟨e, j, hdiv_eq, hjY⟩ := ih (n / 2) hlt hstay'
          refine ⟨e + 1, j, ?_, hjY⟩
          rw [pow_succ', mul_assoc]
          omega
        · simp only [hev, ↓reduceIte] at hstep
          have h1 := hstay 1
          rw [Function.iterate_one, hstep] at h1
          omega
  refine ⟨hsp, hchar, ?_⟩
  classical
  have hex_above : ∃ j : ℕ, Y < spineS t0 j :=
    ⟨Y + 1, lt_of_lt_of_le (Nat.lt_succ_self Y) (hjle (Y + 1))⟩
  let j0 : ℕ := Nat.find hex_above
  have hj0_gt : Y < spineS t0 j0 := Nat.find_spec hex_above
  have hj0_min : ∀ j : ℕ, Y < spineS t0 j → j0 ≤ j := fun j hj => Nat.find_min' hex_above hj
  let N : ℕ := X + 1
  let B : ℕ → Finset ℕ := fun k =>
    (Finset.Icc 1 (X / spineS t0 (j0 + k))).image (fun q => q * spineS t0 (j0 + k))
  let U : Finset ℕ := (Finset.range N).biUnion B
  have hsub : {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ k : ℕ, Y < (spineComparisonMap t0)^[k] n} ⊆ (U : Set ℕ) := by
    rintro n ⟨_, hnX, hstay⟩
    obtain ⟨e, j, rfl, hjY⟩ := hchar n hstay
    have hj0j : j0 ≤ j := hj0_min j hjY
    let k : ℕ := j - j0
    have hjk : j0 + k = j := by dsimp [k]; omega
    have hs_pos : 0 < spineS t0 j := by unfold spineS; omega
    have hs_le_X : spineS t0 j ≤ X :=
      le_trans (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos e)) hnX
    have hkN : k < N := by
      have hjX : j ≤ X := le_trans (hjle j) hs_le_X
      dsimp [k, N]; omega
    rw [Finset.mem_coe, Finset.mem_biUnion]
    refine ⟨k, Finset.mem_range.mpr hkN, ?_⟩
    dsimp [B]
    rw [hjk, Finset.mem_image]
    refine ⟨2 ^ e, Finset.mem_Icc.mpr ⟨Nat.one_le_pow e 2 (by decide), ?_⟩, rfl⟩
    exact (Nat.le_div_iff_mul_le hs_pos).mpr hnX
  have hcard_nat : {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ k : ℕ, Y < (spineComparisonMap t0)^[k] n}.ncard ≤
      ∑ k ∈ Finset.range N, (B k).card := by
    calc {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ k : ℕ, Y < (spineComparisonMap t0)^[k] n}.ncard
        ≤ (U : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet U)
      _ = U.card := Set.ncard_coe_finset U
      _ ≤ ∑ k ∈ Finset.range N, (B k).card := Finset.card_biUnion_le
  have hcard_real :
      ({n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ k : ℕ, Y < (spineComparisonMap t0)^[k] n}.ncard : ℝ) ≤
      ∑ k ∈ Finset.range N, (X : ℝ) / (spineS t0 (j0 + k) : ℝ) := by
    have h1 : ({n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ k : ℕ, Y < (spineComparisonMap t0)^[k] n}.ncard : ℝ) ≤
        ((∑ k ∈ Finset.range N, (B k).card : ℕ) : ℝ) := by exact_mod_cast hcard_nat
    rw [Nat.cast_sum] at h1
    refine h1.trans (Finset.sum_le_sum fun k _ => ?_)
    have hBk_le : (B k).card ≤ X / spineS t0 (j0 + k) := by
      calc (B k).card ≤ (Finset.Icc 1 (X / spineS t0 (j0 + k))).card := Finset.card_image_le
        _ = X / spineS t0 (j0 + k) := by simp [Nat.card_Icc]
    have hs_pos : (0 : ℝ) < (spineS t0 (j0 + k) : ℝ) := by
      have : 0 < spineS t0 (j0 + k) := by unfold spineS; omega
      exact_mod_cast this
    have hdiv_le : ((X / spineS t0 (j0 + k) : ℕ) : ℝ) ≤ (X : ℝ) / (spineS t0 (j0 + k) : ℝ) := by
      rw [le_div_iff₀ hs_pos]
      have hmul : (X / spineS t0 (j0 + k)) * spineS t0 (j0 + k) ≤ X :=
        Nat.div_mul_le_self X (spineS t0 (j0 + k))
      exact_mod_cast hmul
    exact le_trans (by exact_mod_cast hBk_le) hdiv_le
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast hY
  have hs0 : (Y : ℝ) < (spineS t0 (j0 + 0) : ℝ) := by
    simpa using (show (Y : ℝ) < (spineS t0 j0 : ℝ) by exact_mod_cast hj0_gt)
  have hgrow : ∀ k : ℕ, (6 / 5 : ℝ) * (spineS t0 (j0 + k) : ℝ) ≤ (spineS t0 (j0 + (k + 1)) : ℝ) := by
    intro k
    have h65 := (spineS_properties ht (j0 + k)).2.2.2.2.2.1
    have h65r : (6 : ℝ) * (spineS t0 (j0 + k) : ℝ) ≤ 5 * (spineS t0 (j0 + k + 1) : ℝ) := by
      exact_mod_cast h65
    rw [show j0 + (k + 1) = j0 + k + 1 by omega]
    linarith
  exact hcard_real.trans
    (exponent_one_tail_sum_le_six (Nat.cast_nonneg X) hY_pos
      (fun k => (spineS t0 (j0 + k) : ℝ)) hs0 hgrow N)

end CollatzBarriers

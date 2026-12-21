/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers.Defs
public import CollatzBarriers.Thm11Reserves

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 11(iii): General Decimal Height-Reserve Induction

Pure-kernel Lean 4 formalization of the general finite-row-to-all-scale-first-odd-entry
induction for the decimal Ouroboros map `T_10` (Paper 4, Theorem 11(iii) / U4):

- `decimal_tree_count_from_row_inequalities`: Given any modulus `Q` with `35 ∣ Q`, `s > 0`,
  and positive weights `W : Bool → Fin 9 → Fin Q → ℝ` (`0 ≤ W ≤ S`, `w_0 ≤ W(A, 0, r)`)
  satisfying the native + mixed height-reserve row inequalities (types `1, 7 mod 10`,
  9 half-power-of-two reserves `h ∈ Fin 9`, native `2^v x - 1` and mixed
  `((2^w ((2^v x - 1) / 5) - 1) / 7)` edges), constructs for every `M ≥ 8`, odd `1 ≤ a ≤ M`
  with `5 ∤ a`, and real `X ≥ 288 M`, a finite set `T` of distinct odd integers `1 ≤ n ≤ X`
  whose odd-accelerated `T_10` orbit enters `[1, M]` for the first time at `a` with
  `|T| ≥ (w_0 / (400 S · 288^s)) (X / M)^s` (specializing to `≥ (1/80000) (X / M)^{1247/2500}`
  at the `771,750`-state certificate parameters `s = 1247/2500`, `w_0 ≥ 88,520,681`, `S ≤ 10^9`),
  and composes directly with `decimal_reserve_finite_attractor_iff` to yield the complete
  Theorem 11(iii) finite-attractor equivalence from atomic finite decimal row inequalities.

Generated and checked by AI systems.
-/

@[expose] public section

namespace CollatzBarriers

/-! ## 1. Odd-Part and `T10` / `decOddAccel` Bridges -/

private theorem oddPartAux_zero : ∀ fuel : ℕ, oddPartAux fuel 0 = 0
  | 0 => rfl
  | fuel + 1 => by simp [oddPartAux, oddPartAux_zero fuel]

private theorem oddPartAux_eq_of_ge : ∀ (fuel n : ℕ), n ≤ fuel → oddPartAux fuel n = oddPart n
  | 0, n, hn => by
    have : n = 0 := by omega
    subst this; rfl
  | fuel + 1, n, hn => by
    unfold oddPart
    by_cases h0 : n = 0
    · subst h0; simp [oddPartAux, oddPartAux_zero]
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [oddPartAux]
      split_ifs with hev
      · have hhalf_le1 : (m + 1) / 2 ≤ fuel := by omega
        have hhalf_le2 : (m + 1) / 2 ≤ m := by omega
        rw [oddPartAux_eq_of_ge fuel ((m + 1) / 2) hhalf_le1,
          oddPartAux_eq_of_ge m ((m + 1) / 2) hhalf_le2]
      · rfl

private theorem oddPart_of_odd {n : ℕ} (h : n % 2 = 1) : oddPart n = n := by
  cases n with
  | zero => omega
  | succ m =>
    unfold oddPart
    simp [oddPartAux, show ¬ (m + 1) % 2 = 0 by omega]

private theorem oddPart_two_mul (n : ℕ) : oddPart (2 * n) = oddPart n := by
  cases n with
  | zero => rfl
  | succ m =>
    have h2 : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
    unfold oddPart
    rw [h2]
    simp only [oddPartAux, show ((2 * m + 1) + 1) % 2 = 0 by omega, ↓reduceIte]
    have hdiv : ((2 * m + 1) + 1) / 2 = m + 1 := by omega
    rw [hdiv]
    exact oddPartAux_eq_of_ge (2 * m + 1) (m + 1) (by omega)

private theorem oddPart_two_pow_mul (v n : ℕ) : oddPart (2 ^ v * n) = oddPart n := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ', mul_assoc, oddPart_two_mul, ih]

private theorem oddPart_spec_local : ∀ n : ℕ, 1 ≤ n →
    ∃ v : ℕ, 2 ^ v * oddPart n = n ∧ oddPart n % 2 = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hev : n % 2 = 0
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      obtain ⟨v, hv, hodd⟩ := ih k (by omega) (by omega)
      refine ⟨v + 1, ?_, ?_⟩
      · rw [oddPart_two_mul, pow_succ', mul_assoc, hv]
      · rw [oddPart_two_mul]; exact hodd
    · refine ⟨0, ?_, ?_⟩
      · rw [pow_zero, one_mul, oddPart_of_odd (by omega)]
      · rw [oddPart_of_odd (by omega)]; omega

private theorem T10_two_pow_mul_local (v x : ℕ) :
    T10^[v] (2 ^ v * x) = x ∧ ∀ i < v, x ≤ T10^[i] (2 ^ v * x) := by
  induction v with
  | zero => simp
  | succ v ih =>
    have hstep : T10 (2 ^ (v + 1) * x) = 2 ^ v * x := by
      unfold T10
      have hev : (2 ^ (v + 1) * x) % 2 = 0 := by rw [pow_succ', mul_assoc]; omega
      simp only [hev, ↓reduceIte]
      rw [pow_succ', mul_assoc]
      exact Nat.mul_div_cancel_left _ (by decide)
    constructor
    · rw [Function.iterate_succ_apply, hstep]; exact ih.1
    · intro i hi
      cases i with
      | zero =>
        simp only [Function.iterate_zero_apply]
        exact Nat.le_mul_of_pos_left x (Nat.one_le_pow _ _ (by decide))
      | succ i' =>
        rw [Function.iterate_succ_apply, hstep]
        exact ih.2 i' (by omega)

private theorem decOddAccel_step_T10 {x : ℕ} (hx1 : 1 ≤ x) (hx_odd : x % 2 = 1) :
    ∃ v : ℕ, 1 ≤ v ∧ T10^[v] x = decOddAccel x ∧
      ∀ i : ℕ, 1 ≤ i → i < v → decOddAccel x ≤ T10^[i] x := by
  have hy_eq : T10 x = ((x % 10) * x + 1) / 2 := by
    unfold T10; simp [show ¬ x % 2 = 0 by omega]
  have h2y : 2 * T10 x = (x % 10) * x + 1 := by
    rw [hy_eq]
    have hd_odd : (x % 10) % 2 = 1 := by omega
    have hev : ((x % 10) * x + 1) % 2 = 0 := by
      have : ((x % 10) * x) % 2 = 1 := by rw [Nat.mul_mod, hd_odd, hx_odd]
      omega
    omega
  have hy1 : 1 ≤ T10 x := by
    have hd1 : 1 ≤ x % 10 := by omega
    have : 1 ≤ (x % 10) * x := Nat.mul_le_mul hd1 hx1
    omega
  obtain ⟨w, hw, _⟩ := oddPart_spec_local (T10 x) hy1
  have hdec_eq : decOddAccel x = oddPart (T10 x) := by
    unfold decOddAccel
    rw [← h2y, oddPart_two_mul]
  refine ⟨w + 1, by omega, ?_, ?_⟩
  · rw [Function.iterate_succ_apply, ← hw, (T10_two_pow_mul_local w (oddPart (T10 x))).1, hdec_eq]
  · intro i hi1 hiw
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [Function.iterate_succ_apply, ← hw, hdec_eq]
    exact (T10_two_pow_mul_local w (oddPart (T10 x))).2 j (by omega)

private theorem decOddAccel_first_entry_implies_T10 {M a n d : ℕ}
    (ha1 : 1 ≤ a) (haM : a ≤ M) (hn1 : 1 ≤ n) (hn_odd : n % 2 = 1)
    (hd1 : 1 ≤ d) (hd_eq : decOddAccel^[d] n = a)
    (hd_gt : ∀ i < d, M < decOddAccel^[i] n) :
    ∃ t : ℕ, T10^[t] n = a ∧ ∀ j < t, a ≤ T10^[j] n := by
  induction d generalizing n with
  | zero => omega
  | succ d ih =>
    have hn_gtM : M < n := hd_gt 0 (Nat.zero_lt_succ d)
    obtain ⟨v, hv1, hv_eq, hv_mid⟩ := decOddAccel_step_T10 hn1 hn_odd
    cases d with
    | zero =>
      dsimp only [Function.iterate_succ_apply, Function.iterate_zero_apply] at hd_eq
      refine ⟨v, by rw [hv_eq, hd_eq], fun j hj => ?_⟩
      cases j with
      | zero => simp only [Function.iterate_zero_apply]; omega
      | succ j' =>
        rw [← hd_eq]
        exact hv_mid (j' + 1) (by omega) hj
    | succ d' =>
      have hnext_eq : decOddAccel^[d' + 1] (decOddAccel n) = a := by
        rwa [← Function.iterate_succ_apply]
      have hnext_gt : ∀ i < d' + 1, M < decOddAccel^[i] (decOddAccel n) := fun i hi => by
        rw [← Function.iterate_succ_apply]
        exact hd_gt (i + 1) (by omega)
      have hnext_gtM : M < decOddAccel n := hnext_gt 0 (Nat.zero_lt_succ d')
      have hnext_odd : decOddAccel n % 2 = 1 := by
        unfold decOddAccel
        have hd1' : 1 ≤ n % 10 := by omega
        obtain ⟨_, _, hodd⟩ := oddPart_spec_local ((n % 10) * n + 1) (by nlinarith)
        exact hodd
      obtain ⟨t2, ht2_eq, ht2_ge⟩ := ih (by omega) hnext_odd (by omega) hnext_eq hnext_gt
      refine ⟨v + t2, ?_, fun j hj => ?_⟩
      · rw [add_comm, Function.iterate_add_apply, hv_eq, ht2_eq]
      · by_cases hjv : j < v
        · cases j with
          | zero => simp only [Function.iterate_zero_apply]; omega
          | succ j' =>
            exact le_trans (by omega : a ≤ decOddAccel n) (hv_mid (j' + 1) (by omega) hjv)
        · have hj_eq : j = (j - v) + v := by omega
          rw [hj_eq, Function.iterate_add_apply, hv_eq]
          exact ht2_ge (j - v) (by omega)

/-! ## 2. Off-Cycle Type-A Root Selection (`b = 2^v a - 1 ∈ (M, 288 M]`) -/

private theorem two_pow_four_mul_mod5 (k : ℕ) : (2 ^ (4 * k)) % 5 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 4 * (k + 1) = 4 * k + 4 by omega, pow_add, Nat.mul_mod, ih]
    decide

private theorem exists_off_cycle_typeA_root {M a : ℕ}
    (hM : 8 ≤ M) (ha1 : 1 ≤ a) (haM : a ≤ M) (ha2 : a % 2 = 1) (ha5 : a % 5 ≠ 0) :
    ∃ b : ℕ, M < b ∧ b ≤ 288 * M ∧ b % 2 = 1 ∧ b % 5 = 1 ∧
      decOddAccel b = a ∧ (∀ d : ℕ, 1 ≤ d → decOddAccel^[d] b ≠ b) := by
  have hv0_ex : ∃ v0 : ℕ, 1 ≤ v0 ∧ v0 ≤ 4 ∧ (2 ^ v0 * a) % 5 = 2 := by
    have hmod : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases hmod with h | h | h | h
    · exact ⟨1, by omega, by omega, by rw [Nat.mul_mod, h]; decide⟩
    · exact ⟨4, by omega, by omega, by rw [Nat.mul_mod, h]; decide⟩
    · exact ⟨2, by omega, by omega, by rw [Nat.mul_mod, h]; decide⟩
    · exact ⟨3, by omega, by omega, by rw [Nat.mul_mod, h]; decide⟩
  obtain ⟨v0, hv0_lo, hv0_hi, hv0_mod⟩ := hv0_ex
  have hex : ∃ k : ℕ, M < 2 ^ (v0 + 4 * k) * a - 1 := by
    refine ⟨M + 1, ?_⟩
    have hlt : M + 1 < 2 ^ (M + 1) := Nat.lt_two_pow_self
    have hpow : 2 ^ (M + 1) ≤ 2 ^ (v0 + 4 * (M + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
    have hmul : 2 ^ (v0 + 4 * (M + 1)) ≤ 2 ^ (v0 + 4 * (M + 1)) * a := Nat.le_mul_of_pos_right _ ha1
    omega
  classical
  let k : ℕ := Nat.find hex
  have hk_spec : M < 2 ^ (v0 + 4 * k) * a - 1 := Nat.find_spec hex
  let v1 : ℕ := v0 + 4 * k
  let v2 : ℕ := v1 + 4
  let b1 : ℕ := 2 ^ v1 * a - 1
  let b2 : ℕ := 2 ^ v2 * a - 1
  have hb_props : ∀ j : ℕ,
      let v := v0 + 4 * j
      let b := 2 ^ v * a - 1
      b % 2 = 1 ∧ b % 5 = 1 ∧ decOddAccel b = a := by
    intro j v b
    have hpow_ge2 : 2 ≤ 2 ^ v :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    have hpow_even : (2 ^ v * a) % 2 = 0 := by
      have hv_pos : v ≠ 0 := by dsimp only [v]; omega
      have h2m : (2 ^ v) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hv_pos)
      rw [Nat.mul_mod, h2m]; simp
    have hmod5 : (2 ^ v * a) % 5 = 2 := by
      dsimp only [v]
      rw [pow_add, mul_assoc, mul_comm (2 ^ (4 * j)) a, ← mul_assoc, Nat.mul_mod,
        hv0_mod, two_pow_four_mul_mod5 j]
    have hb_ge1 : 1 ≤ 2 ^ v * a := by nlinarith
    have hb2 : b % 2 = 1 := by dsimp only [b]; omega
    have hb5 : b % 5 = 1 := by dsimp only [b]; omega
    have hb10 : b % 10 = 1 := by omega
    have hdec : decOddAccel b = a := by
      unfold decOddAccel
      rw [hb10, one_mul, show b + 1 = 2 ^ v * a by dsimp only [b]; omega,
        oddPart_two_pow_mul, oddPart_of_odd ha2]
    exact ⟨hb2, hb5, hdec⟩
  have hb1_p := hb_props k
  have hb2_p := hb_props (k + 1)
  have hv2_eq : v0 + 4 * (k + 1) = v2 := by dsimp only [v2, v1]; omega
  rw [hv2_eq] at hb2_p
  have hb1_lt_b2 : b1 < b2 := by
    dsimp only [b1, b2, v2]
    have hp1 : 1 ≤ 2 ^ v1 * a := Nat.mul_pos (Nat.pow_pos (by decide)) ha1
    have h16 : 2 ^ (v1 + 4) * a = 16 * (2 ^ v1 * a) := by rw [pow_add]; ring
    rw [h16]; omega
  have hb2_le : b2 ≤ 288 * M := by
    dsimp only [b2, v2]
    have h16 : 2 ^ (v1 + 4) * a = 16 * (2 ^ v1 * a) := by rw [pow_add]; ring
    rw [h16]
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have hv1_le4 : v1 ≤ 4 := by dsimp only [v1]; omega
      have h2v1 : 2 ^ v1 ≤ 16 := le_trans (Nat.pow_le_pow_right (by decide) hv1_le4) (by decide)
      have hprod : 2 ^ v1 * a ≤ 16 * M := Nat.mul_le_mul h2v1 haM
      omega
    · let k' : ℕ := k - 1
      have hmin : ¬ (M < 2 ^ (v0 + 4 * k') * a - 1) := Nat.find_min hex (by dsimp only [k']; omega)
      have hle : 2 ^ (v0 + 4 * k') * a ≤ M + 1 := by omega
      have hv1_eq : 2 ^ v1 = 16 * 2 ^ (v0 + 4 * k') := by
        dsimp only [v1, k']
        rw [show v0 + 4 * k = (v0 + 4 * (k - 1)) + 4 by omega, pow_add]; ring
      have hmul_eq : 16 * (2 ^ v1 * a) = 256 * (2 ^ (v0 + 4 * k') * a) := by rw [hv1_eq]; ring
      omega
  by_cases hcyc1 : ∀ d : ℕ, 1 ≤ d → decOddAccel^[d] b1 ≠ b1
  · exact ⟨b1, hk_spec, le_trans hb1_lt_b2.le hb2_le, hb1_p.1, hb1_p.2.1, hb1_p.2.2, hcyc1⟩
  · push Not at hcyc1
    obtain ⟨d1, hd1, hper1⟩ := hcyc1
    have hcyc2 : ∀ d : ℕ, 1 ≤ d → decOddAccel^[d] b2 ≠ b2 := by
      intro d2 hd2 hper2
      have hmul_iter : ∀ (f : ℕ → ℕ) (x p q : ℕ), f^[p] x = x → f^[p * q] x = x := by
        intro f x p q hpx
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, Function.iterate_add_apply, hpx, ih]
      let P : ℕ := d1 * d2
      have hP1 : 1 ≤ P := Nat.mul_pos hd1 hd2
      have hP_b1 : decOddAccel^[P] b1 = b1 := hmul_iter decOddAccel b1 d1 d2 hper1
      have hP_b2 : decOddAccel^[P] b2 = b2 := by
        rw [show P = d2 * d1 by dsimp only [P]; ring]
        exact hmul_iter decOddAccel b2 d2 d1 hper2
      have h1 : decOddAccel^[P - 1] a = b1 := by
        rw [← hb1_p.2.2, ← Function.iterate_succ_apply, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hP1, hP_b1]
      have h2 : decOddAccel^[P - 1] a = b2 := by
        rw [← hb2_p.2.2, ← Function.iterate_succ_apply, Nat.succ_eq_add_one,
          Nat.sub_add_cancel hP1, hP_b2]
      omega
    exact ⟨b2, lt_trans hk_spec hb1_lt_b2, hb2_le, hb2_p.1, hb2_p.2.1, hb2_p.2.2, hcyc2⟩

/-! ## 3. Native and Mixed Child Arithmetic & Height Reserve Preservation -/

private theorem native_child_props {ty : Bool} {x k : ℕ}
    (hx7 : 7 ≤ x) (hx2 : x % 2 = 1) (hx5 : x % 5 = if ty then 2 else 1) :
    let v : ℕ := (if ty then 4 else 1) + 4 * k
    let z : ℕ := 2 ^ v * x - 1
    z % 2 = 1 ∧ z % 5 = 1 ∧ decOddAccel z = x ∧
    (z : ℝ) ≤ (2 : ℝ) ^ v * (x : ℝ) ∧
    (2 : ℝ) ^ ((v : ℝ) - 1 / 2) * (x : ℝ) ≤ (z : ℝ) := by
  intro v z
  have hv1 : 1 ≤ v := by dsimp only [v]; split_ifs <;> omega
  have hpow_ge2 : 2 ≤ 2 ^ v := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hv1)
  have h2vx_ge : 14 ≤ 2 ^ v * x := by nlinarith
  have hpow_even : (2 ^ v * x) % 2 = 0 := by
    have h2m : (2 ^ v) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    rw [Nat.mul_mod, h2m]; simp
  have hmod5 : (2 ^ v * x) % 5 = 2 := by
    cases ty with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hx5
      dsimp only [v]; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [pow_add, mul_assoc, mul_comm (2 ^ (4 * k)) x, ← mul_assoc, Nat.mul_mod,
        show (2 ^ 1 * x) % 5 = 2 by omega, two_pow_four_mul_mod5 k]
    | true =>
      simp only [↓reduceIte] at hx5
      dsimp only [v]; simp only [↓reduceIte]
      rw [pow_add, mul_assoc, mul_comm (2 ^ (4 * k)) x, ← mul_assoc, Nat.mul_mod,
        show (2 ^ 4 * x) % 5 = 2 by omega, two_pow_four_mul_mod5 k]
  have hz2 : z % 2 = 1 := by dsimp only [z]; omega
  have hz5 : z % 5 = 1 := by dsimp only [z]; omega
  have hz10 : z % 10 = 1 := by omega
  have hdec : decOddAccel z = x := by
    unfold decOddAccel
    rw [hz10, one_mul, show z + 1 = 2 ^ v * x by dsimp only [z]; omega,
      oddPart_two_pow_mul, oddPart_of_odd hx2]
  have hz_cast : (z : ℝ) = (2 : ℝ) ^ v * (x : ℝ) - 1 := by
    dsimp only [z]
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ v * x)]
    push_cast; rfl
  have hz_le : (z : ℝ) ≤ (2 : ℝ) ^ v * (x : ℝ) := by linarith
  have hz_ge : (2 : ℝ) ^ ((v : ℝ) - 1 / 2) * (x : ℝ) ≤ (z : ℝ) := by
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have h2vx_r : (14 : ℝ) ≤ (2 : ℝ) ^ v * (x : ℝ) := by exact_mod_cast h2vx_ge
    have hz_pos : (0 : ℝ) ≤ (z : ℝ) := by positivity
    have hsq : ((2 : ℝ) ^ ((v : ℝ) - 1 / 2) * (x : ℝ)) ^ 2 ≤ (z : ℝ) ^ 2 := by
      have hlhs : ((2 : ℝ) ^ ((v : ℝ) - 1 / 2) * (x : ℝ)) ^ 2 =
          ((2 : ℝ) ^ v * (x : ℝ)) ^ 2 / 2 := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((v : ℝ) - 1 / 2)) 2,
          ← Real.rpow_mul (by norm_num),
          show ((v : ℝ) - 1 / 2) * ((2 : ℕ) : ℝ) = (2 * v : ℕ) - (1 : ℝ) by push_cast; ring,
          Real.rpow_sub (by norm_num), Real.rpow_one, Real.rpow_natCast, mul_pow,
          show (2 : ℝ) ^ (2 * v) = ((2 : ℝ) ^ v) ^ 2 by rw [mul_comm, pow_mul]]
        ring
      rw [hlhs, hz_cast]
      have h13 : (13 / 14 : ℝ) * ((2 : ℝ) ^ v * (x : ℝ)) ≤ (2 : ℝ) ^ v * (x : ℝ) - 1 := by linarith
      have h13sq : ((13 / 14 : ℝ) * ((2 : ℝ) ^ v * (x : ℝ))) ^ 2 ≤ ((2 : ℝ) ^ v * (x : ℝ) - 1) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h13 2
      have hcoef : (1 / 2 : ℝ) ≤ (13 / 14 : ℝ) ^ 2 := by norm_num
      nlinarith [sq_nonneg ((2 : ℝ) ^ v * (x : ℝ))]
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hz_pos hsq
  exact ⟨hz2, hz5, hdec, hz_le, hz_ge⟩

private theorem mixed_child_props {ty : Bool} {x k w : ℕ}
    (hx7 : 7 ≤ x) (hx2 : x % 2 = 1)
    (hw1 : 1 ≤ w)
    (h25 : (2 ^ ((if ty then 3 else 4) + 4 * k) * x - 1) % 25 = 0)
    (h7 : (2 ^ w * ((2 ^ ((if ty then 3 else 4) + 4 * k) * x - 1) / 5) - 1) % 7 = 0) :
    let v : ℕ := (if ty then 3 else 4) + 4 * k
    let y : ℕ := (2 ^ v * x - 1) / 5
    let z : ℕ := (2 ^ w * y - 1) / 7
    y % 2 = 1 ∧ y % 5 = 0 ∧ x < y ∧ decOddAccel y = x ∧
    z % 2 = 1 ∧ z % 5 = 2 ∧ decOddAccel z = y ∧ decOddAccel^[2] z = x ∧
    (z : ℝ) ≤ ((2 : ℝ) ^ (v + w) / 35) * (x : ℝ) ∧
    (2 : ℝ) ^ (((v + w : ℕ) : ℝ) - 11 / 2) * (x : ℝ) ≤ (z : ℝ) := by
  intro v y z
  have hv3 : 3 ≤ v := by dsimp only [v]; split_ifs <;> omega
  have h2v_ge8 : 8 ≤ 2 ^ v := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hv3)
  have h2w_ge2 : 2 ≤ 2 ^ w := le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) hw1)
  have h2vx_ge : 56 ≤ 2 ^ v * x := by nlinarith
  change (2 ^ v * x - 1) % 25 = 0 at h25
  change (2 ^ w * y - 1) % 7 = 0 at h7
  have h5y : 5 * y = 2 ^ v * x - 1 := by dsimp only [y]; omega
  have h2vx_even : (2 ^ v * x) % 2 = 0 := by
    have h2m : (2 ^ v) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    rw [Nat.mul_mod, h2m]; simp
  have hy2 : y % 2 = 1 := by omega
  have hy5 : y % 5 = 0 := by omega
  have hy10 : y % 10 = 5 := by omega
  have hxy : x < y := by
    have h5y1 : 5 * y + 1 = 2 ^ v * x := by omega
    nlinarith
  have hdec_y : decOddAccel y = x := by
    unfold decOddAccel
    rw [hy10, show 5 * y + 1 = 2 ^ v * x by omega, oddPart_two_pow_mul, oddPart_of_odd hx2]
  have h2wy_ge : 16 ≤ 2 ^ w * y := by nlinarith
  have h7z : 7 * z = 2 ^ w * y - 1 := by dsimp only [z]; omega
  have h2wy_even : (2 ^ w * y) % 2 = 0 := by
    have h2m : (2 ^ w) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 (by omega))
    rw [Nat.mul_mod, h2m]; simp
  have hz2 : z % 2 = 1 := by omega
  have hz5 : z % 5 = 2 := by
    have h2wy5 : (2 ^ w * y) % 5 = 0 := by rw [Nat.mul_mod, hy5]; simp
    omega
  have hz10 : z % 10 = 7 := by omega
  have hdec_z : decOddAccel z = y := by
    unfold decOddAccel
    rw [hz10, show 7 * z + 1 = 2 ^ w * y by omega, oddPart_two_pow_mul, oddPart_of_odd hy2]
  have hdec2 : decOddAccel^[2] z = x := by
    rw [Function.iterate_succ_apply, Function.iterate_one, hdec_z, hdec_y]
  have h35z_nat : 35 * z + 2 ^ w + 5 = 2 ^ (v + w) * x := by
    have h1 : 35 * z + 5 = 5 * (2 ^ w * y) := by omega
    have h2 : 5 * (2 ^ w * y) = 2 ^ w * (5 * y) := by ring
    have h3 : 2 ^ w * (5 * y) + 2 ^ w = 2 ^ w * (5 * y + 1) := by ring
    have h4 : 2 ^ w * (5 * y + 1) = 2 ^ w * (2 ^ v * x) := congrArg (2 ^ w * ·) (by omega)
    have h5 : 2 ^ w * (2 ^ v * x) = 2 ^ (v + w) * x := by rw [pow_add]; ring
    omega
  have h35z_r : (35 : ℝ) * (z : ℝ) = (2 : ℝ) ^ (v + w) * (x : ℝ) - (2 : ℝ) ^ w - 5 := by
    have hr : ((35 * z + 2 ^ w + 5 : ℕ) : ℝ) = ((2 ^ (v + w) * x : ℕ) : ℝ) := by
      exact_mod_cast h35z_nat
    push_cast at hr; linarith
  have hz_le : (z : ℝ) ≤ ((2 : ℝ) ^ (v + w) / 35) * (x : ℝ) := by
    have : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
    linarith
  have hz_ge : (2 : ℝ) ^ (((v + w : ℕ) : ℝ) - 11 / 2) * (x : ℝ) ≤ (z : ℝ) := by
    have h2w_le : (2 : ℝ) ^ w ≤ (2 : ℝ) ^ (v + w) * (x : ℝ) / 56 := by
      rw [pow_add]
      have h56 : (56 : ℝ) ≤ (2 : ℝ) ^ v * (x : ℝ) := by exact_mod_cast h2vx_ge
      have h2wp : (0 : ℝ) < (2 : ℝ) ^ w := by positivity
      rw [le_div_iff₀ (by norm_num)]
      nlinarith
    have h5_le : (5 : ℝ) ≤ (5 / 112 : ℝ) * ((2 : ℝ) ^ (v + w) * (x : ℝ)) := by
      have h112 : (112 : ℝ) ≤ (2 : ℝ) ^ (v + w) * (x : ℝ) := by
        have : 112 ≤ 2 ^ (v + w) * x := by rw [pow_add]; nlinarith
        exact_mod_cast this
      linarith
    have h35_lo : (15 / 16 : ℝ) * ((2 : ℝ) ^ (v + w) * (x : ℝ)) ≤ (35 : ℝ) * (z : ℝ) := by
      linarith
    have hz_lo : (15 / 560 : ℝ) * ((2 : ℝ) ^ (v + w) * (x : ℝ)) ≤ (z : ℝ) := by linarith
    have hz_nn : (0 : ℝ) ≤ (z : ℝ) := by positivity
    have hsq : ((2 : ℝ) ^ (((v + w : ℕ) : ℝ) - 11 / 2) * (x : ℝ)) ^ 2 ≤ (z : ℝ) ^ 2 := by
      have hlhs : ((2 : ℝ) ^ (((v + w : ℕ) : ℝ) - 11 / 2) * (x : ℝ)) ^ 2 =
          ((2 : ℝ) ^ (v + w) * (x : ℝ)) ^ 2 / 2048 := by
        rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (((v + w : ℕ) : ℝ) - 11 / 2)) 2,
          ← Real.rpow_mul (by norm_num),
          show (((v + w : ℕ) : ℝ) - 11 / 2) * ((2 : ℕ) : ℝ) = ((2 * (v + w) : ℕ) : ℝ) - (11 : ℝ) by
            push_cast; ring,
          Real.rpow_sub (by norm_num), Real.rpow_natCast,
          show (2 : ℝ) ^ (11 : ℝ) = 2048 by
            rw [show (11 : ℝ) = ((11 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num,
          mul_pow, show (2 : ℝ) ^ (2 * (v + w)) = ((2 : ℝ) ^ (v + w)) ^ 2 by rw [mul_comm, pow_mul]]
        ring
      rw [hlhs]
      have h15sq : ((15 / 560 : ℝ) * ((2 : ℝ) ^ (v + w) * (x : ℝ))) ^ 2 ≤ (z : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hz_lo 2
      have hcoef : (1 / 2048 : ℝ) ≤ (15 / 560 : ℝ) ^ 2 := by norm_num
      nlinarith [sq_nonneg ((2 : ℝ) ^ (v + w) * (x : ℝ))]
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hz_nn hsq
  exact ⟨hy2, hy5, hxy, hdec_y, hz2, hz5, hdec_z, hdec2, hz_le, hz_ge⟩

/-! ## 4. Finite-Tree Induction via Strictly Shrinking Ancestor Set -/

private lemma off_cycle_of_reaches {b x d0 : ℕ}
    (hb_off : ∀ d : ℕ, 1 ≤ d → decOddAccel^[d] b ≠ b)
    (hreach : decOddAccel^[d0] x = b) :
    ∀ d : ℕ, 1 ≤ d → decOddAccel^[d] x ≠ x := by
  intro d hd hxx
  have hcomm : decOddAccel^[d] b = b := by
    rw [← hreach, ← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hxx]
  exact hb_off d hd hcomm

private lemma unique_time_to_root {b n t1 t2 : ℕ}
    (hb_off : ∀ d : ℕ, 1 ≤ d → decOddAccel^[d] b ≠ b)
    (h1 : decOddAccel^[t1] n = b) (h2 : decOddAccel^[t2] n = b) : t1 = t2 := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hdiff : decOddAccel^[t2 - t1] b = b := by
      conv_lhs => rw [← h1]
      rw [← Function.iterate_add_apply, show (t2 - t1) + t1 = t2 by omega, h2]
    exact hb_off (t2 - t1) (by omega) hdiff
  · have hdiff : decOddAccel^[t1 - t2] b = b := by
      conv_lhs => rw [← h2]
      rw [← Function.iterate_add_apply, show (t1 - t2) + t2 = t1 by omega, h1]
    exact hb_off (t1 - t2) (by omega) hdiff

set_option maxHeartbeats 1200000 in
private theorem dec_tree_strong_ind {Q : ℕ} (hQ_pos : 0 < Q) {s : ℝ} (hs : 0 < s)
    (W : Bool → Fin 9 → Fin Q → ℝ) {S : ℝ} (hS : 0 < S)
    (hW_bounds : ∀ (ty : Bool) (h : Fin 9) (r : Fin Q), 0 ≤ W ty h r ∧ W ty h r ≤ S)
    (hW_row : ∀ (ty : Bool) (h : Fin 9) (x : ℕ), x % 2 = 1 → x % 5 = (if ty then 2 else 1) →
      W ty h ⟨x % Q, Nat.mod_lt _ hQ_pos⟩ ≤
        (∑ k ∈ Finset.range 10,
          let v : ℕ := (if ty then 4 else 1) + 4 * k
          ((2 : ℝ) ^ v) ^ (-s) *
            W false ⟨min 8 (h.val + 2 * v - 1), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
              ⟨(2 ^ v * x - 1) % Q, Nat.mod_lt _ hQ_pos⟩) +
        (∑ k ∈ Finset.range 11, ∑ w ∈ Finset.Icc 1 32,
          let v : ℕ := (if ty then 3 else 4) + 4 * k
          if (2 ^ v * x - 1) % 25 = 0 ∧ (2 ^ w * ((2 ^ v * x - 1) / 5) - 1) % 7 = 0 ∧
              11 ≤ h.val + 2 * (v + w) then
            ((2 : ℝ) ^ (v + w) / 35) ^ (-s) *
              W true ⟨min 8 (h.val + 2 * (v + w) - 11), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
                ⟨((2 ^ w * ((2 ^ v * x - 1) / 5) - 1) / 7) % Q, Nat.mod_lt _ hQ_pos⟩
          else 0))
    {b : ℕ} (hb7 : 7 ≤ b) (hb_off : ∀ d : ℕ, 1 ≤ d → decOddAccel^[d] b ≠ b)
    {X : ℝ} (hX_pos : 0 < X) :
    ∀ (N : ℕ) (ty : Bool) (h : Fin 9) (x d0 : ℕ),
      ((@Finset.filter ℕ (fun m => ∃ d : ℕ, 1 ≤ d ∧ decOddAccel^[d] m = x)
          (Classical.decPred _) (Finset.Icc 1 ⌊X⌋₊)).card) ≤ N →
      x % 2 = 1 → x % 5 = (if ty then 2 else 1) →
      (b : ℝ) * (2 : ℝ) ^ ((h.val : ℝ) / 2) ≤ (x : ℝ) →
      (x : ℝ) ≤ X →
      decOddAccel^[d0] x = b →
      ∃ T : Finset ℕ,
        (∀ n ∈ T, 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧
          ∃ d : ℕ, decOddAccel^[d] n = x ∧ ∀ i < d, b ≤ decOddAccel^[i] n) ∧
        (X / (x : ℝ)) ^ s * W ty h ⟨x % Q, Nat.mod_lt _ hQ_pos⟩ ≤ (400 * S) * (T.card : ℝ) := by
  intro N
  induction N with
  | zero =>
    intro ty h x d0 hcard hx2 hx5 hxh hxX hd0
    have hx_ge_b : b ≤ x := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((h.val : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
      have h2 : (b : ℝ) ≤ (x : ℝ) := le_trans (by nlinarith) hxh
      exact_mod_cast h2
    have hx_ge7 : 7 ≤ x := le_trans hb7 hx_ge_b
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hX_div_x : 0 < X / (x : ℝ) := div_pos hX_pos hx_pos
    have hx_off := off_cycle_of_reaches hb_off hd0
    have hno_nat : ∀ k ∈ Finset.range 10,
        let v := (if ty then 4 else 1) + 4 * k
        X < (2 : ℝ) ^ v * (x : ℝ) := by
      intro k _ v
      by_contra hle
      push Not at hle
      obtain ⟨hz2, _, hdec, hz_le, _⟩ := native_child_props (ty := ty) (k := k) hx_ge7 hx2 hx5
      set z := 2 ^ v * x - 1
      have hz1 : 1 ≤ z := by omega
      have hz_fl : z ≤ ⌊X⌋₊ := Nat.le_floor (hz_le.trans hle)
      have hmem : z ∈ @Finset.filter ℕ (fun m => ∃ d : ℕ, 1 ≤ d ∧ decOddAccel^[d] m = x)
          (Classical.decPred _) (Finset.Icc 1 ⌊X⌋₊) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hz1, hz_fl⟩, 1, le_rfl, by simpa using hdec⟩
      have hpos := Finset.card_pos.mpr ⟨z, hmem⟩
      omega
    have hno_mix : ∀ k ∈ Finset.range 11, ∀ w ∈ Finset.Icc 1 32,
        let v := (if ty then 3 else 4) + 4 * k
        (2 ^ v * x - 1) % 25 = 0 →
        (2 ^ w * ((2 ^ v * x - 1) / 5) - 1) % 7 = 0 →
        11 ≤ h.val + 2 * (v + w) →
        X < ((2 : ℝ) ^ (v + w) / 35) * (x : ℝ) := by
      intro k _ w hw v h25 h7 _
      by_contra hle
      push Not at hle
      obtain ⟨_, _, _, _, hz2, _, _, hdec2, hz_le, _⟩ :=
        mixed_child_props (ty := ty) (k := k) (w := w) hx_ge7 hx2 (Finset.mem_Icc.mp hw).1 h25 h7
      set z := (2 ^ w * ((2 ^ v * x - 1) / 5) - 1) / 7
      have hz1 : 1 ≤ z := by omega
      have hz_fl : z ≤ ⌊X⌋₊ := Nat.le_floor (hz_le.trans hle)
      have hmem : z ∈ @Finset.filter ℕ (fun m => ∃ d : ℕ, 1 ≤ d ∧ decOddAccel^[d] m = x)
          (Classical.decPred _) (Finset.Icc 1 ⌊X⌋₊) := by
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hz1, hz_fl⟩, 2, by decide, hdec2⟩
      have hpos := Finset.card_pos.mpr ⟨z, hmem⟩
      omega
    refine ⟨{x}, ?_, ?_⟩
    · intro n hn
      rw [Finset.mem_singleton] at hn; subst hn
      exact ⟨by omega, hxX, hx2, 0, rfl, fun _ hi => by omega⟩
    · rw [Finset.card_singleton, Nat.cast_one, mul_one]
      have hrow := hW_row ty h x hx2 hx5
      have hnat_sum : (∑ k ∈ Finset.range 10,
          let v : ℕ := (if ty then 4 else 1) + 4 * k
          (X / (x : ℝ)) ^ s * (((2 : ℝ) ^ v) ^ (-s) *
            W false ⟨min 8 (h.val + 2 * v - 1), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
              ⟨(2 ^ v * x - 1) % Q, Nat.mod_lt _ hQ_pos⟩)) ≤ 10 * S := by
        calc _ ≤ ∑ _k ∈ Finset.range 10, S := by
              refine Finset.sum_le_sum fun k hk => ?_
              dsimp only
              set v := (if ty then 4 else 1) + 4 * k
              have hlt := hno_nat k hk
              have hlam_pos : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
              have hcomb : (X / (x : ℝ)) ^ s * ((2 : ℝ) ^ v) ^ (-s) = (X / ((2 : ℝ) ^ v * (x : ℝ))) ^ s := by
                rw [Real.rpow_neg hlam_pos.le, ← div_eq_mul_inv,
                  ← Real.div_rpow hX_div_x.le hlam_pos.le, div_div, mul_comm (x : ℝ)]
              rw [← mul_assoc, hcomb]
              have hlt1 : (X / ((2 : ℝ) ^ v * (x : ℝ))) ^ s ≤ 1 := by
                have hq : X / ((2 : ℝ) ^ v * (x : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr hlt.le
                exact Real.rpow_le_one (by positivity) hq hs.le
              have hW := hW_bounds false ⟨min 8 (h.val + 2 * v - 1), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
                ⟨(2 ^ v * x - 1) % Q, Nat.mod_lt _ hQ_pos⟩
              nlinarith
          _ = 10 * S := by simp
      have hmix_sum : (∑ k ∈ Finset.range 11, ∑ w ∈ Finset.Icc 1 32,
          let v : ℕ := (if ty then 3 else 4) + 4 * k
          (X / (x : ℝ)) ^ s *
            (if (2 ^ v * x - 1) % 25 = 0 ∧ (2 ^ w * ((2 ^ v * x - 1) / 5) - 1) % 7 = 0 ∧
                11 ≤ h.val + 2 * (v + w) then
              ((2 : ℝ) ^ (v + w) / 35) ^ (-s) *
                W true ⟨min 8 (h.val + 2 * (v + w) - 11), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
                  ⟨((2 ^ w * ((2 ^ v * x - 1) / 5) - 1) / 7) % Q, Nat.mod_lt _ hQ_pos⟩
            else 0)) ≤ 352 * S := by
        calc _ ≤ ∑ _k ∈ Finset.range 11, ∑ _w ∈ Finset.Icc 1 32, S := by
              refine Finset.sum_le_sum fun k hk => Finset.sum_le_sum fun w hw => ?_
              dsimp only
              set v := (if ty then 3 else 4) + 4 * k
              split_ifs with hcond
              · have hlt := hno_mix k hk w hw hcond.1 hcond.2.1 hcond.2.2
                have hlam_pos : (0 : ℝ) < (2 : ℝ) ^ (v + w) / 35 := by positivity
                have hcomb : (X / (x : ℝ)) ^ s * ((2 : ℝ) ^ (v + w) / 35) ^ (-s) =
                    (X / (((2 : ℝ) ^ (v + w) / 35) * (x : ℝ))) ^ s := by
                  rw [Real.rpow_neg hlam_pos.le, ← div_eq_mul_inv,
                    ← Real.div_rpow hX_div_x.le hlam_pos.le, div_div, mul_comm (x : ℝ)]
                rw [← mul_assoc, hcomb]
                have hlt1 : (X / (((2 : ℝ) ^ (v + w) / 35) * (x : ℝ))) ^ s ≤ 1 := by
                  have hq : X / (((2 : ℝ) ^ (v + w) / 35) * (x : ℝ)) ≤ 1 :=
                    (div_le_one (by positivity)).mpr hlt.le
                  exact Real.rpow_le_one (by positivity) hq hs.le
                have hW := hW_bounds true
                  ⟨min 8 (h.val + 2 * (v + w) - 11), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
                  ⟨((2 ^ w * ((2 ^ v * x - 1) / 5) - 1) / 7) % Q, Nat.mod_lt _ hQ_pos⟩
                nlinarith
              · rw [mul_zero]; exact hS.le
          _ = 352 * S := by simp; ring
      have hmul := mul_le_mul_of_nonneg_left hrow (Real.rpow_pos_of_pos hX_div_x s).le
      rw [mul_add, Finset.mul_sum, Finset.mul_sum] at hmul
      simp only [Finset.mul_sum] at hmul
      linarith
  | succ N ih =>
    intro ty h x d0 hcard hx2 hx5 hxh hxX hd0
    classical
    have hx_ge_b : b ≤ x := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((h.val : ℝ) / 2) := Real.one_le_rpow (by norm_num) (by positivity)
      have h2 : (b : ℝ) ≤ (x : ℝ) := le_trans (by nlinarith) hxh
      exact_mod_cast h2
    have hx_ge7 : 7 ≤ x := le_trans hb7 hx_ge_b
    have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 0 < x)
    have hX_div_x : 0 < X / (x : ℝ) := div_pos hX_pos hx_pos
    have hx_off := off_cycle_of_reaches hb_off hd0
    let avail : ℕ → Finset ℕ := fun u =>
      @Finset.filter ℕ (fun m => ∃ d : ℕ, 1 ≤ d ∧ decOddAccel^[d] m = u)
        (Classical.decPred _) (Finset.Icc 1 ⌊X⌋₊)
    have havail_lt : ∀ z s_step : ℕ, 1 ≤ z → (z : ℝ) ≤ X → 1 ≤ s_step →
        decOddAccel^[s_step] z = x → (avail z).card ≤ N := by
      intro z s_step hz1 hzX hs1 hzx
      have hsub : avail z ⊆ avail x := by
        intro m hm
        simp only [avail, Finset.mem_filter] at hm ⊢
        obtain ⟨hmI, d, hd1, hdm⟩ := hm
        exact ⟨hmI, s_step + d, by omega, by rw [Function.iterate_add_apply, hdm, hzx]⟩
      have hz_in_x : z ∈ avail x := by
        simp only [avail, Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨hz1, Nat.le_floor hzX⟩, s_step, hs1, hzx⟩
      have hz_not_z : z ∉ avail z := by
        intro hmem
        simp only [avail, Finset.mem_filter] at hmem
        obtain ⟨_, d, hd1, hdz⟩ := hmem
        have hz_off : ∀ d' : ℕ, 1 ≤ d' → decOddAccel^[d'] z ≠ z :=
          off_cycle_of_reaches hb_off (by rw [Function.iterate_add_apply, hzx, hd0] :
            decOddAccel^[d0 + s_step] z = b)
        exact hz_off d hd1 hdz
      have hssub : avail z ⊂ avail x :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hz_not_z (heq ▸ hz_in_x)⟩
      have hlt : (avail z).card < (avail x).card := Finset.card_lt_card hssub
      change (avail x).card ≤ N + 1 at hcard
      omega
    have hnat_sub : ∀ k : ℕ,
        let v := (if ty then 4 else 1) + 4 * k
        let z := 2 ^ v * x - 1
        let h' : Fin 9 := ⟨min 8 (h.val + 2 * v - 1), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
        ∃ T : Finset ℕ,
          (if (2 : ℝ) ^ v * (x : ℝ) ≤ X then
            (∀ n ∈ T, 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧
              ∃ d : ℕ, decOddAccel^[d] n = z ∧ ∀ i < d, b ≤ decOddAccel^[i] n) ∧
            (X / (x : ℝ)) ^ s * (((2 : ℝ) ^ v) ^ (-s) * W false h' ⟨z % Q, Nat.mod_lt _ hQ_pos⟩) ≤
              (400 * S) * (T.card : ℝ)
          else T = ∅) := by
      intro k v z h'
      by_cases hadm : (2 : ℝ) ^ v * (x : ℝ) ≤ X
      · obtain ⟨hz2, hz5, hdec, hz_le, hz_ge⟩ := native_child_props (ty := ty) (k := k) hx_ge7 hx2 hx5
        have hz_h' : (b : ℝ) * (2 : ℝ) ^ ((h'.val : ℝ) / 2) ≤ (z : ℝ) := by
          have hexp_le : (h'.val : ℝ) / 2 ≤ (h.val : ℝ) / 2 + ((v : ℝ) - 1 / 2) := by
            have hv1 : 1 ≤ v := by dsimp only [v]; split_ifs <;> omega
            have hle : h'.val ≤ h.val + 2 * v - 1 := Nat.min_le_right _ _
            have hle_r : (h'.val : ℝ) ≤ (h.val : ℝ) + 2 * (v : ℝ) - 1 := by
              have : h'.val + 1 ≤ h.val + 2 * v := by omega
              have hr : ((h'.val + 1 : ℕ) : ℝ) ≤ ((h.val + 2 * v : ℕ) : ℝ) := by exact_mod_cast this
              push_cast at hr; linarith
            linarith
          calc (b : ℝ) * (2 : ℝ) ^ ((h'.val : ℝ) / 2)
              ≤ (b : ℝ) * (2 : ℝ) ^ ((h.val : ℝ) / 2 + ((v : ℝ) - 1 / 2)) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) (by positivity)
            _ = (2 : ℝ) ^ ((v : ℝ) - 1 / 2) * ((b : ℝ) * (2 : ℝ) ^ ((h.val : ℝ) / 2)) := by
                rw [Real.rpow_add (by norm_num)]; ring
            _ ≤ (2 : ℝ) ^ ((v : ℝ) - 1 / 2) * (x : ℝ) :=
                mul_le_mul_of_nonneg_left hxh (by positivity)
            _ ≤ (z : ℝ) := hz_ge
        have hzX : (z : ℝ) ≤ X := hz_le.trans hadm
        have hz_pos_r : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le (by positivity) hz_h'
        have hz1 : 1 ≤ z := by
          have : 0 < z := by exact_mod_cast hz_pos_r
          omega
        have hcard_z : (avail z).card ≤ N :=
          havail_lt z 1 hz1 hzX le_rfl (by simpa using hdec)
        obtain ⟨Tz, hTz_mem, hTz_cnt⟩ :=
          ih false h' z (d0 + 1) hcard_z hz2 hz5 hz_h' hzX
            (by rw [Function.iterate_succ_apply, hdec, hd0])
        refine ⟨Tz, ?_⟩
        rw [if_pos hadm]
        refine ⟨hTz_mem, ?_⟩
        have hz_pos : (0 : ℝ) < (z : ℝ) := hz_pos_r
        have hlam_pos : (0 : ℝ) < (2 : ℝ) ^ v := by positivity
        have hW_nn : 0 ≤ W false h' ⟨z % Q, Nat.mod_lt _ hQ_pos⟩ := (hW_bounds _ _ _).1
        have hpow_le : (X / (x : ℝ)) ^ s * ((2 : ℝ) ^ v) ^ (-s) ≤ (X / (z : ℝ)) ^ s := by
          rw [Real.rpow_neg hlam_pos.le, ← div_eq_mul_inv,
            ← Real.div_rpow hX_div_x.le hlam_pos.le, div_div, mul_comm (x : ℝ)]
          exact Real.rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_left hX_pos.le hz_pos hz_le) hs.le
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hpow_le hW_nn).trans hTz_cnt
      · exact ⟨∅, by rw [if_neg hadm]⟩
    have hmix_sub : ∀ (p : ℕ × ℕ),
        let k := p.1
        let w := p.2
        let v := (if ty then 3 else 4) + 4 * k
        let y := (2 ^ v * x - 1) / 5
        let z := (2 ^ w * y - 1) / 7
        let h' : Fin 9 := ⟨min 8 (h.val + 2 * (v + w) - 11), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
        ∃ T : Finset ℕ,
          (if 1 ≤ w ∧ (2 ^ v * x - 1) % 25 = 0 ∧ (2 ^ w * y - 1) % 7 = 0 ∧
              11 ≤ h.val + 2 * (v + w) ∧ ((2 : ℝ) ^ (v + w) / 35) * (x : ℝ) ≤ X then
            (∀ n ∈ T, 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧
              ∃ d : ℕ, decOddAccel^[d] n = z ∧ ∀ i < d, b ≤ decOddAccel^[i] n) ∧
            (X / (x : ℝ)) ^ s * (((2 : ℝ) ^ (v + w) / 35) ^ (-s) * W true h' ⟨z % Q, Nat.mod_lt _ hQ_pos⟩) ≤
              (400 * S) * (T.card : ℝ)
          else T = ∅) := by
      intro p
      let k := p.1; let w := p.2
      let v := (if ty then 3 else 4) + 4 * k
      let y := (2 ^ v * x - 1) / 5
      let z := (2 ^ w * y - 1) / 7
      let h' : Fin 9 := ⟨min 8 (h.val + 2 * (v + w) - 11), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
      by_cases hadm : 1 ≤ w ∧ (2 ^ v * x - 1) % 25 = 0 ∧ (2 ^ w * y - 1) % 7 = 0 ∧
          11 ≤ h.val + 2 * (v + w) ∧ ((2 : ℝ) ^ (v + w) / 35) * (x : ℝ) ≤ X
      · obtain ⟨hw1, h25, h7, hres, hlamX⟩ := hadm
        obtain ⟨_, _, _, _, hz2, hz5, _, hdec2, hz_le, hz_ge⟩ :=
          mixed_child_props (ty := ty) (k := k) (w := w) hx_ge7 hx2 hw1 h25 h7
        have hz_h' : (b : ℝ) * (2 : ℝ) ^ ((h'.val : ℝ) / 2) ≤ (z : ℝ) := by
          have hexp_le : (h'.val : ℝ) / 2 ≤ (h.val : ℝ) / 2 + (((v + w : ℕ) : ℝ) - 11 / 2) := by
            have hle : h'.val ≤ h.val + 2 * (v + w) - 11 := Nat.min_le_right _ _
            have hle_r : (h'.val : ℝ) ≤ (h.val : ℝ) + 2 * ((v + w : ℕ) : ℝ) - 11 := by
              have : h'.val + 11 ≤ h.val + 2 * (v + w) := by omega
              have hr : (h'.val : ℝ) + 11 ≤ (h.val : ℝ) + 2 * ((v + w : ℕ) : ℝ) := by
                exact_mod_cast this
              linarith
            linarith
          calc (b : ℝ) * (2 : ℝ) ^ ((h'.val : ℝ) / 2)
              ≤ (b : ℝ) * (2 : ℝ) ^ ((h.val : ℝ) / 2 + (((v + w : ℕ) : ℝ) - 11 / 2)) :=
                mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le) (by positivity)
            _ = (2 : ℝ) ^ (((v + w : ℕ) : ℝ) - 11 / 2) * ((b : ℝ) * (2 : ℝ) ^ ((h.val : ℝ) / 2)) := by
                rw [Real.rpow_add (by norm_num)]; ring
            _ ≤ (2 : ℝ) ^ (((v + w : ℕ) : ℝ) - 11 / 2) * (x : ℝ) :=
                mul_le_mul_of_nonneg_left hxh (by positivity)
            _ ≤ (z : ℝ) := hz_ge
        have hzX : (z : ℝ) ≤ X := hz_le.trans hlamX
        have hz_pos_r : (0 : ℝ) < (z : ℝ) := lt_of_lt_of_le (by positivity) hz_h'
        have hz1 : 1 ≤ z := by
          have : 0 < z := by exact_mod_cast hz_pos_r
          omega
        have hcard_z : (avail z).card ≤ N := havail_lt z 2 hz1 hzX (by decide) hdec2
        obtain ⟨Tz, hTz_mem, hTz_cnt⟩ :=
          ih true h' z (d0 + 2) hcard_z hz2 hz5 hz_h' hzX
            (by rw [Function.iterate_add_apply, hdec2, hd0])
        refine ⟨Tz, ?_⟩
        rw [if_pos ⟨hw1, h25, h7, hres, hlamX⟩]
        refine ⟨hTz_mem, ?_⟩
        have hz_pos : (0 : ℝ) < (z : ℝ) := hz_pos_r
        have hlam_pos : (0 : ℝ) < (2 : ℝ) ^ (v + w) / 35 := by positivity
        have hW_nn : 0 ≤ W true h' ⟨z % Q, Nat.mod_lt _ hQ_pos⟩ := (hW_bounds _ _ _).1
        have hpow_le : (X / (x : ℝ)) ^ s * ((2 : ℝ) ^ (v + w) / 35) ^ (-s) ≤ (X / (z : ℝ)) ^ s := by
          rw [Real.rpow_neg hlam_pos.le, ← div_eq_mul_inv,
            ← Real.div_rpow hX_div_x.le hlam_pos.le, div_div, mul_comm (x : ℝ)]
          exact Real.rpow_le_rpow (by positivity)
            (div_le_div_of_nonneg_left hX_pos.le hz_pos hz_le) hs.le
        rw [← mul_assoc]
        exact (mul_le_mul_of_nonneg_right hpow_le hW_nn).trans hTz_cnt
      · exact ⟨∅, by rw [if_neg hadm]⟩
    choose Tnat hTnat using hnat_sub
    choose Tmix hTmix using hmix_sub
    let I_nat : Finset ℕ := Finset.range 10
    let I_mix : Finset (ℕ × ℕ) := Finset.range 11 ×ˢ Finset.Icc 1 32
    let T_all : Finset ℕ := insert x (I_nat.biUnion Tnat ∪ I_mix.biUnion Tmix)
    have hnat_mem_x : ∀ k ∈ I_nat, ∀ n ∈ Tnat k,
        1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧
        ∃ d : ℕ, decOddAccel^[d] n = 2 ^ ((if ty then 4 else 1) + 4 * k) * x - 1 ∧
          decOddAccel^[d + 1] n = x ∧ ∀ i < d + 1, b ≤ decOddAccel^[i] n := by
      intro k _ n hn
      set v := (if ty then 4 else 1) + 4 * k
      have hspec := hTnat k
      by_cases hadm : (2 : ℝ) ^ v * (x : ℝ) ≤ X
      · rw [if_pos hadm] at hspec
        obtain ⟨hn1, hnX, hn2, d, hdn, hdb⟩ := hspec.1 n hn
        obtain ⟨_, _, hdec, _, hge⟩ := native_child_props (ty := ty) (k := k) hx_ge7 hx2 hx5
        have hz_ge_b : b ≤ 2 ^ v * x - 1 := by
          have hv1 : 1 ≤ v := by dsimp only [v]; split_ifs <;> omega
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((v : ℝ) - 1 / 2) :=
            Real.one_le_rpow (by norm_num) (by
              have : (1 : ℝ) ≤ (v : ℝ) := by exact_mod_cast hv1
              linarith)
          have : (b : ℝ) ≤ ((2 ^ v * x - 1 : ℕ) : ℝ) :=
            le_trans (by exact_mod_cast hx_ge_b : (b : ℝ) ≤ (x : ℝ)) (le_trans (by nlinarith) hge)
          exact_mod_cast this
        refine ⟨hn1, hnX, hn2, d, hdn, by rw [Function.iterate_succ_apply', hdn, hdec], fun i hi => ?_⟩
        by_cases hid : i < d
        · exact hdb i hid
        · have : i = d := by omega
          subst this; rw [hdn]; exact hz_ge_b
      · rw [if_neg hadm] at hspec; rw [hspec] at hn; exact absurd hn (Finset.notMem_empty _)
    have hmix_mem_x : ∀ p ∈ I_mix, ∀ n ∈ Tmix p,
        let v := (if ty then 3 else 4) + 4 * p.1
        let y := (2 ^ v * x - 1) / 5
        let z := (2 ^ p.2 * y - 1) / 7
        1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧ y % 10 = 5 ∧ z % 10 = 7 ∧
        ∃ d : ℕ, decOddAccel^[d] n = z ∧ decOddAccel^[d + 1] n = y ∧
          decOddAccel^[d + 2] n = x ∧ ∀ i < d + 2, b ≤ decOddAccel^[i] n := by
      intro p _ n hn
      set v := (if ty then 3 else 4) + 4 * p.1
      set y := (2 ^ v * x - 1) / 5
      set z := (2 ^ p.2 * y - 1) / 7
      have hspec := hTmix p
      by_cases hadm : 1 ≤ p.2 ∧ (2 ^ v * x - 1) % 25 = 0 ∧ (2 ^ p.2 * y - 1) % 7 = 0 ∧
          11 ≤ h.val + 2 * (v + p.2) ∧ ((2 : ℝ) ^ (v + p.2) / 35) * (x : ℝ) ≤ X
      · rw [if_pos hadm] at hspec
        obtain ⟨hn1, hnX, hn2, d, hdn, hdb⟩ := hspec.1 n hn
        obtain ⟨hy2, hy5, hxy, hdec_y, hz2, hz5, hdec_z, hdec2, _, hz_ge⟩ :=
          mixed_child_props (ty := ty) (k := p.1) (w := p.2) hx_ge7 hx2 hadm.1 hadm.2.1 hadm.2.2.1
        have hz_ge_b : b ≤ z := by
          have hexp : (0 : ℝ) ≤ (h.val : ℝ) / 2 + (((v + p.2 : ℕ) : ℝ) - 11 / 2) := by
            have : (11 : ℝ) ≤ (h.val : ℝ) + 2 * ((v + p.2 : ℕ) : ℝ) := by
              have hr := hadm.2.2.2.1
              exact_mod_cast hr
            linarith
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((h.val : ℝ) / 2 + (((v + p.2 : ℕ) : ℝ) - 11 / 2)) :=
            Real.one_le_rpow (by norm_num) hexp
          have h2 : (b : ℝ) ≤ (z : ℝ) := by
            calc (b : ℝ) ≤ (b : ℝ) * (2 : ℝ) ^ ((h.val : ℝ) / 2 + (((v + p.2 : ℕ) : ℝ) - 11 / 2)) := by
                  nlinarith
              _ = (2 : ℝ) ^ (((v + p.2 : ℕ) : ℝ) - 11 / 2) * ((b : ℝ) * (2 : ℝ) ^ ((h.val : ℝ) / 2)) := by
                  rw [Real.rpow_add (by norm_num)]; ring
              _ ≤ (2 : ℝ) ^ (((v + p.2 : ℕ) : ℝ) - 11 / 2) * (x : ℝ) :=
                  mul_le_mul_of_nonneg_left hxh (by positivity)
              _ ≤ (z : ℝ) := hz_ge
          exact_mod_cast h2
        change y % 2 = 1 at hy2
        change y % 5 = 0 at hy5
        change x < y at hxy
        change z % 2 = 1 at hz2
        change z % 5 = 2 at hz5
        have hy10 : y % 10 = 5 := by omega
        have hz10 : z % 10 = 7 := by omega
        have hy_ge_b : b ≤ y := by omega
        refine ⟨hn1, hnX, hn2, hy10, hz10, d, hdn,
          by rw [Function.iterate_succ_apply', hdn, hdec_z],
          by rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hdn, hdec_z, hdec_y],
          fun i hi => ?_⟩
        by_cases hid : i < d
        · exact hdb i hid
        · by_cases hi0 : i = d
          · subst hi0; rw [hdn]; exact hz_ge_b
          · have : i = d + 1 := by omega
            subst this; rw [Function.iterate_succ_apply', hdn, hdec_z]; exact hy_ge_b
      · rw [if_neg hadm] at hspec; rw [hspec] at hn; exact absurd hn (Finset.notMem_empty _)
    have hdisj_nat : Set.PairwiseDisjoint (I_nat : Set ℕ) Tnat := by
      intro k1 hk1 k2 hk2 hne
      change Disjoint (Tnat k1) (Tnat k2)
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      obtain ⟨_, _, _, d1, hdn1, hdx1, _⟩ := hnat_mem_x k1 hk1 n hn1
      obtain ⟨_, _, _, d2, hdn2, hdx2, _⟩ := hnat_mem_x k2 hk2 n hn2
      have ht_eq : d0 + (d1 + 1) = d0 + (d2 + 1) :=
        unique_time_to_root hb_off
          (by rw [Function.iterate_add_apply, hdx1, hd0])
          (by rw [Function.iterate_add_apply, hdx2, hd0])
      have hd_eq : d1 = d2 := by omega
      subst hd_eq
      have hz_eq : 2 ^ ((if ty then 4 else 1) + 4 * k1) * x - 1 =
          2 ^ ((if ty then 4 else 1) + 4 * k2) * x - 1 := by rw [← hdn1, hdn2]
      have hpow_eq : 2 ^ ((if ty then 4 else 1) + 4 * k1) = 2 ^ ((if ty then 4 else 1) + 4 * k2) := by
        have hpos1 : 1 ≤ 2 ^ ((if ty then 4 else 1) + 4 * k1) * x :=
          Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
        have hpos2 : 1 ≤ 2 ^ ((if ty then 4 else 1) + 4 * k2) * x :=
          Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
        have hmul_eq : 2 ^ ((if ty then 4 else 1) + 4 * k1) * x =
            2 ^ ((if ty then 4 else 1) + 4 * k2) * x := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega) hmul_eq
      have hexp_eq := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow_eq
      exact hne (by omega)
    have hdisj_mix : Set.PairwiseDisjoint (I_mix : Set (ℕ × ℕ)) Tmix := by
      intro p1 hp1 p2 hp2 hne
      change Disjoint (Tmix p1) (Tmix p2)
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      obtain ⟨_, _, _, _, _, d1, hdn1, hdy1, hdx1, _⟩ := hmix_mem_x p1 hp1 n hn1
      obtain ⟨_, _, _, _, _, d2, hdn2, hdy2, hdx2, _⟩ := hmix_mem_x p2 hp2 n hn2
      have ht_eq : d0 + (d1 + 2) = d0 + (d2 + 2) :=
        unique_time_to_root hb_off
          (by rw [Function.iterate_add_apply, hdx1, hd0])
          (by rw [Function.iterate_add_apply, hdx2, hd0])
      have hd_eq : d1 = d2 := by omega
      subst hd_eq
      have hy_eq : (2 ^ ((if ty then 3 else 4) + 4 * p1.1) * x - 1) / 5 =
          (2 ^ ((if ty then 3 else 4) + 4 * p2.1) * x - 1) / 5 := by rw [← hdy1, hdy2]
      have hz_eq : (2 ^ p1.2 * ((2 ^ ((if ty then 3 else 4) + 4 * p1.1) * x - 1) / 5) - 1) / 7 =
          (2 ^ p2.2 * ((2 ^ ((if ty then 3 else 4) + 4 * p2.1) * x - 1) / 5) - 1) / 7 := by
        rw [← hdn1, hdn2]
      have hspec1 := hTmix p1
      have hspec2 := hTmix p2
      have h25_1 : (2 ^ ((if ty then 3 else 4) + 4 * p1.1) * x - 1) % 25 = 0 ∧
          (2 ^ p1.2 * ((2 ^ ((if ty then 3 else 4) + 4 * p1.1) * x - 1) / 5) - 1) % 7 = 0 := by
        by_contra hc
        have : ¬ (1 ≤ p1.2 ∧ (2 ^ ((if ty then 3 else 4) + 4 * p1.1) * x - 1) % 25 = 0 ∧
            (2 ^ p1.2 * ((2 ^ ((if ty then 3 else 4) + 4 * p1.1) * x - 1) / 5) - 1) % 7 = 0 ∧
            11 ≤ h.val + 2 * (((if ty then 3 else 4) + 4 * p1.1) + p1.2) ∧
            ((2 : ℝ) ^ (((if ty then 3 else 4) + 4 * p1.1) + p1.2) / 35) * (x : ℝ) ≤ X) := by tauto
        rw [if_neg this] at hspec1; rw [hspec1] at hn1; exact Finset.notMem_empty _ hn1
      have h25_2 : (2 ^ ((if ty then 3 else 4) + 4 * p2.1) * x - 1) % 25 = 0 ∧
          (2 ^ p2.2 * ((2 ^ ((if ty then 3 else 4) + 4 * p2.1) * x - 1) / 5) - 1) % 7 = 0 := by
        by_contra hc
        have : ¬ (1 ≤ p2.2 ∧ (2 ^ ((if ty then 3 else 4) + 4 * p2.1) * x - 1) % 25 = 0 ∧
            (2 ^ p2.2 * ((2 ^ ((if ty then 3 else 4) + 4 * p2.1) * x - 1) / 5) - 1) % 7 = 0 ∧
            11 ≤ h.val + 2 * (((if ty then 3 else 4) + 4 * p2.1) + p2.2) ∧
            ((2 : ℝ) ^ (((if ty then 3 else 4) + 4 * p2.1) + p2.2) / 35) * (x : ℝ) ≤ X) := by tauto
        rw [if_neg this] at hspec2; rw [hspec2] at hn2; exact Finset.notMem_empty _ hn2
      have hv_eq : p1.1 = p2.1 := by
        set v1 := (if ty then 3 else 4) + 4 * p1.1
        set v2 := (if ty then 3 else 4) + 4 * p2.1
        have h1_ge : 1 ≤ 2 ^ v1 * x := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
        have h2_ge : 1 ≤ 2 ^ v2 * x := Nat.mul_pos (Nat.pow_pos (by decide)) (by omega)
        have h5_1 : 5 * ((2 ^ v1 * x - 1) / 5) = 2 ^ v1 * x - 1 := by
          have : (2 ^ v1 * x - 1) % 25 = 0 := h25_1.1
          omega
        have h5_2 : 5 * ((2 ^ v2 * x - 1) / 5) = 2 ^ v2 * x - 1 := by
          have : (2 ^ v2 * x - 1) % 25 = 0 := h25_2.1
          omega
        have hmul_eq : 2 ^ v1 * x = 2 ^ v2 * x := by
          have hy' : (2 ^ v1 * x - 1) / 5 = (2 ^ v2 * x - 1) / 5 := hy_eq
          omega
        have hpow_eq := Nat.eq_of_mul_eq_mul_right (by omega : 0 < x) hmul_eq
        have hexp : v1 = v2 := Nat.pow_right_injective (by decide : 2 ≤ 2) hpow_eq
        dsimp only [v1, v2] at hexp
        split_ifs at hexp <;> omega
      have hw_eq : p1.2 = p2.2 := by
        set v1 := (if ty then 3 else 4) + 4 * p1.1
        set y1 := (2 ^ v1 * x - 1) / 5
        have hv1_ge3 : 3 ≤ v1 := by dsimp only [v1]; split_ifs <;> omega
        have hy1_pos : 0 < y1 := by
          have h8 : 8 ≤ 2 ^ v1 := le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) hv1_ge3)
          have h56 : 56 ≤ 2 ^ v1 * x := by nlinarith
          dsimp only [y1]; omega
        have hz_eq' : (2 ^ p1.2 * y1 - 1) / 7 = (2 ^ p2.2 * y1 - 1) / 7 := by
          have hy_eq' : y1 = (2 ^ ((if ty then 3 else 4) + 4 * p2.1) * x - 1) / 5 := hy_eq
          calc (2 ^ p1.2 * y1 - 1) / 7
              = (2 ^ p2.2 * ((2 ^ ((if ty then 3 else 4) + 4 * p2.1) * x - 1) / 5) - 1) / 7 := hz_eq
            _ = (2 ^ p2.2 * y1 - 1) / 7 := by rw [← hy_eq']
        have h7_1 : (2 ^ p1.2 * y1 - 1) % 7 = 0 := h25_1.2
        have h7_2 : (2 ^ p2.2 * y1 - 1) % 7 = 0 := by
          have hy_eq' : y1 = (2 ^ ((if ty then 3 else 4) + 4 * p2.1) * x - 1) / 5 := hy_eq
          rw [hy_eq']; exact h25_2.2
        have h1 : 1 ≤ 2 ^ p1.2 * y1 := Nat.mul_pos (Nat.pow_pos (by decide)) hy1_pos
        have h2 : 1 ≤ 2 ^ p2.2 * y1 := Nat.mul_pos (Nat.pow_pos (by decide)) hy1_pos
        have hmul_eq : 2 ^ p1.2 * y1 = 2 ^ p2.2 * y1 := by omega
        exact Nat.pow_right_injective (by decide : 2 ≤ 2) (Nat.eq_of_mul_eq_mul_right hy1_pos hmul_eq)
      exact hne (Prod.ext hv_eq hw_eq)
    have hdisj_nm : Disjoint (I_nat.biUnion Tnat) (I_mix.biUnion Tmix) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hn1
      obtain ⟨p, hp, hnp⟩ := Finset.mem_biUnion.mp hn2
      obtain ⟨_, _, _, d1, hdn1, hdx1, _⟩ := hnat_mem_x k hk n hnk
      obtain ⟨_, _, _, hy10, _, d2, _, hdy2, hdx2, _⟩ := hmix_mem_x p hp n hnp
      have ht_eq : d0 + (d1 + 1) = d0 + (d2 + 2) :=
        unique_time_to_root hb_off
          (by rw [Function.iterate_add_apply, hdx1, hd0])
          (by rw [Function.iterate_add_apply, hdx2, hd0])
      have hd_eq : d1 = d2 + 1 := by omega
      have hval_eq : 2 ^ ((if ty then 4 else 1) + 4 * k) * x - 1 =
          (2 ^ ((if ty then 3 else 4) + 4 * p.1) * x - 1) / 5 := by
        rw [← hdn1, hd_eq, hdy2]
      obtain ⟨hz2, hz5, _, _, _⟩ := native_child_props (ty := ty) (k := k) hx_ge7 hx2 hx5
      have hz10 : (2 ^ ((if ty then 4 else 1) + 4 * k) * x - 1) % 10 = 1 := by omega
      omega
    have hx_not_in : x ∉ I_nat.biUnion Tnat ∪ I_mix.biUnion Tmix := by
      intro hmem
      rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨k, hk, hxk⟩ := Finset.mem_biUnion.mp h1
        obtain ⟨_, _, _, d1, _, hdx1, _⟩ := hnat_mem_x k hk x hxk
        exact hx_off (d1 + 1) (by omega) hdx1
      · obtain ⟨p, hp, hxp⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨_, _, _, _, _, d2, _, _, hdx2, _⟩ := hmix_mem_x p hp x hxp
        exact hx_off (d2 + 2) (by omega) hdx2
    have hcard_all : T_all.card = 1 + (∑ k ∈ I_nat, (Tnat k).card) + ∑ p ∈ I_mix, (Tmix p).card := by
      dsimp only [T_all]
      rw [Finset.card_insert_of_notMem hx_not_in, Finset.card_union_of_disjoint hdisj_nm,
        Finset.card_biUnion hdisj_nat, Finset.card_biUnion hdisj_mix]
      omega
    refine ⟨T_all, ?_, ?_⟩
    · intro n hn
      rcases Finset.mem_insert.mp hn with rfl | hmem
      · exact ⟨by omega, hxX, hx2, 0, rfl, fun _ hi => by omega⟩
      · rcases Finset.mem_union.mp hmem with h1 | h2
        · obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp h1
          obtain ⟨hn1, hnX, hn2, d, _, hdx, hdb⟩ := hnat_mem_x k hk n hnk
          exact ⟨hn1, hnX, hn2, d + 1, hdx, hdb⟩
        · obtain ⟨p, hp, hnp⟩ := Finset.mem_biUnion.mp h2
          obtain ⟨hn1, hnX, hn2, _, _, d, _, _, hdx, hdb⟩ := hmix_mem_x p hp n hnp
          exact ⟨hn1, hnX, hn2, d + 2, hdx, hdb⟩
    · have hrow := hW_row ty h x hx2 hx5
      have hmul := mul_le_mul_of_nonneg_left hrow (Real.rpow_pos_of_pos hX_div_x s).le
      rw [mul_add, Finset.mul_sum, Finset.mul_sum] at hmul
      simp only [Finset.mul_sum] at hmul
      have hnat_bound : (∑ k ∈ I_nat,
          let v : ℕ := (if ty then 4 else 1) + 4 * k
          (X / (x : ℝ)) ^ s * (((2 : ℝ) ^ v) ^ (-s) *
            W false ⟨min 8 (h.val + 2 * v - 1), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
              ⟨(2 ^ v * x - 1) % Q, Nat.mod_lt _ hQ_pos⟩)) ≤
          ∑ k ∈ I_nat, (S + (400 * S) * ((Tnat k).card : ℝ)) := by
        refine Finset.sum_le_sum fun k _ => ?_
        dsimp only
        set v := (if ty then 4 else 1) + 4 * k
        have hspec := hTnat k
        by_cases hadm : (2 : ℝ) ^ v * (x : ℝ) ≤ X
        · rw [if_pos hadm] at hspec
          linarith [hspec.2, hS]
        · have hlam_pos : (0 : ℝ) < (2 : ℝ) ^ v := pow_pos (by norm_num) v
          have hcomb : (X / (x : ℝ)) ^ s * ((2 : ℝ) ^ v) ^ (-s) = (X / ((2 : ℝ) ^ v * (x : ℝ))) ^ s := by
            rw [Real.rpow_neg hlam_pos.le, ← div_eq_mul_inv,
              ← Real.div_rpow hX_div_x.le hlam_pos.le, div_div, mul_comm (x : ℝ)]
          rw [← mul_assoc, hcomb]
          have hlt1 : (X / ((2 : ℝ) ^ v * (x : ℝ))) ^ s ≤ 1 :=
            Real.rpow_le_one (div_nonneg hX_pos.le (mul_nonneg hlam_pos.le hx_pos.le))
              ((div_le_one (mul_pos hlam_pos hx_pos)).mpr (le_of_not_ge hadm)) hs.le
          have hW := hW_bounds false ⟨min 8 (h.val + 2 * v - 1), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
            ⟨(2 ^ v * x - 1) % Q, Nat.mod_lt _ hQ_pos⟩
          have hTnn : (0 : ℝ) ≤ (400 * S) * ((Tnat k).card : ℝ) :=
            mul_nonneg (by linarith) (Nat.cast_nonneg _)
          calc (X / ((2 : ℝ) ^ v * (x : ℝ))) ^ s *
                W false ⟨min 8 (h.val + 2 * v - 1), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
                  ⟨(2 ^ v * x - 1) % Q, Nat.mod_lt _ hQ_pos⟩
              ≤ 1 * S := mul_le_mul hlt1 hW.2 hW.1 zero_le_one
            _ ≤ S + (400 * S) * ((Tnat k).card : ℝ) := by linarith
      have hmix_bound : (∑ k ∈ Finset.range 11, ∑ w ∈ Finset.Icc 1 32,
          let v : ℕ := (if ty then 3 else 4) + 4 * k
          (X / (x : ℝ)) ^ s *
            (if (2 ^ v * x - 1) % 25 = 0 ∧ (2 ^ w * ((2 ^ v * x - 1) / 5) - 1) % 7 = 0 ∧
                11 ≤ h.val + 2 * (v + w) then
              ((2 : ℝ) ^ (v + w) / 35) ^ (-s) *
                W true ⟨min 8 (h.val + 2 * (v + w) - 11), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
                  ⟨((2 ^ w * ((2 ^ v * x - 1) / 5) - 1) / 7) % Q, Nat.mod_lt _ hQ_pos⟩
            else 0)) ≤
          ∑ p ∈ I_mix, (S + (400 * S) * ((Tmix p).card : ℝ)) := by
        rw [← Finset.sum_product']
        refine Finset.sum_le_sum fun p hp => ?_
        dsimp only
        set v := (if ty then 3 else 4) + 4 * p.1
        set y := (2 ^ v * x - 1) / 5
        have hw1 : 1 ≤ p.2 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp).2).1
        split_ifs with hcond
        · have hspec := hTmix p
          by_cases hlamX : ((2 : ℝ) ^ (v + p.2) / 35) * (x : ℝ) ≤ X
          · rw [if_pos ⟨hw1, hcond.1, hcond.2.1, hcond.2.2, hlamX⟩] at hspec
            linarith [hspec.2, hS]
          · have hlam_pos : (0 : ℝ) < (2 : ℝ) ^ (v + p.2) / 35 :=
              div_pos (pow_pos (by norm_num) _) (by norm_num)
            have hcomb : (X / (x : ℝ)) ^ s * ((2 : ℝ) ^ (v + p.2) / 35) ^ (-s) =
                (X / (((2 : ℝ) ^ (v + p.2) / 35) * (x : ℝ))) ^ s := by
              rw [Real.rpow_neg hlam_pos.le, ← div_eq_mul_inv,
                ← Real.div_rpow hX_div_x.le hlam_pos.le, div_div, mul_comm (x : ℝ)]
            rw [← mul_assoc, hcomb]
            have hlt1 : (X / (((2 : ℝ) ^ (v + p.2) / 35) * (x : ℝ))) ^ s ≤ 1 :=
              Real.rpow_le_one (div_nonneg hX_pos.le (mul_nonneg hlam_pos.le hx_pos.le))
                ((div_le_one (mul_pos hlam_pos hx_pos)).mpr (le_of_not_ge hlamX)) hs.le
            have hW := hW_bounds true
              ⟨min 8 (h.val + 2 * (v + p.2) - 11), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
              ⟨((2 ^ p.2 * y - 1) / 7) % Q, Nat.mod_lt _ hQ_pos⟩
            have hTnn : (0 : ℝ) ≤ (400 * S) * ((Tmix p).card : ℝ) :=
              mul_nonneg (by linarith) (Nat.cast_nonneg _)
            calc (X / (((2 : ℝ) ^ (v + p.2) / 35) * (x : ℝ))) ^ s *
                  W true ⟨min 8 (h.val + 2 * (v + p.2) - 11), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
                    ⟨((2 ^ p.2 * y - 1) / 7) % Q, Nat.mod_lt _ hQ_pos⟩
                ≤ 1 * S := mul_le_mul hlt1 hW.2 hW.1 zero_le_one
              _ ≤ S + (400 * S) * ((Tmix p).card : ℝ) := by linarith
        · rw [mul_zero]
          exact add_nonneg hS.le (mul_nonneg (by linarith) (Nat.cast_nonneg _))
      have hsum_nat_rw : ∑ k ∈ I_nat, (S + (400 * S) * ((Tnat k).card : ℝ)) =
          10 * S + (400 * S) * ((∑ k ∈ I_nat, (Tnat k).card : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sum]
        have hI : I_nat.card = 10 := by dsimp only [I_nat]; exact Finset.card_range 10
        rw [hI]; push_cast; ring
      have hsum_mix_rw : ∑ p ∈ I_mix, (S + (400 * S) * ((Tmix p).card : ℝ)) =
          352 * S + (400 * S) * ((∑ p ∈ I_mix, (Tmix p).card : ℕ) : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sum]
        have hI : I_mix.card = 352 := by
          dsimp only [I_mix]; rw [Finset.card_product, Finset.card_range, Nat.card_Icc]
        rw [hI]; push_cast; ring
      have hcard_r : (T_all.card : ℝ) =
          1 + ((∑ k ∈ I_nat, (Tnat k).card : ℕ) : ℝ) + ((∑ p ∈ I_mix, (Tmix p).card : ℕ) : ℝ) := by
        rw [hcard_all]; push_cast; ring
      rw [hcard_r]
      linarith

/-! ## 5. Main Theorem: Decimal Finite-Row-to-All-Scale-Count & Theorem 11(iii) -/

/-- Theorem 11(iii) (U4) general decimal height-reserve finite-row-to-all-scale-first-odd-entry induction (`35 ∣ Q`, `9` reserves `h ∈ Fin 9`, `2` types `1, 7 mod 10`, native and mixed edges): proves the stronger manuscript first-odd-entry count into `[1, M]` at any odd `a ≤ M` (`5 ∤ a`, `M ≥ 8`, `X ≥ 288 M`) specializing to `c_0 = 1/80000` at `(s = 1247/2500, w_0 ≥ 88520681, S ≤ 10^9)`, and composes directly with `decimal_reserve_finite_attractor_iff` to yield the complete Theorem 11(iii) finite-attractor equivalence from atomic finite decimal row inequalities. -/
theorem decimal_tree_count_from_row_inequalities
    {Q : ℕ} (hQ : 35 ∣ Q) (hQ_pos : 0 < Q) {s : ℝ} (hs : 0 < s)
    (W : Bool → Fin 9 → Fin Q → ℝ) {w0 S : ℝ} (hw0 : 0 < w0) (hS : 0 < S)
    (hW_bounds : ∀ (ty : Bool) (h : Fin 9) (r : Fin Q), 0 ≤ W ty h r ∧ W ty h r ≤ S)
    (hW_h0 : ∀ (r : Fin Q), r.val % 5 = 1 → w0 ≤ W false (0 : Fin 9) r)
    (hW_row : ∀ (ty : Bool) (h : Fin 9) (x : ℕ), x % 2 = 1 → x % 5 = (if ty then 2 else 1) →
      W ty h ⟨x % Q, Nat.mod_lt _ hQ_pos⟩ ≤
        (∑ k ∈ Finset.range 10,
          let v : ℕ := (if ty then 4 else 1) + 4 * k
          ((2 : ℝ) ^ v) ^ (-s) *
            W false ⟨min 8 (h.val + 2 * v - 1), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
              ⟨(2 ^ v * x - 1) % Q, Nat.mod_lt _ hQ_pos⟩) +
        (∑ k ∈ Finset.range 11, ∑ w ∈ Finset.Icc 1 32,
          let v : ℕ := (if ty then 3 else 4) + 4 * k
          if (2 ^ v * x - 1) % 25 = 0 ∧ (2 ^ w * ((2 ^ v * x - 1) / 5) - 1) % 7 = 0 ∧
              11 ≤ h.val + 2 * (v + w) then
            ((2 : ℝ) ^ (v + w) / 35) ^ (-s) *
              W true ⟨min 8 (h.val + 2 * (v + w) - 11), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩
                ⟨((2 ^ w * ((2 ^ v * x - 1) / 5) - 1) / 7) % Q, Nat.mod_lt _ hQ_pos⟩
          else 0)) :
    (∀ (M a : ℕ) (X : ℝ), 8 ≤ M → 1 ≤ a → a ≤ M → a % 2 = 1 → a % 5 ≠ 0 → 288 * (M : ℝ) ≤ X →
      ∃ T : Finset ℕ,
        (∀ n ∈ T, 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧
          (∃ d : ℕ, 1 ≤ d ∧ decOddAccel^[d] n = a ∧ ∀ i < d, M < decOddAccel^[i] n) ∧
          (∃ t : ℕ, T10^[t] n = a ∧ ∀ j < t, a ≤ T10^[j] n)) ∧
        (w0 / (400 * S * (288 : ℝ) ^ s)) * (X / (M : ℝ)) ^ s ≤ (T.card : ℝ) ∧
        (s = (1247 : ℝ) / 2500 → (88520681 : ℝ) ≤ w0 → S ≤ (10 ^ 9 : ℝ) →
          ((1 : ℝ) / 80000) * (X / (M : ℝ)) ^ s ≤ (T.card : ℝ))) ∧
    ((∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → orbitMin T10 n ≤ B) ↔
      ∃ (B : ℕ) (C : ℝ), ∀ X0 : ℕ, ∃ X : ℕ, X0 ≤ X ∧ 1 ≤ X ∧
        (X : ℝ) ^ (-s) * ∑ n ∈ Finset.Icc 1 X, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s ≤ C) := by
  have h5_dvd_Q : 5 ∣ Q := dvd_trans (by decide : 5 ∣ 35) hQ
  have hpart1 : ∀ (M a : ℕ) (X : ℝ), 8 ≤ M → 1 ≤ a → a ≤ M → a % 2 = 1 → a % 5 ≠ 0 →
      288 * (M : ℝ) ≤ X →
      ∃ T : Finset ℕ,
        (∀ n ∈ T, 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧
          (∃ d : ℕ, 1 ≤ d ∧ decOddAccel^[d] n = a ∧ ∀ i < d, M < decOddAccel^[i] n) ∧
          (∃ t : ℕ, T10^[t] n = a ∧ ∀ j < t, a ≤ T10^[j] n)) ∧
        (w0 / (400 * S * (288 : ℝ) ^ s)) * (X / (M : ℝ)) ^ s ≤ (T.card : ℝ) ∧
        (s = (1247 : ℝ) / 2500 → (88520681 : ℝ) ≤ w0 → S ≤ (10 ^ 9 : ℝ) →
          ((1 : ℝ) / 80000) * (X / (M : ℝ)) ^ s ≤ (T.card : ℝ)) := by
    intro M a X hM ha1 haM ha2 ha5 h288
    obtain ⟨b, hbM, hb288, hb2, hb5, hb_dec, hb_off⟩ :=
      exists_off_cycle_typeA_root hM ha1 haM ha2 ha5
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hX_pos : (0 : ℝ) < X := by linarith
    have hbX : (b : ℝ) ≤ X := le_trans (by exact_mod_cast hb288) h288
    obtain ⟨T, hT_mem, hT_cnt⟩ :=
      dec_tree_strong_ind hQ_pos hs W hS hW_bounds hW_row (by omega : 7 ≤ b) hb_off hX_pos
        ((@Finset.filter ℕ (fun m => ∃ d : ℕ, 1 ≤ d ∧ decOddAccel^[d] m = b)
          (Classical.decPred _) (Finset.Icc 1 ⌊X⌋₊)).card)
        false (0 : Fin 9) b 0 le_rfl hb2 (by simpa using hb5) (by simp) hbX rfl
    have hmod5 : (b % Q) % 5 = 1 := by rw [Nat.mod_mod_of_dvd b h5_dvd_Q, hb5]
    have hw0_le : w0 ≤ W false (0 : Fin 9) ⟨b % Q, Nat.mod_lt _ hQ_pos⟩ := hW_h0 _ hmod5
    have hcard_ge : (w0 / (400 * S * (288 : ℝ) ^ s)) * (X / (M : ℝ)) ^ s ≤ (T.card : ℝ) := by
      have hXb_ge : (X / (288 * (M : ℝ))) ^ s ≤ (X / (b : ℝ)) ^ s :=
        Real.rpow_le_rpow (by positivity)
          (div_le_div_of_nonneg_left hX_pos.le hb_pos (by exact_mod_cast hb288)) hs.le
      have hsplit : (X / (288 * (M : ℝ))) ^ s = (X / (M : ℝ)) ^ s / (288 : ℝ) ^ s := by
        rw [show X / (288 * (M : ℝ)) = (X / (M : ℝ)) / 288 by ring,
          Real.div_rpow (by positivity) (by norm_num)]
      have h1 : (X / (M : ℝ)) ^ s / (288 : ℝ) ^ s * w0 ≤ (400 * S) * (T.card : ℝ) := by
        calc (X / (M : ℝ)) ^ s / (288 : ℝ) ^ s * w0
            = (X / (288 * (M : ℝ))) ^ s * w0 := by rw [hsplit]
          _ ≤ (X / (b : ℝ)) ^ s * w0 := mul_le_mul_of_nonneg_right hXb_ge hw0.le
          _ ≤ (X / (b : ℝ)) ^ s * W false (0 : Fin 9) ⟨b % Q, Nat.mod_lt _ hQ_pos⟩ :=
              mul_le_mul_of_nonneg_left hw0_le (by positivity)
          _ ≤ (400 * S) * (T.card : ℝ) := hT_cnt
      have h400S_pos : 0 < 400 * S := by positivity
      have h288s_pos : 0 < (288 : ℝ) ^ s := Real.rpow_pos_of_pos (by norm_num) s
      calc (w0 / (400 * S * (288 : ℝ) ^ s)) * (X / (M : ℝ)) ^ s
          = ((X / (M : ℝ)) ^ s / (288 : ℝ) ^ s * w0) / (400 * S) := by
            field_simp [h400S_pos.ne', h288s_pos.ne']
        _ ≤ ((400 * S) * (T.card : ℝ)) / (400 * S) :=
            div_le_div_of_nonneg_right h1 h400S_pos.le
        _ = (T.card : ℝ) := mul_div_cancel_left₀ _ h400S_pos.ne'
    refine ⟨T, fun n hn => ?_, hcard_ge, fun hs_eq hw0_c hS_c => ?_⟩
    · obtain ⟨hn1, hnX, hn2, d, hdn, hdb⟩ := hT_mem n hn
      have hfirst : 1 ≤ d + 1 ∧ decOddAccel^[d + 1] n = a ∧ ∀ i < d + 1, M < decOddAccel^[i] n := by
        refine ⟨by omega, by rw [Function.iterate_succ_apply', hdn, hb_dec], fun i hi => ?_⟩
        by_cases hid : i < d
        · exact lt_of_lt_of_le hbM (hdb i hid)
        · have : i = d := by omega
          subst this; rw [hdn]; exact hbM
      have hT10_reach := decOddAccel_first_entry_implies_T10 ha1 haM hn1 hn2
        hfirst.1 hfirst.2.1 hfirst.2.2
      exact ⟨hn1, hnX, hn2, ⟨d + 1, hfirst⟩, hT10_reach⟩
    · have h288_lt17 : (288 : ℝ) ^ s < 17 := by
        rw [hs_eq]
        have h1 : (288 : ℝ) ^ ((1247 : ℝ) / 2500) ≤ (288 : ℝ) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        have h2 : (288 : ℝ) ^ ((1 : ℝ) / 2) < 17 := by
          have hsq : ((288 : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 < (17 : ℝ) ^ 2 := by
            rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num),
              show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
            norm_num
          exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) hsq
        exact lt_of_le_of_lt h1 h2
      have hcoef : (1 : ℝ) / 80000 ≤ w0 / (400 * S * (288 : ℝ) ^ s) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]
        have h1 : 400 * S * (288 : ℝ) ^ s ≤ 400 * (10 ^ 9 : ℝ) * 17 := by
          have h288_nn : (0 : ℝ) ≤ (288 : ℝ) ^ s := by positivity
          nlinarith
        linarith
      exact (mul_le_mul_of_nonneg_right hcoef (by positivity)).trans hcard_ge
  refine ⟨hpart1, ?_⟩
  have hc0_pos : 0 < w0 / (400 * S * (288 : ℝ) ^ s) := by positivity
  have hDecTree : ∀ (M a : ℕ) (X : ℝ), 8 ≤ M → 1 ≤ a → a ≤ M → a % 2 = 1 → a % 5 ≠ 0 →
      (288 * (M : ℝ)) ≤ X →
      ∃ T : Finset ℕ,
        (∀ n ∈ T, 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧
          ∃ t : ℕ, T10^[t] n = a ∧ ∀ i < t, a ≤ T10^[i] n) ∧
        (w0 / (400 * S * (288 : ℝ) ^ s)) * (X / (M : ℝ)) ^ s ≤ (T.card : ℝ) := by
    intro M a X hM ha1 haM ha2 ha5 h288
    obtain ⟨T, hTm, hTc, _⟩ := hpart1 M a X hM ha1 haM ha2 ha5 h288
    exact ⟨T, fun n hn => let ⟨h1, h2, h3, _, h5⟩ := hTm n hn; ⟨h1, h2, h3, h5⟩, hTc⟩
  exact (decimal_reserve_finite_attractor_iff hs hc0_pos hDecTree).2.2

end CollatzBarriers

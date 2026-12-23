/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers.Defs
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Sparse-Edit Escape Countermodels, Finite-Edit Invariance, & Decimal Peak Obstruction

This module formalizes the explicit countermodels and structural invariance theorems of Paper 4
(*Uniform First-Landing Transport, Quantitative Band Transfer, and Structural Obstructions
Beyond Two Windows*, Theorem 8, Lemmas 9–10, and Theorem 11), together with companion decimal
peak-obstruction identities (`climb-partners/peak-obstruction.md`):

1. **Explicit Sparse-Edit Escape Spine (Theorem 8):**
   For any `t_0 ≥ 2`, define `t_{j+1} = ⌊3 t_j / 2⌋` and `s_j = 1680 · t_j + 1365`.
   - Every `s_j` is an odd multiple of `105`, with `s_j ≡ 5 (mod 16)` and `s_j ≡ 5 (mod 20)`;
   - Strict geometric growth `(6 / 5) s_j ≤ s_{j+1}` and sub-Collatz growth `2 s_{j+1} ≤ 3 s_j + 1`;
   - **Zero odd predecessors under BOTH original shortcut maps (`no_odd_predecessor_mul_105`):**
     - Classical Collatz `T_3(n) = (3n + 1)/2` (odd `n`) NEVER outputs a multiple of `3` (hence never `105`);
     - Decimal Ouroboros `T_10(n) = ((n % 10) n + 1)/2` (odd `n`) NEVER outputs a multiple of `105`!
     Thus in BOTH maps, an orbit first reaching `{s_j}` can ONLY enter by halving (`{2^e s_j}`),
     affecting at most `O((1 + log X)^2)` starts through `X` and leaving every fixed-height
     limiting minimum probability unchanged!
   - **Original maps strictly contract at every `s_j` (`spine_original_maps_contract`):**
     `T_3^[2](s_j) = (3 s_j + 1)/4 < s_j` and `T_10^[4](s_j) = (15 s_j + 5)/16 < s_j`, whereas
     the edited map sending `s_j ↦ s_{j+1}` escapes strictly to infinity (`s_0 < s_1 < s_2 < ...`)!
   - **Exponent-1 comparison map (`exponent_one_tail_sum_le_six`):**
     For `X ≥ 0`, `Y ≥ 1` and the first `s_i > Y`, `s_{j+1} ≥ (6 / 5) s_j` gives `∑_{k < N} X / s_{i+k} ≤ 6 X / Y`,
     so the comparison map sending evens to `n/2`, `s_j ↦ s_{j+1}`, and all other odds to `1` obeys
     `E(X, Y) ≤ 6 X / Y` while `s_0` escapes.
2. **Finite-Edit Invariance (`finite_edit_preserves_high_minima`):**
   If two deterministic maps `f, g : ℕ → ℕ` agree on all `x > D`, then for EVERY start `n` and
   EVERY threshold `Y ≥ D`:
   `(∀ k, Y < f^[k] n) ↔ (∀ k, Y < g^[k] n)` (and when this holds, `f^[k] n = g^[k] n` for all `k`!).
3. **Decimal Peak-Obstruction Identities (`decimal_53_pair_homogenization`, `peak_obstruction_ratio_ne_three_twentyfifths`):**
   - Consecutive odd `(5, 3)` pair map `T_10^[2](x) = (15x + 5)/4` homogenizes
     `x + 5/11 ↦ (15/4)(x + 5/11)` for every `x = 5(4h - 1)/11` (`11 ∣ 4h - 1`, `h ≥ 1`, `x % 20 = 5`).
   - Formal post-peak non-vanishing obstruction: `25 · a ≠ 3 · 15^s` (i.e., `a / 15^s ≠ 3 / 25`)
     for EVERY `s ≥ 1` and EVERY `a < 4^s`!
4. **Classical `7/8` Inverse-Tree Reserve Bracket (`classical_reserve_gamma_bracket`, Theorem 11):**
   - Exact 8th-power pure-kernel verification of `1/2261 < γ / 5^{7/8} < 1/2260` and `ε < γ / 5^{7/8}`
     for `γ = 8738873 / 4831838208`, `ε = 1557 / 7516192768`, cap-24 ceiling `135/139 < 1`, and
     unrestricted gap `0 < 1 - 1/(48 k 3^k)`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace CollatzBarriers

/-! ## 1. Explicit Sparse-Edit Escape Spine (`s_j = 1680 · t_j + 1365`) -/

theorem spineT_ge_two {t0 : ℕ} (ht : 2 ≤ t0) (j : ℕ) : 2 ≤ spineT t0 j := by
  induction j with
  | zero => exact ht
  | succ j ih => unfold spineT; omega

/-- For `t_0 ≥ 2`, every spine element `s_j` is an odd multiple of `105` (`105 ∣ s_j`, `s_j ≡ 5 mod 16, 20`),
strictly increases with geometric ratio `s_{j+1} ≥ (6 / 5) s_j`, and satisfies `2 s_{j+1} ≤ 3 s_j + 1`. -/
theorem spineS_properties {t0 : ℕ} (ht : 2 ≤ t0) (j : ℕ) :
    105 ∣ spineS t0 j ∧
    spineS t0 j % 2 = 1 ∧
    spineS t0 j % 16 = 5 ∧
    spineS t0 j % 20 = 5 ∧
    spineS t0 j < spineS t0 (j + 1) ∧
    6 * spineS t0 j ≤ 5 * spineS t0 (j + 1) ∧
    2 * spineS t0 (j + 1) ≤ 3 * spineS t0 j + 1 := by
  have hge := spineT_ge_two ht j
  have hstep : spineT t0 (j + 1) = (3 * spineT t0 j) / 2 := rfl
  have hs0 : spineS t0 j = 1680 * spineT t0 j + 1365 := rfl
  have hs1 : spineS t0 (j + 1) = 1680 * spineT t0 (j + 1) + 1365 := rfl
  rw [hs0, hs1, hstep]
  refine ⟨⟨16 * spineT t0 j + 13, by ring⟩, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- **Zero Odd Predecessors of Multiples of `105` Under BOTH Classical `T_3` and Decimal `T_10`:**
1. For EVERY odd `n`, `3 ∤ T_3(n)` (hence `105 ∤ T_3(n)`).
2. For EVERY odd `n`, `105 ∤ T_10(n)` (digits `1, 5, 9` avoid `5 ∣ T_10(n)`; digit `3` avoids `3 ∣ T_10(n)`;
   digit `7` avoids `7 ∣ T_10(n)`!).
Consequently, in BOTH maps, an orbit first reaching any spine point `s_j` (`105 ∣ s_j`) can ONLY
have arrived by halving (`2^e s_j`)! -/
theorem no_odd_predecessor_mul_105 (n : ℕ) (hodd : n % 2 = 1) :
    ¬ (3 ∣ T3 n) ∧ ¬ (105 ∣ T3 n) ∧ ¬ (105 ∣ T10 n) := by
  have hT3 : T3 n = (3 * n + 1) / 2 := by unfold T3; simp [show n % 2 ≠ 0 by omega]
  have hT10 : T10 n = ((n % 10) * n + 1) / 2 := by unfold T10; simp [show n % 2 ≠ 0 by omega]
  have h3_ndvd : ¬ (3 ∣ T3 n) := by
    rw [hT3]; intro ⟨k, hk⟩; omega
  have h105_T3 : ¬ (105 ∣ T3 n) := fun h => h3_ndvd (dvd_trans (by decide : 3 ∣ 105) h)
  have h105_T10 : ¬ (105 ∣ T10 n) := by
    rw [hT10]
    intro ⟨k, hk⟩
    have hm10 : n % 10 = 1 ∨ n % 10 = 3 ∨ n % 10 = 5 ∨ n % 10 = 7 ∨ n % 10 = 9 := by omega
    rcases hm10 with h1 | h3 | h5 | h7 | h9
    · rw [h1] at hk; omega
    · rw [h3] at hk; omega
    · rw [h5] at hk; omega
    · rw [h7] at hk; omega
    · rw [h9] at hk; omega
  exact ⟨h3_ndvd, h105_T3, h105_T10⟩

/-- **Original Maps Strictly Contract at Every Spine Point `s_j`:**
- Classical `T_3^[2](s_j) = (3 s_j + 1) / 4 < s_j`;
- Decimal `T_10^[4](s_j) = (15 s_j + 5) / 16 < s_j`.
Meanwhile, the edited map sending `s_j ↦ s_{j+1}` escapes strictly to infinity! -/
theorem spine_original_maps_contract {t0 : ℕ} (ht : 2 ≤ t0) (j : ℕ) :
    T3^[2] (spineS t0 j) = (3 * spineS t0 j + 1) / 4 ∧
    T3^[2] (spineS t0 j) < spineS t0 j ∧
    T10^[4] (spineS t0 j) = (15 * spineS t0 j + 5) / 16 ∧
    T10^[4] (spineS t0 j) < spineS t0 j := by
  have hge := spineT_ge_two ht j
  set s := spineS t0 j
  have hs_def : s = 1680 * spineT t0 j + 1365 := rfl
  have h3_1 : T3 s = (3 * s + 1) / 2 := by unfold T3; simp [show s % 2 ≠ 0 by omega]
  have h3_2 : T3 ((3 * s + 1) / 2) = (3 * s + 1) / 4 := by
    unfold T3; simp [show ((3 * s + 1) / 2) % 2 = 0 by omega]; omega
  have h10_1 : T10 s = (5 * s + 1) / 2 := by
    unfold T10; simp [show s % 2 ≠ 0 by omega, show s % 10 = 5 by omega]
  have h10_2 : T10 ((5 * s + 1) / 2) = (15 * s + 5) / 4 := by
    unfold T10
    have ho : ((5 * s + 1) / 2) % 2 ≠ 0 := by omega
    have hm : ((5 * s + 1) / 2) % 10 = 3 := by omega
    simp [ho, hm]; omega
  have h10_3 : T10 ((15 * s + 5) / 4) = (15 * s + 5) / 8 := by
    unfold T10; simp [show ((15 * s + 5) / 4) % 2 = 0 by omega]; omega
  have h10_4 : T10 ((15 * s + 5) / 8) = (15 * s + 5) / 16 := by
    unfold T10; simp [show ((15 * s + 5) / 8) % 2 = 0 by omega]; omega
  have ht3 : T3^[2] s = (3 * s + 1) / 4 := by change T3 (T3 s) = _; rw [h3_1, h3_2]
  have ht10 : T10^[4] s = (15 * s + 5) / 16 := by
    change T10 (T10 (T10 (T10 s))) = _; rw [h10_1, h10_2, h10_3, h10_4]
  exact ⟨ht3, by rw [ht3]; omega, ht10, by rw [ht10]; omega⟩

/-- **Exponent-1 Geometric Tail Sum (`E(X, Y) ≤ 6 X / Y` Bound):**
Because `s (k + 1) ≥ (6 / 5) * s k` and `s 0 > Y`, summing `X / s k` over `k < N` (`Finset.range N`)
is bounded by `(X / Y) · ∑_{k < N} (5/6)^k ≤ 6 X / Y`. Applied to the escaping spine
(`comparison_map_escaping_tail_le_six`), this yields an exponent-1 upper tail bound
`E(X, Y) ≤ 6 X / Y` coexisting with an escaping orbit (`s_0 < s_1 < ... → ∞`). -/
theorem exponent_one_tail_sum_le_six {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 < Y)
    (s : ℕ → ℝ) (hs0 : Y < s 0) (hgrow : ∀ k : ℕ, (6 / 5 : ℝ) * s k ≤ s (k + 1)) (N : ℕ) :
    ∑ k ∈ Finset.range N, X / s k ≤ 6 * X / Y := by
  have hs_ge : ∀ k : ℕ, (6 / 5 : ℝ) ^ k * Y ≤ s k := by
    intro k
    induction k with
    | zero => simpa using hs0.le
    | succ k ih =>
        calc (6 / 5 : ℝ) ^ (k + 1) * Y = (6 / 5 : ℝ) * ((6 / 5 : ℝ) ^ k * Y) := by
              rw [pow_succ']; ring
          _ ≤ (6 / 5 : ℝ) * s k := mul_le_mul_of_nonneg_left ih (by norm_num)
          _ ≤ s (k + 1) := hgrow k
  have hterm : ∑ k ∈ Finset.range N, X / s k ≤
      (X / Y) * ∑ k ∈ Finset.range N, (5 / 6 : ℝ) ^ k := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro k _
    have hpow_pos : 0 < (6 / 5 : ℝ) ^ k * Y := by positivity
    have hsk_pos : 0 < s k := lt_of_lt_of_le hpow_pos (hs_ge k)
    have hstep1 : X / s k ≤ X / ((6 / 5 : ℝ) ^ k * Y) :=
      div_le_div_of_nonneg_left hX hpow_pos (hs_ge k)
    have hstep2 : X / ((6 / 5 : ℝ) ^ k * Y) = (X / Y) * (5 / 6 : ℝ) ^ k := by
      have hinv : ((6 / 5 : ℝ) ^ k)⁻¹ = (5 / 6 : ℝ) ^ k := by
        rw [← inv_pow]; norm_num
      calc X / ((6 / 5 : ℝ) ^ k * Y) = (X / Y) * ((6 / 5 : ℝ) ^ k)⁻¹ := by
            field_simp [hY.ne', (show (6 / 5 : ℝ) ^ k ≠ 0 by positivity)]
        _ = (X / Y) * (5 / 6 : ℝ) ^ k := by rw [hinv]
    exact hstep1.trans_eq hstep2
  have hgeom : ∑ k ∈ Finset.range N, (5 / 6 : ℝ) ^ k ≤ 6 := by
    have hind : ∀ n : ℕ, (1 / 6 : ℝ) * ∑ k ∈ Finset.range n, (5 / 6 : ℝ) ^ k = 1 - (5 / 6 : ℝ) ^ n := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
          rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
    have hN := hind N
    have hpow_nn : 0 ≤ (5 / 6 : ℝ) ^ N := by positivity
    linarith only [hN, hpow_nn]
  have hbound : (X / Y) * ∑ k ∈ Finset.range N, (5 / 6 : ℝ) ^ k ≤ (X / Y) * 6 :=
    mul_le_mul_of_nonneg_left hgeom (div_nonneg hX hY.le)
  exact hterm.trans (hbound.trans_eq (by ring))

/-! ## 2. Finite-Edit Invariance (`minimum-tails.md`) -/

/-- **Finite-Edit High-Minimum Invariance (`minimum-tails.md`, lines 211–218):**
If two maps `f, g : ℕ → ℕ` agree on all inputs `> D`, then for EVERY start `n` and EVERY
threshold `Y ≥ D`, the orbit of `f` stays strictly above `Y` if and only if the orbit of `g`
stays strictly above `Y` (and when either holds, `f^[k] n = g^[k] n` for all `k`). -/
theorem finite_edit_preserves_high_minima (f g : ℕ → ℕ) (D : ℕ)
    (hagree : ∀ x : ℕ, D < x → f x = g x) (n Y : ℕ) (hYD : D ≤ Y) :
    ((∀ k : ℕ, Y < f^[k] n) → ∀ k : ℕ, f^[k] n = g^[k] n) ∧
    ((∀ k : ℕ, Y < f^[k] n) ↔ (∀ k : ℕ, Y < g^[k] n)) := by
  have hf_eq : (∀ k : ℕ, Y < f^[k] n) → ∀ k : ℕ, f^[k] n = g^[k] n := by
    intro hgt k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        exact hagree (f^[k] n) (lt_of_le_of_lt hYD (hgt k))
  have hg_eq : (∀ k : ℕ, Y < g^[k] n) → ∀ k : ℕ, g^[k] n = f^[k] n := by
    intro hgt k
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
        exact (hagree (g^[k] n) (lt_of_le_of_lt hYD (hgt k))).symm
  refine ⟨hf_eq, ?_, ?_⟩
  · intro hgt k; rw [← hf_eq hgt k]; exact hgt k
  · intro hgt k; rw [← hg_eq hgt k]; exact hgt k

/-! ## 3. Decimal Peak-Obstruction Smaller-Dilate Identities (`peak-obstruction.md`) -/

/-- One `(5, 3)` pair step on `x = 5(4h - 1)/11` (`11 ∣ (4h - 1)`, `h ≥ 1`) acts via
`T10^[2](x) = (15x + 5)/4 = 5(15h - 1)/11` (homogenizing `x + 5/11 ↦ (15/4)(x + 5/11)`). -/
theorem decimal_53_pair_homogenization {h : ℕ} (hh : 1 ≤ h) (h11 : (4 * h - 1) % 11 = 0) :
    let x := 5 * ((4 * h - 1) / 11)
    let x' := 5 * ((15 * h - 1) / 11)
    (15 * h - 1) % 11 = 0 ∧
    x % 20 = 5 ∧
    T10^[2] x = x' ∧
    4 * x' = 15 * x + 5 := by
  intro x x'
  have h15_11 : (15 * h - 1) % 11 = 0 := by omega
  obtain ⟨u, hu⟩ : ∃ u, 4 * h - 1 = 11 * u := ⟨(4 * h - 1) / 11, by omega⟩
  have hu_pos : 1 ≤ u := by omega
  have hx : x = 5 * u := by dsimp [x]; omega
  have hu4 : u % 4 = 1 := by omega
  have hx20 : x % 20 = 5 := by omega
  have h1 : T10 x = (5 * x + 1) / 2 := by
    unfold T10; simp [show x % 2 ≠ 0 by omega, show x % 10 = 5 by omega]
  have h2 : T10 ((5 * x + 1) / 2) = (15 * x + 5) / 4 := by
    unfold T10
    have ho : ((5 * x + 1) / 2) % 2 ≠ 0 := by omega
    have hm : ((5 * x + 1) / 2) % 10 = 3 := by omega
    simp [ho, hm]; omega
  have hx' : 4 * x' = 15 * x + 5 := by dsimp [x', x]; omega
  refine ⟨h15_11, hx20, ?_, hx'⟩
  change T10 (T10 x) = x'
  rw [h1, h2]; omega

/-- **Scalar Post-Peak Ratio Obstruction (`climb-partners/peak-obstruction.md`):**
For every `s ≥ 1` and every natural number `a < 4^s`, `25 * a ≠ 3 * 15^s`
(equivalently `a / 15^s ≠ 3 / 25`). The Lean theorem formalizes only this scalar inequality;
its application in the companion paper to post-peak trajectory non-vanishing and disjointness
from the first climb lies outside the present formalization. -/
theorem peak_obstruction_ratio_ne_three_twentyfifths {s a : ℕ} (hs : 1 ≤ s)
    (ha_lt : a < 4 ^ s) :
    25 * a ≠ 3 * 15 ^ s := by
  by_cases hs1 : s = 1
  · subst hs1; omega
  · have hs2 : 2 ≤ s := by omega
    have hpow : 15 ^ s = 15 ^ 2 * 15 ^ (s - 2) := by
      rw [← pow_add]; congr 1; omega
    have h4 : 4 ^ s = 4 ^ 2 * 4 ^ (s - 2) := by
      rw [← pow_add]; congr 1; omega
    have hmono : 4 ^ (s - 2) ≤ 15 ^ (s - 2) := Nat.pow_le_pow_left (by decide) _
    have hstrict : 25 * 4 ^ s < 3 * 15 ^ s := by
      rw [hpow, h4]
      have hpos : 1 ≤ 4 ^ (s - 2) := Nat.one_le_pow _ _ (by decide)
      calc 25 * (4 ^ 2 * 4 ^ (s - 2)) = 400 * 4 ^ (s - 2) := by ring
        _ < 675 * 4 ^ (s - 2) := by omega
        _ ≤ 675 * 15 ^ (s - 2) := Nat.mul_le_mul_left 675 hmono
        _ = 3 * (15 ^ 2 * 15 ^ (s - 2)) := by ring
    have h25a : 25 * a < 25 * 4 ^ s := Nat.mul_lt_mul_of_pos_left ha_lt (by decide)
    omega

/-! ## 4. Classical `7/8` Inverse-Tree Reserve Bracket (Paper 4, Theorem 11) -/

/-- **Classical `7/8` Inverse-Tree Reserve Bracket (Paper 4, Theorem 11):**
For the certified `Q = 3^{14}` reserve constant `γ = 8738873 / 4831838208` and escape margin
`ε = 1557 / 7516192768`:
1. `1 / 2261 < γ / 5^{7/8} < 1 / 2260` (proved by exact 8th-power pure-kernel `Nat` arithmetic
   lifted to `ℝ`);
2. `ε < γ / 5^{7/8}`;
3. Cap-24 ceiling `135 / 139 < 1` and unrestricted gap `0 < 1 - 1 / (48 k 3^k)` for all `k ≥ 1`. -/
theorem classical_reserve_gamma_bracket :
    let γ : ℝ := 8738873 / 4831838208
    let ε : ℝ := 1557 / 7516192768
    (1 : ℝ) / 2261 < γ / (5 : ℝ) ^ (7 / 8 : ℝ) ∧
    γ / (5 : ℝ) ^ (7 / 8 : ℝ) < 1 / 2260 ∧
    ε < γ / (5 : ℝ) ^ (7 / 8 : ℝ) ∧
    ((135 : ℚ) / 139 < 1) ∧
    (∀ k : ℕ, 1 ≤ k → (0 : ℝ) < 1 - 1 / (48 * (k : ℝ) * (3 : ℝ) ^ k)) := by
  intro γ ε
  have h5_pos : (0 : ℝ) < (5 : ℝ) ^ (7 / 8 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have h58 : ((5 : ℝ) ^ (7 / 8 : ℝ)) ^ (8 : ℕ) = (5 : ℝ) ^ (7 : ℕ) := by
    rw [← Real.rpow_natCast _ 8, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hnat_lo : 4831838208 ^ 8 * 5 ^ 7 < (2261 * 8738873) ^ 8 := by decide +kernel
  have hnat_hi : (2260 * 8738873) ^ 8 < 4831838208 ^ 8 * 5 ^ 7 := by decide +kernel
  have hnat_eps : (1557 * 4831838208) ^ 8 * 5 ^ 7 < (7516192768 * 8738873) ^ 8 := by decide +kernel
  have hlo : (1 : ℝ) / 2261 < γ / (5 : ℝ) ^ (7 / 8 : ℝ) := by
    have hpow : ((1 : ℝ) / 2261) ^ (8 : ℕ) < (γ / (5 : ℝ) ^ (7 / 8 : ℝ)) ^ (8 : ℕ) := by
      dsimp [γ]
      rw [div_pow, one_pow, div_pow, div_pow, h58, div_div,
        div_lt_div_iff₀ (by norm_num) (by positivity)]
      have hr : ((4831838208 ^ 8 * 5 ^ 7 : ℕ) : ℝ) < (((2261 * 8738873) ^ 8 : ℕ) : ℝ) := by
        exact_mod_cast hnat_lo
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
      rw [mul_pow] at hr
      linarith only [hr]
    exact lt_of_pow_lt_pow_left₀ 8 (by dsimp [γ]; positivity) hpow
  have hhi : γ / (5 : ℝ) ^ (7 / 8 : ℝ) < 1 / 2260 := by
    have hpow : (γ / (5 : ℝ) ^ (7 / 8 : ℝ)) ^ (8 : ℕ) < ((1 : ℝ) / 2260) ^ (8 : ℕ) := by
      dsimp [γ]
      rw [div_pow, div_pow, div_pow, h58, one_pow, div_div,
        div_lt_div_iff₀ (by positivity) (by norm_num)]
      have hr : (((2260 * 8738873) ^ 8 : ℕ) : ℝ) < ((4831838208 ^ 8 * 5 ^ 7 : ℕ) : ℝ) := by
        exact_mod_cast hnat_hi
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
      rw [mul_pow] at hr
      linarith only [hr]
    exact lt_of_pow_lt_pow_left₀ 8 (by norm_num) hpow
  have heps : ε < γ / (5 : ℝ) ^ (7 / 8 : ℝ) := by
    have hpow : ε ^ (8 : ℕ) < (γ / (5 : ℝ) ^ (7 / 8 : ℝ)) ^ (8 : ℕ) := by
      dsimp [ε, γ]
      rw [div_pow, div_pow, div_pow, h58, div_div,
        div_lt_div_iff₀ (by positivity) (by positivity)]
      have hr : (((1557 * 4831838208) ^ 8 * 5 ^ 7 : ℕ) : ℝ) <
          (((7516192768 * 8738873) ^ 8 : ℕ) : ℝ) := by
        exact_mod_cast hnat_eps
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
      rw [mul_pow, mul_pow] at hr
      linarith only [hr]
    exact lt_of_pow_lt_pow_left₀ 8 (by dsimp [γ]; positivity) hpow
  refine ⟨hlo, hhi, heps, by norm_num, ?_⟩
  intro k hk
  have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h3k : (1 : ℝ) ≤ (3 : ℝ) ^ k := one_le_pow₀ (by norm_num)
  have hden : (1 : ℝ) < 48 * (k : ℝ) * (3 : ℝ) ^ k := by nlinarith
  have hfrac : 1 / (48 * (k : ℝ) * (3 : ℝ) ^ k) < 1 := by
    rw [div_lt_one (by linarith)]; exact hden
  linarith only [hfrac]

end CollatzBarriers

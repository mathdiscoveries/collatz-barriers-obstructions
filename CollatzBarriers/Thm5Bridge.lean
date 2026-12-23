/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers.Defs
public import CollatzBarriers.Thm1Transport
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 5 Cores: Bridge Slacks, 14-Bit Tilts, and Cumulative Factor `< 5`

Pure-kernel Lean 4 formalization of the bridge parameter and shell-assembly cores of Paper 4,
Theorem 5 (*Quantitative Two-Window Band Transfer*):

1. `bridge_parameter_slacks_and_deadline`: exact `(η, D)` bridge slacks across all three
   regimes (`D ∈ {1101, 27620001, 1046681}`) and the effective deadline inequality.
2. `classical_14bit_tilt_bounds`: `-log_2(1 - z) ≤ 14`, `|log_2((1 - z) / z)| < 14`, and
   `2 √(z(1 - z)) > 2^{-7}` for all 14-bit rational tilts `z = m / 2^{14}`, `1 ≤ m < 2^{14}`.
3. `classical_cumulative_factor_lt_five`: `2^{2^{40}} X^{-a} + (1 - 2^{-a})^{-1} +
   (1 - 2^{-b_{1w}})^{-1} < 5` for `a, b_{1w} ≥ 7/8` and `X ≥ 2^{2^{41}}`.
4. `two_window_record_stopping_and_shell_sum`: two-window record stopping within
   `ε⁻¹ log_2(4X)` and dyadic shell fiber summation.
5. `two_window_conditional_shell_transfer`: uniform all-shell bound, finite-range shell
   cardinality from assumed Subspace-Theorem shell input, record stopping and fiber bound, and, under the gaps
   `h + r η ≤ g'`, `h ≤ η D` and one-sided `(T)`, full `[1, X]` transfer via `conditional_scale_tower_transfer`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace CollatzBarriers

/-- **Two-Window Bridge Parameter Slacks and Effective Deadline Absorption (Paper 4, Theorem 5(a)):**
Certifies the exact tower parameters `(η, D)` across all three regimes (classical wide `D = 1101`,
classical tight `D = 27620001`, decimal `D = 1046681`), together with the general effective
deadline bound `ε⁻¹ log_2(4X / m) + (1 + β) log_2 m ≤ ε⁻¹ log_2(4X)` for `X, ε > 0`, `m ≥ 1`, `1 + β ≤ ε⁻¹`. -/
theorem bridge_parameter_slacks_and_deadline
    {X m ε β : ℝ} (hX : 0 < X) (hm : 1 ≤ m) (_hε : 0 < ε) (hβ : 1 + β ≤ ε⁻¹) :
    (let η1 : ℚ := ((551 : ℚ) / 10000 - 55 / 1000) / (2 * 1)
     let η2 : ℚ := ((55240004 : ℚ) / 10 ^ 9 - 5524 / 10 ^ 5) / (2 * 1)
     let η3 : ℚ := ((523343 : ℚ) / 10 ^ 8 - 52334 / 10 ^ 7) / (2 * 3)
     (0 < η1 ∧ η1 < 551 / 10000 - 55 / 1000 ∧ (55 : ℚ) / 1000 < η1 * 1101) ∧
     (0 < η2 ∧ η2 < 55240004 / 10 ^ 9 - 5524 / 10 ^ 5 ∧ (5524 : ℚ) / 10 ^ 5 < η2 * 27620001) ∧
     (0 < 3 * η3 ∧ 3 * η3 < 523343 / 10 ^ 8 - 52334 / 10 ^ 7 ∧ (52334 : ℚ) / 10 ^ 7 < η3 * 1046681)) ∧
    ε⁻¹ * Real.logb 2 (4 * X / m) + (1 + β) * Real.logb 2 m ≤ ε⁻¹ * Real.logb 2 (4 * X) := by
  refine ⟨by norm_num, ?_⟩
  have hm_pos : 0 < m := by linarith
  have h4X_pos : 0 < 4 * X := by linarith
  have hlog_div : Real.logb 2 (4 * X / m) = Real.logb 2 (4 * X) - Real.logb 2 m :=
    Real.logb_div h4X_pos.ne' hm_pos.ne'
  have hlog_m : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) hm
  have hmul : (1 + β) * Real.logb 2 m ≤ ε⁻¹ * Real.logb 2 m :=
    mul_le_mul_of_nonneg_right hβ hlog_m
  rw [hlog_div]
  linarith

/-- **Classical 14-Bit Trial-Tilt Entropy and Variance Bounds (Paper 4, Theorem 5(b)):**
For every rational trial tilt `z = m / 2^{14}` (`1 ≤ m < 2^{14}`):
`-log_2(1 - z) ≤ 14`, `|log_2((1 - z) / z)| < 14`, and `2 √(z(1 - z)) > 2^{-7}`. -/
theorem classical_14bit_tilt_bounds {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m < 2 ^ 14) :
    let z : ℝ := (m : ℝ) / (2 ^ 14 : ℝ);
    -Real.logb 2 (1 - z) ≤ 14 ∧
    |Real.logb 2 ((1 - z) / z)| < 14 ∧
    (2 : ℝ) ^ (-(7 : ℝ)) < 2 * Real.sqrt (z * (1 - z)) := by
  intro z
  have h14 : (2 ^ 14 : ℝ) = 16384 := by norm_num
  have h16 : (2 ^ 16 : ℝ) = 65536 := by norm_num
  have hm_lo : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_hi : (m : ℝ) ≤ 16383 := by
    have hnat : m + 1 ≤ 2 ^ 14 := by omega
    have hr : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ 14 : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hr
    linarith
  have h1mz_pos : 0 < 1 - z := by dsimp [z]; rw [h14]; linarith
  have hz_pos : 0 < z := div_pos hm_pos (by norm_num)
  have h1mz_ge : (2 : ℝ) ^ (-(14 : ℝ)) ≤ 1 - z := by
    have hpow : (2 : ℝ) ^ (-(14 : ℝ)) = (1 : ℝ) / (2 ^ 14 : ℝ) := by
      rw [Real.rpow_neg (by norm_num), show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, one_div]
    rw [hpow]; dsimp [z]; rw [h14]; linarith
  have hbound1 : -Real.logb 2 (1 - z) ≤ 14 := by
    have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num)
      (Real.rpow_pos_of_pos (by norm_num) _) h1mz_ge
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hle
    linarith
  have hbound2 : |Real.logb 2 ((1 - z) / z)| < 14 := by
    have hrat_eq : (1 - z) / z = ((2 ^ 14 : ℝ) - (m : ℝ)) / (m : ℝ) := by
      dsimp [z]
      have h14ne : (2 ^ 14 : ℝ) ≠ 0 := by norm_num
      rw [show (1 : ℝ) - (m : ℝ) / (2 ^ 14 : ℝ) = ((2 ^ 14 : ℝ) - (m : ℝ)) / (2 ^ 14 : ℝ) by
        rw [sub_div, div_self h14ne], div_div_div_cancel_right₀ h14ne]
    have hrat_lo : (2 : ℝ) ^ (-(14 : ℝ)) < (1 - z) / z := by
      have hpow : (2 : ℝ) ^ (-(14 : ℝ)) = (1 : ℝ) / (2 ^ 14 : ℝ) := by
        rw [Real.rpow_neg (by norm_num), show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, one_div]
      rw [hpow, hrat_eq, h14, div_lt_div_iff₀ (by norm_num) hm_pos]
      linarith
    have hrat_hi : (1 - z) / z < (2 : ℝ) ^ (14 : ℝ) := by
      have hpow : (2 : ℝ) ^ (14 : ℝ) = (2 ^ 14 : ℝ) := by
        rw [show (14 : ℝ) = ((14 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hpow, hrat_eq, h14, div_lt_iff₀ hm_pos]
      linarith
    have hlt1 := Real.logb_lt_logb (b := 2) (by norm_num)
      (Real.rpow_pos_of_pos (by norm_num) _) hrat_lo
    have hlt2 := Real.logb_lt_logb (b := 2) (by norm_num) (div_pos h1mz_pos hz_pos) hrat_hi
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlt1 hlt2
    exact abs_lt.mpr ⟨hlt1, hlt2⟩
  have hbound3 : (2 : ℝ) ^ (-(7 : ℝ)) < 2 * Real.sqrt (z * (1 - z)) := by
    have hprod_gt : ((2 : ℝ) ^ (-(8 : ℝ))) ^ (2 : ℕ) < z * (1 - z) := by
      have hpow : ((2 : ℝ) ^ (-(8 : ℝ))) ^ (2 : ℕ) = (1 : ℝ) / (2 ^ 16 : ℝ) := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(8 : ℝ))) 2, ← Real.rpow_mul (by norm_num),
          show (-(8 : ℝ)) * ((2 : ℕ) : ℝ) = -(16 : ℝ) by norm_num,
          Real.rpow_neg (by norm_num), show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, one_div]
      rw [hpow, h16]; dsimp [z]; rw [h14]
      have hquad : (16383 : ℝ) ≤ (m : ℝ) * (16384 - (m : ℝ)) := by
        have hfac : 0 ≤ ((m : ℝ) - 1) * (16383 - (m : ℝ)) :=
          mul_nonneg (by linarith) (by linarith)
        linarith
      have hscale : (m : ℝ) / 16384 * (1 - (m : ℝ) / 16384) =
          ((m : ℝ) * (16384 - (m : ℝ))) / 268435456 := by ring
      rw [hscale, div_lt_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    have hsqrt_gt : (2 : ℝ) ^ (-(8 : ℝ)) < Real.sqrt (z * (1 - z)) :=
      (Real.lt_sqrt (Real.rpow_pos_of_pos (by norm_num) _).le).mpr hprod_gt
    have h2eq : (2 : ℝ) ^ (-(7 : ℝ)) = 2 * (2 : ℝ) ^ (-(8 : ℝ)) := by
      have h1 : (-(7 : ℝ)) = 1 + (-(8 : ℝ)) := by norm_num
      rw [h1, Real.rpow_add (by norm_num), Real.rpow_one]
    rw [h2eq]
    linarith
  exact ⟨hbound1, hbound2, hbound3⟩

/-- Generalized opaque-exponent assembly lemma so no tactic ever evaluates `2 ^ (2 ^ 40)`. -/
private theorem cumulative_factor_aux (K : ℕ) (hK : 4 ≤ K) {a b1w X : ℝ}
    (ha : (7 : ℝ) / 8 ≤ a) (hb : (7 : ℝ) / 8 ≤ b1w) (hX : (2 : ℝ) ^ (2 * K) ≤ X) :
    (2 : ℝ) ^ K * X ^ (-a) +
      (1 - (2 : ℝ) ^ (-a))⁻¹ + (1 - (2 : ℝ) ^ (-b1w))⁻¹ < 5 := by
  have h2m78 : (2 : ℝ) ^ (-(7 / 8 : ℝ)) < 5 / 9 := by
    have hnat : 9 ^ 8 < 5 ^ 8 * 2 ^ 7 := by decide
    have hpow : ((2 : ℝ) ^ (-(7 / 8 : ℝ))) ^ (8 : ℕ) < ((5 : ℝ) / 9) ^ (8 : ℕ) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ (-(7 / 8 : ℝ))) 8, ← Real.rpow_mul (by norm_num),
        show (-(7 / 8 : ℝ)) * ((8 : ℕ) : ℝ) = -(7 : ℝ) by norm_num,
        Real.rpow_neg (by norm_num), show (7 : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast, div_pow, inv_eq_one_div,
        div_lt_div_iff₀ (pow_pos (by norm_num) 7) (pow_pos (by norm_num) 8)]
      have hr : ((9 ^ 8 : ℕ) : ℝ) < ((5 ^ 8 * 2 ^ 7 : ℕ) : ℝ) := by exact_mod_cast hnat
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
      linarith
    exact lt_of_pow_lt_pow_left₀ 8 (by norm_num) hpow
  have hgeom_bound : ∀ c : ℝ, (7 : ℝ) / 8 ≤ c → (1 - (2 : ℝ) ^ (-c))⁻¹ < 9 / 4 := by
    intro c hc
    have hle : (2 : ℝ) ^ (-c) ≤ (2 : ℝ) ^ (-(7 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hlt : (2 : ℝ) ^ (-c) < 5 / 9 := lt_of_le_of_lt hle h2m78
    have hpos : (4 : ℝ) / 9 < 1 - (2 : ℝ) ^ (-c) := by linarith
    rw [inv_eq_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have h2K_pos : (0 : ℝ) < (2 : ℝ) ^ K := pow_pos (by norm_num) K
  have h2_2K_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * K) := pow_pos (by norm_num) (2 * K)
  have hX_pos : 0 < X := lt_of_lt_of_le h2_2K_pos hX
  have hX_ge1 : (1 : ℝ) ≤ X := le_trans (one_le_pow₀ (by norm_num)) hX
  have hXa_le : X ^ (-a) ≤ ((2 : ℝ) ^ (2 * K)) ^ (-(7 / 8 : ℝ)) := by
    have h1 : X ^ (-a) ≤ X ^ (-(7 / 8 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hX_ge1 (by linarith)
    have h2 : X ^ (-(7 / 8 : ℝ)) ≤ ((2 : ℝ) ^ (2 * K)) ^ (-(7 / 8 : ℝ)) := by
      rw [Real.rpow_neg hX_pos.le, Real.rpow_neg h2_2K_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos h2_2K_pos _)
        (Real.rpow_le_rpow h2_2K_pos.le hX (by norm_num))
    exact h1.trans h2
  have hlead : (2 : ℝ) ^ K * X ^ (-a) ≤ 1 / 2 := by
    have h1 : (2 : ℝ) ^ K * X ^ (-a) ≤
        (2 : ℝ) ^ K * ((2 : ℝ) ^ (2 * K)) ^ (-(7 / 8 : ℝ)) :=
      mul_le_mul_of_nonneg_left hXa_le h2K_pos.le
    have h2 : (2 : ℝ) ^ K * ((2 : ℝ) ^ (2 * K)) ^ (-(7 / 8 : ℝ)) =
        (2 : ℝ) ^ (-(3 : ℝ) / 4 * (K : ℝ)) := by
      rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_natCast (2 : ℝ) (2 * K),
        ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num)]
      congr 1
      push_cast
      ring
    have hK_real : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have h3 : (2 : ℝ) ^ (-(3 : ℝ) / 4 * (K : ℝ)) ≤ (2 : ℝ) ^ (-(1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have h4 : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
    exact h1.trans (h2.le.trans (h3.trans h4.le))
  linarith [hlead, hgeom_bound a ha, hgeom_bound b1w hb]

/-- **Classical Cumulative Factor `< 5` Assembly (Paper 4, Theorem 5(b)):**
For any exponents `a, b_{1w} ≥ 7/8` and any `X ≥ 2^{2^{41}}`, the cumulative classical bound
satisfies `2^{2^{40}} X^{-a} + (1 - 2^{-a})^{-1} + (1 - 2^{-b_{1w}})^{-1} < 5`. -/
theorem classical_cumulative_factor_lt_five {a b1w X : ℝ}
    (ha : (7 : ℝ) / 8 ≤ a) (hb : (7 : ℝ) / 8 ≤ b1w) (hX : (2 : ℝ) ^ (2 ^ 41 : ℕ) ≤ X) :
    (2 : ℝ) ^ (2 ^ 40 : ℕ) * X ^ (-a) +
      (1 - (2 : ℝ) ^ (-a))⁻¹ + (1 - (2 : ℝ) ^ (-b1w))⁻¹ < 5 := by
  exact cumulative_factor_aux (2 ^ 40)
    (Nat.le_trans (by decide : 4 ≤ 2 ^ 2)
      (Nat.pow_le_pow_right (n := 2) (by decide) (by decide : 2 ≤ 40)))
    ha hb (Eq.mp (congrArg (fun n => (2 : ℝ) ^ n ≤ X) (Nat.pow_succ' (m := 2) (n := 40))) hX)

/-- **Two-Window Record Stopping and Dyadic Shell Fiber Summation (Paper 4, Theorem 5(a)):**
1. *Record stopping:* If `X ≥ 1/4`, `Y ≥ 1`, `ε > 0`, `1 + β ≤ ε⁻¹`, `0` is a record time, and
   every record time `j` with `x j > Y` occurs by `ε⁻¹ log_2(4X / x j)` and is followed by a
   strictly later record time `j' ≤ j + (1 + β) log_2(x j)`, then some record time
   `j ≤ ε⁻¹ log_2(4X)` satisfies `x j ≤ Y`.
2. *Dyadic shell fiber summation:* For `X ≥ 0`, `Y > 0`, `g' > 0`, `F ≥ 0`, `C_shell ≥ 0`, and
   `Y < 2^{ℓ0 + 1}`, summing the per-shell fiber-times-count product over `ℓ ∈ [ℓ0, L)` gives
   at most `(2^{g'} / (1 - 2^{-g'})) · F · C_shell · X · Y^{-g'}`. -/
theorem two_window_record_stopping_and_shell_sum :
    (∀ {X Y ε β : ℝ} (_hX : 1 / 4 ≤ X) (_hY : 1 ≤ Y) (_hε : 0 < ε) (_hβ : 1 + β ≤ ε⁻¹)
      (x : ℕ → ℝ) (IsRec : ℕ → Prop),
      IsRec 0 →
      (∀ j : ℕ, IsRec j → Y < x j →
        (j : ℝ) ≤ ε⁻¹ * Real.logb 2 (4 * X / x j) ∧
        ∃ j' : ℕ, j < j' ∧ IsRec j' ∧ (j' : ℝ) ≤ (j : ℝ) + (1 + β) * Real.logb 2 (x j)) →
      ∃ j : ℕ, IsRec j ∧ (j : ℝ) ≤ ε⁻¹ * Real.logb 2 (4 * X) ∧ x j ≤ Y) ∧
    (∀ {X Y g' F C_shell : ℝ} (_hX : 0 ≤ X) (_hY : 0 < Y) (_hg : 0 < g')
      (_hF : 0 ≤ F) (_hC : 0 ≤ C_shell) (ℓ0 L : ℕ),
      Y < (2 : ℝ) ^ (ℓ0 + 1) →
      ∑ ℓ ∈ Finset.Ico ℓ0 L,
        (F * X / (2 : ℝ) ^ ℓ) * (C_shell * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ))) ≤
        (2 : ℝ) ^ g' / (1 - (2 : ℝ) ^ (-g')) * (F * C_shell * X * Y ^ (-g'))) := by
  constructor
  · intro X Y ε β hX hY hε hβ x IsRec h0 hnext
    classical
    let D : ℝ := ε⁻¹ * Real.logb 2 (4 * X)
    have hD_nn : 0 ≤ D :=
      mul_nonneg (inv_nonneg.mpr hε.le) (Real.logb_nonneg (by norm_num) (by linarith))
    let N : ℕ := ⌊D⌋₊
    let S : Finset ℕ := (Finset.range (N + 1)).filter IsRec
    have h0S : 0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ N), h0⟩
    let jstar : ℕ := S.max' ⟨0, h0S⟩
    have hjstar_mem : jstar ∈ S := Finset.max'_mem S ⟨0, h0S⟩
    have hjstar_rec : IsRec jstar := (Finset.mem_filter.mp hjstar_mem).2
    have hjstar_le_N : jstar ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hjstar_mem).1)
    have hjstar_le_D : (jstar : ℝ) ≤ D :=
      le_trans (by exact_mod_cast hjstar_le_N) (Nat.floor_le hD_nn)
    refine ⟨jstar, hjstar_rec, hjstar_le_D, ?_⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨hj_time, j', hjj', hj'_rec, hj'_time⟩ := hnext jstar hjstar_rec hgt
    have hdeadline := (bridge_parameter_slacks_and_deadline
      (by linarith : (0 : ℝ) < X) (by linarith : (1 : ℝ) ≤ x jstar) hε hβ).2
    have hj'_le_D : (j' : ℝ) ≤ D := by
      dsimp only [D]
      linarith
    have hj'_le_N : j' ≤ N := Nat.le_floor hj'_le_D
    have hj'_mem : j' ∈ S :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj'_le_N), hj'_rec⟩
    have hj'_le_jstar : j' ≤ jstar := Finset.le_max' S j' hj'_mem
    omega
  · intro X Y g' F C_shell hX hY hg hF hC ℓ0 L hYlt
    have hr0 : (0 : ℝ) ≤ (2 : ℝ) ^ (-g') := (Real.rpow_pos_of_pos (by norm_num) _).le
    have hr1 : (2 : ℝ) ^ (-g') < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
    have hterm : ∀ ℓ : ℕ,
        (F * X / (2 : ℝ) ^ ℓ) * (C_shell * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ))) =
        (F * C_shell * X) * ((2 : ℝ) ^ (-g')) ^ ℓ := by
      intro ℓ
      have h2pow : ((2 : ℝ) ^ ℓ)⁻¹ * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ)) = ((2 : ℝ) ^ (-g')) ^ ℓ := by
        rw [← Real.rpow_natCast (2 : ℝ) ℓ, ← Real.rpow_neg (by norm_num),
          ← Real.rpow_add (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-g')) ℓ,
          ← Real.rpow_mul (by norm_num)]
        congr 1; ring
      calc (F * X / (2 : ℝ) ^ ℓ) * (C_shell * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ)))
          = (F * C_shell * X) * (((2 : ℝ) ^ ℓ)⁻¹ * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ))) := by
            rw [div_eq_mul_inv]; ring
        _ = (F * C_shell * X) * ((2 : ℝ) ^ (-g')) ^ ℓ := by rw [h2pow]
    simp_rw [hterm]
    rw [← Finset.mul_sum]
    have hgeom : ∑ ℓ ∈ Finset.Ico ℓ0 L, ((2 : ℝ) ^ (-g')) ^ ℓ ≤
        ((2 : ℝ) ^ (-g')) ^ ℓ0 / (1 - (2 : ℝ) ^ (-g')) :=
      geom_sum_Ico_le_of_lt_one hr0 hr1
    have hpow_le : ((2 : ℝ) ^ (-g')) ^ ℓ0 ≤ (2 : ℝ) ^ g' * Y ^ (-g') := by
      have h1 : ((2 : ℝ) ^ (ℓ0 + 1)) ^ (-g') ≤ Y ^ (-g') :=
        Real.rpow_le_rpow_of_nonpos hY hYlt.le (by linarith)
      have h2 : ((2 : ℝ) ^ (-g')) ^ ℓ0 = (2 : ℝ) ^ g' * ((2 : ℝ) ^ (ℓ0 + 1)) ^ (-g') := by
        rw [← Real.rpow_natCast ((2 : ℝ) ^ (-g')) ℓ0, ← Real.rpow_mul (by norm_num),
          ← Real.rpow_natCast (2 : ℝ) (ℓ0 + 1), ← Real.rpow_mul (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 1; push_cast; ring
      rw [h2]
      exact mul_le_mul_of_nonneg_left h1 (Real.rpow_pos_of_pos (by norm_num) _).le
    have h1mr_pos : 0 < 1 - (2 : ℝ) ^ (-g') := sub_pos.mpr hr1
    have hdiv_le : ((2 : ℝ) ^ (-g')) ^ ℓ0 / (1 - (2 : ℝ) ^ (-g')) ≤
        (2 : ℝ) ^ g' * Y ^ (-g') / (1 - (2 : ℝ) ^ (-g')) :=
      div_le_div_of_nonneg_right hpow_le h1mr_pos.le
    have hFCX : 0 ≤ F * C_shell * X := by positivity
    calc (F * C_shell * X) * ∑ ℓ ∈ Finset.Ico ℓ0 L, ((2 : ℝ) ^ (-g')) ^ ℓ
        ≤ (F * C_shell * X) * (((2 : ℝ) ^ g' * Y ^ (-g')) / (1 - (2 : ℝ) ^ (-g'))) :=
          mul_le_mul_of_nonneg_left (hgeom.trans hdiv_le) hFCX
      _ = (2 : ℝ) ^ g' / (1 - (2 : ℝ) ^ (-g')) * (F * C_shell * X * Y ^ (-g')) := by ring

/-- **Concrete `A_{12}(k)` Strict-Running-Minimum Equivalence and Record-Step Bounds (Paper 4, Theorem 5(a)):**
For any map `T : ℤ → ℤ`, multiplicative cocycle `D : ℕ → ℤ → ℝ` (`D 0 m = 1`, `D t m > 0`,
`D (j + i) n = D j n * D i (T^[j] n)`), and tilted log-height `U t = log_2(D t n) - (1 - ε) t`:
1. *Exact `A_{12}(k)` strict-record equivalence:* At any strict running minimum `j` of `U`
   (`∀ t < j, U j < U t`), letting `m = T^[j] n`, there exists a strictly later strict running
   minimum `j'` of `U` with `j < j' ≤ j + (k + ⌊β k⌋₊)` **if and only if** `m` fails the
   product-prefix condition `∀ i ≤ k + ⌊β k⌋₊, 2^{(1 - ε) i} ≤ D i m` defining `A_{12}(k)`.
2. *Concrete record-time and step-length bounds:* When `ε > 0`, `β ≥ 0`, `1 ≤ X'`,
   `2^k ≤ |m|`, and the record value satisfies `|m| ≤ 4 X' · 2^{-j} · D j n`, we deduce directly
   that `j ≤ ε⁻¹ log_2(4 X' / |m|)` and (whenever `m` fails the `A_{12}(k)` prefix bound) a
   strictly later strict running minimum `j'` with `j < j' ≤ j + (1 + β) log_2 |m|`. -/
theorem two_window_A12_concrete_record_step
    (T : ℤ → ℤ) (D : ℕ → ℤ → ℝ)
    (hD_pos : ∀ t m, 0 < D t m)
    (hD0 : ∀ m, D 0 m = 1)
    (hD_cocycle : ∀ j i n, D (j + i) n = D j n * D i (T^[j] n))
    {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β)
    (n : ℤ) (j k : ℕ)
    (hj_rec : ∀ t < j,
      Real.logb 2 (D j n) - (1 - ε) * (j : ℝ) < Real.logb 2 (D t n) - (1 - ε) * (t : ℝ)) :
    let U : ℕ → ℝ := fun t => Real.logb 2 (D t n) - (1 - ε) * (t : ℝ)
    let L : ℕ := k + ⌊β * (k : ℝ)⌋₊
    let m : ℤ := T^[j] n
    ((∃ j' : ℕ, j < j' ∧ j' ≤ j + L ∧ ∀ t < j', U j' < U t) ↔
      ¬ ∀ i ≤ L, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ D i m) ∧
    (∀ X' : ℕ, 1 ≤ X' → (2 : ℝ) ^ (k : ℝ) ≤ (|m| : ℝ) →
      (|m| : ℝ) ≤ 4 * (X' : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * D j n →
      (j : ℝ) ≤ ε⁻¹ * Real.logb 2 (4 * (X' : ℝ) / (|m| : ℝ)) ∧
      ((¬ ∀ i ≤ L, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ D i m) →
        ∃ j' : ℕ, j < j' ∧ (∀ t < j', U j' < U t) ∧
          (j' : ℝ) ≤ (j : ℝ) + (1 + β) * Real.logb 2 (|m| : ℝ))) := by
  intro U L m
  have hU_diff : ∀ i : ℕ, U (j + i) - U j = Real.logb 2 (D i m) - (1 - ε) * (i : ℝ) := by
    intro i
    dsimp only [U, m]
    rw [hD_cocycle j i n, Real.logb_mul (hD_pos j n).ne' (hD_pos i (T^[j] n)).ne', Nat.cast_add]
    ring
  have hU_lt_iff : ∀ i : ℕ, U (j + i) < U j ↔ D i m < (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) := by
    intro i
    have hdiff := hU_diff i
    constructor
    · intro hlt
      have hlog : Real.logb 2 (D i m) < (1 - ε) * (i : ℝ) := by linarith
      have hpow := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hlog
      rwa [Real.rpow_logb (by norm_num) (by norm_num) (hD_pos i m)] at hpow
    · intro hlt
      have hlog := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 2) (hD_pos i m) hlt
      rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
      linarith
  have hiff : (∃ j' : ℕ, j < j' ∧ j' ≤ j + L ∧ ∀ t < j', U j' < U t) ↔
      ¬ ∀ i ≤ L, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ D i m := by
    constructor
    · rintro ⟨j', hjj', hj'L, hmin⟩ hall
      let i : ℕ := j' - j
      have hi_eq : j + i = j' := by omega
      have hiL : i ≤ L := by omega
      have hlt : U (j + i) < U j := by rw [hi_eq]; exact hmin j hjj'
      have hDlt := (hU_lt_iff i).mp hlt
      linarith [hall i hiL]
    · intro hnot
      push Not at hnot
      obtain ⟨i0, hi0L, hi0D⟩ := hnot
      have hex : ∃ i : ℕ, 1 ≤ i ∧ i ≤ L ∧ D i m < (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) := by
        refine ⟨i0, ?_, hi0L, hi0D⟩
        by_contra h0
        have hi00 : i0 = 0 := by omega
        subst hi00
        rw [hD0 m, Nat.cast_zero, mul_zero, Real.rpow_zero] at hi0D
        linarith
      classical
      let i : ℕ := Nat.find hex
      have hi_spec := Nat.find_spec hex
      have hi1 : 1 ≤ i := hi_spec.1
      have hiL : i ≤ L := hi_spec.2.1
      have hiD : D i m < (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) := hi_spec.2.2
      have hUi_lt : U (j + i) < U j := (hU_lt_iff i).mpr hiD
      refine ⟨j + i, by omega, by omega, ?_⟩
      intro t ht
      by_cases htj : t < j
      · exact lt_trans hUi_lt (hj_rec t htj)
      · by_cases hteq : t = j
        · rwa [hteq]
        · let r : ℕ := t - j
          have hr1 : 1 ≤ r := by omega
          have hri : r < i := by omega
          have hrL : r ≤ L := by omega
          have ht_eq : t = j + r := by omega
          have hnot_r := @Nat.find_min _ _ hex r hri
          have hDge : (2 : ℝ) ^ ((1 - ε) * (r : ℝ)) ≤ D r m := by
            by_contra hlt
            push Not at hlt
            exact hnot_r ⟨hr1, hrL, hlt⟩
          have hUr_ge : U j ≤ U (j + r) := by
            by_contra hlt
            push Not at hlt
            linarith [(hU_lt_iff r).mp hlt]
          rw [ht_eq]
          exact lt_of_lt_of_le hUi_lt hUr_ge
  refine ⟨hiff, ?_⟩
  intro X' hX' hm_ge hm_ub
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ (k : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hm_pos : (0 : ℝ) < (|m| : ℝ) := lt_of_lt_of_le h2k_pos hm_ge
  have hU0 : U 0 = 0 := by
    dsimp only [U]
    rw [hD0 n, Real.logb_one, Nat.cast_zero, mul_zero, sub_zero]
  have hUj_le : U j ≤ 0 := by
    by_cases hj0 : j = 0
    · rw [hj0, hU0]
    · exact (show U j < 0 by rw [← hU0]; exact hj_rec 0 (by omega)).le
  have hDj_le : D j n ≤ (2 : ℝ) ^ ((1 - ε) * (j : ℝ)) := by
    have hlog : Real.logb 2 (D j n) ≤ (1 - ε) * (j : ℝ) := by dsimp only [U] at hUj_le; linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog
    rwa [Real.rpow_logb (by norm_num) (by norm_num) (hD_pos j n)] at hpow
  have hX'_pos : (0 : ℝ) < (X' : ℝ) := by exact_mod_cast (by omega : 0 < X')
  have hm_le_exp : (|m| : ℝ) ≤ 4 * (X' : ℝ) * (2 : ℝ) ^ (-(ε * (j : ℝ))) := by
    have hcomb : (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ ((1 - ε) * (j : ℝ)) =
        (2 : ℝ) ^ (-(ε * (j : ℝ))) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    calc (|m| : ℝ)
        ≤ 4 * (X' : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * D j n := hm_ub
      _ ≤ 4 * (X' : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ ((1 - ε) * (j : ℝ)) :=
          mul_le_mul_of_nonneg_left hDj_le (by positivity)
      _ = 4 * (X' : ℝ) * ((2 : ℝ) ^ (-(j : ℝ)) * (2 : ℝ) ^ ((1 - ε) * (j : ℝ))) := by ring
      _ = 4 * (X' : ℝ) * (2 : ℝ) ^ (-(ε * (j : ℝ))) := by rw [hcomb]
  have hpow_le_rat : (2 : ℝ) ^ (ε * (j : ℝ)) ≤ 4 * (X' : ℝ) / (|m| : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right hm_le_exp
      (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (ε * (j : ℝ))).le
    have hcancel : (2 : ℝ) ^ (-(ε * (j : ℝ))) * (2 : ℝ) ^ (ε * (j : ℝ)) = 1 := by
      rw [← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero]
    have hle : (|m| : ℝ) * (2 : ℝ) ^ (ε * (j : ℝ)) ≤ 4 * (X' : ℝ) := by
      calc (|m| : ℝ) * (2 : ℝ) ^ (ε * (j : ℝ))
          ≤ 4 * (X' : ℝ) * (2 : ℝ) ^ (-(ε * (j : ℝ))) * (2 : ℝ) ^ (ε * (j : ℝ)) := hmul
        _ = 4 * (X' : ℝ) * ((2 : ℝ) ^ (-(ε * (j : ℝ))) * (2 : ℝ) ^ (ε * (j : ℝ))) := by ring
        _ = 4 * (X' : ℝ) := by rw [hcancel, mul_one]
    exact (le_div_iff₀ hm_pos).mpr (by linarith)
  have hj_bound : (j : ℝ) ≤ ε⁻¹ * Real.logb 2 (4 * (X' : ℝ) / (|m| : ℝ)) := by
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
      (Real.rpow_pos_of_pos (by norm_num) (ε * (j : ℝ))) hpow_le_rat
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog (inv_nonneg.mpr hε.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul] at hmul
  refine ⟨hj_bound, ?_⟩
  intro hnot
  obtain ⟨j', hjj', hj'L, hmin⟩ := hiff.mpr hnot
  refine ⟨j', hjj', hmin, ?_⟩
  have hk_le_log : (k : ℝ) ≤ Real.logb 2 (|m| : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) h2k_pos hm_ge
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h1
  have hL_le : (L : ℝ) ≤ (1 + β) * Real.logb 2 (|m| : ℝ) := by
    dsimp only [L]
    rw [Nat.cast_add]
    have hfl : (⌊β * (k : ℝ)⌋₊ : ℝ) ≤ β * (k : ℝ) := Nat.floor_le (mul_nonneg hβ (Nat.cast_nonneg k))
    have h1 : (k : ℝ) + (⌊β * (k : ℝ)⌋₊ : ℝ) ≤ (1 + β) * (k : ℝ) := by linarith
    exact h1.trans (mul_le_mul_of_nonneg_left hk_le_log (by linarith))
  have hj'_r : (j' : ℝ) ≤ (j : ℝ) + (L : ℝ) := by exact_mod_cast hj'L
  linarith

/-- **Complete Two-Window Conditional Shell & Scale-Tower Transfer (Paper 4, Theorem 5(a) / U2):**
1. *Finite-range shell cardinality:* Let `Y ≥ 1`, `Z = exp(Y^η)`, `g' > 0`, `C_shell = max C_1 (2^{g' k0})` and
   `F(X') = F_0 (1 + log X')^r` with `F_0, r ≥ 0`. From the assumed atomic Subspace-Theorem shell input
   `|A_{12}(ℓ)| ≤ C_1 · 2^{(1 - g') ℓ}` (`ℓ ≥ k0`) on `A_{12}(ℓ) ⊆ [2^ℓ, 2^{ℓ+1})`, atomic record
   stopping (`1 + β ≤ ε⁻¹`), and atomic record-fiber count `≤ F(X') · X' / 2^ℓ` on shells `1 ≤ X' ≤ Z^{α^2}`,
   derives the uniform all-shell bound `|A_{12}(ℓ)| ≤ C_shell · 2^{(1 - g') ℓ}` and, for `1 ≤ X' ≤ Z^{α^2}`,
   `#{n ∈ [X', 2X') : staysAbove T Y ⌊ε⁻¹ log_2(4X')⌋₊ n} ≤ (2^{g'} / (1 - 2^{-g'})) F(X') C_shell X' Y^{-g'}`.
2. *Weighted base derivation + full `[1, X]` conditional transfer (NO `hBaseS` or `h ≤ c_late` assumption):* From part 1,
   the exponent gaps `h + r η ≤ g'` and `0 < h ≤ η D`, the size condition `Y ≤ Z^{1/α}` (`α > 1`), and, for `Z^{1/α} < u ≤ Z`, the support and weight bounds `suppS(u^α) ⊆ [u^α, u^{α^2}]`, `0 ≤ wS`, `wS(u^α, n) ≤ C_w / (n log u)`, derives the
   weighted base estimate on `S_{u^α}` directly by dyadic-shell covering over `[u^α, u^{α^2}]` with finite-range deadline
   coefficient `C_fin = max 2 (α^2) * ε⁻¹ / log 2`, and, under the assumed one-sided landing comparisons (`hTV`,
   `hNarrow`) and late-time bounds (`hLateS`, `hLateH`), composes with `conditional_scale_tower_transfer` to yield
   `#{1 ≤ n ≤ X : staysAbove T Y ⌈C_h log(2X)⌉₊ n} ≤ 2 K_shell X Y^{-h}` where
   `C_h = max 2 (α^2) * ε⁻¹ / log 2 + (log 2)⁻¹ + (C_step + α) / (α - 1)` is completely independent
   of `(k0, C_1)` while `K_shell` absorbs `C_shell`. -/
theorem two_window_conditional_shell_transfer
    (T : ℤ → ℤ) {Y : ℤ} (hY : 1 ≤ Y)
    {ε β g' h r η α D C_step C_TV C_late C_H F0 C1 C_w c_late : ℝ}
    (hε : 0 < ε) (hβ : 1 + β ≤ ε⁻¹) (hg' : 0 < g') (hh : 0 < h)
    (hr : 0 ≤ r) (hη : 0 < η) (hα : 1 < α) (hD : 0 < D) (hC_step : 0 < C_step)
    (hC_TV : 0 ≤ C_TV) (hC_late : 0 ≤ C_late) (hC_H : 1 ≤ C_H)
    (hF0 : 0 ≤ F0) (hC1 : 0 ≤ C1) (hC_w : 0 ≤ C_w) (hc_late : 0 < c_late)
    (hh_gap : h + r * η ≤ g') (hhD : h ≤ η * D)
    (hYZ : (Y : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α))
    (k0 : ℕ) (A12 : ℕ → Finset ℤ)
    (hA12_sub : ∀ ℓ : ℕ, A12 ℓ ⊆ Finset.Ico ((2 ^ ℓ : ℕ) : ℤ) (2 * ((2 ^ ℓ : ℕ) : ℤ)))
    (hA12_shell : ∀ ℓ : ℕ, k0 ≤ ℓ → ((A12 ℓ).card : ℝ) ≤ C1 * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ)))
    (IsRec : ℤ → ℕ → Prop) (Lmax : ℕ → ℕ)
    (hRec0 : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (α ^ (2 : ℕ)) →
      ∀ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), IsRec n 0)
    (hRec_step : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (α ^ (2 : ℕ)) →
      ∀ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), ∀ j : ℕ,
        IsRec n j → (Y : ℝ) < (|T^[j] n| : ℝ) → (∀ ℓ < Lmax X', T^[j] n ∉ A12 ℓ) →
        (j : ℝ) ≤ ε⁻¹ * Real.logb 2 (4 * (X' : ℝ) / (|T^[j] n| : ℝ)) ∧
        ∃ j' : ℕ, j < j' ∧ IsRec n j' ∧
          (j' : ℝ) ≤ (j : ℝ) + (1 + β) * Real.logb 2 (|T^[j] n| : ℝ))
    (hFiber : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (α ^ (2 : ℕ)) →
      ∀ ℓ < Lmax X', ∀ m ∈ A12 ℓ,
        (((@Finset.filter ℤ (fun n => ∃ j : ℕ, IsRec n j ∧ T^[j] n = m) (Classical.decPred _)
            (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
          F0 * (1 + Real.log (X' : ℝ)) ^ r * (X' : ℝ) / (2 : ℝ) ^ ℓ)
    (suppS : ℝ → Finset ℤ) (wS : ℝ → ℤ → ℝ)
    (hwS_nn : ∀ (z : ℝ) (n : ℤ), 0 ≤ wS z n)
    (hSuppS_range : ∀ u : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) < u → u ≤ Real.exp ((Y : ℝ) ^ η) →
      ∀ n ∈ suppS (u ^ α), u ^ α ≤ (n : ℝ) ∧ (n : ℝ) ≤ u ^ (α ^ (2 : ℕ)))
    (hwS_bound : ∀ u : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) < u → u ≤ Real.exp ((Y : ℝ) ^ η) →
      ∀ n ∈ suppS (u ^ α), wS (u ^ α) n ≤ C_w / ((n : ℝ) * Real.log u))
    (hTV : ∀ v : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) ≤ v →
      ∀ E : Set (Option ℤ),
        pushforwardProb T ⌊v⌋ (suppS (v ^ (α ^ (2 : ℕ)))) (wS (v ^ (α ^ (2 : ℕ)))) E ≤
          pushforwardProb T ⌊v⌋ (suppS (v ^ α)) (wS (v ^ α)) E + C_TV * (Real.log v) ^ (-D))
    (hNarrow : ∀ X' : ℕ, Real.exp ((Y : ℝ) ^ η) < (X' : ℝ) →
      ∀ E : Set (Option ℤ),
        let x : ℝ := (X' : ℝ) ^ (1 / α)
        pushforwardProb T ⌊x⌋ (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) (harmonicShellWeight X') E ≤
          C_H * pushforwardProb T ⌊x⌋ (suppS (x ^ α)) (wS (x ^ α)) E + C_TV * (Real.log x) ^ (-D))
    (hLateS : ∀ v : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) ≤ v →
      ∑ n ∈ suppS (v ^ (α ^ (2 : ℕ))),
        @ite ℝ (staysAbove T ⌊v⌋ ⌈C_step * Real.log v⌉₊ n) (Classical.propDecidable _)
          (wS (v ^ (α ^ (2 : ℕ))) n) 0 ≤ C_late * v ^ (-c_late))
    (hLateH : ∀ X' : ℕ, Real.exp ((Y : ℝ) ^ η) < (X' : ℝ) →
      let x : ℝ := (X' : ℝ) ^ (1 / α)
      ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
        @ite ℝ (staysAbove T ⌊x⌋ ⌈C_step * Real.log x⌉₊ n) (Classical.propDecidable _)
          (harmonicShellWeight X' n) 0 ≤ C_late * x ^ (-c_late)) :
    let C_shell : ℝ := max C1 ((2 : ℝ) ^ (g' * (k0 : ℝ)))
    let C_base0 : ℝ := ((2 : ℝ) ^ g' / (1 - (2 : ℝ) ^ (-g'))) * (F0 * (1 + α ^ (2 : ℕ)) ^ r) * C_shell
    let C_base : ℝ := max 1 (C_w * ((α ^ (2 : ℕ) - α) / Real.log 2 + 2 * α)) * C_base0
    let m_late : ℕ := ⌈h / η⌉₊
    let K_late : ℝ := (m_late.factorial : ℝ) * (α / c_late) ^ m_late
    let C_h : ℝ := max 2 (α ^ (2 : ℕ)) * ε⁻¹ / Real.log 2 + (Real.log 2)⁻¹ + (C_step + α) / (α - 1)
    let K_shell : ℝ := max C_base
      (2 * (C_H * (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) +
          C_late * K_late / (1 - Real.exp (-(c_late * (α - 1) / α)))) +
        C_TV * α ^ D + C_late * K_late))
    (∀ ℓ : ℕ, ((A12 ℓ).card : ℝ) ≤ C_shell * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ))) ∧
    (∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (α ^ (2 : ℕ)) →
      (((@Finset.filter ℤ (staysAbove T Y ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊)
          (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
        ((2 : ℝ) ^ g' / (1 - (2 : ℝ) ^ (-g'))) *
          (F0 * (1 + Real.log (X' : ℝ)) ^ r * C_shell * (X' : ℝ) * (Y : ℝ) ^ (-g'))) ∧
    (∀ X : ℕ, 1 ≤ X →
      (((@Finset.filter ℤ (staysAbove T Y ⌈C_h * Real.log (2 * (X : ℝ))⌉₊)
          (Classical.decPred _) (Finset.Icc (1 : ℤ) (X : ℤ))).card : ℕ) : ℝ) ≤
        2 * K_shell * (X : ℝ) * (Y : ℝ) ^ (-h)) := by
  intro C_shell C_base0 C_base m_late K_late C_h K_shell
  let Z : ℝ := Real.exp ((Y : ℝ) ^ η)
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hα_pos : (0 : ℝ) < α := by linarith
  have hα2_ge1 : (1 : ℝ) ≤ α ^ (2 : ℕ) := by nlinarith
  have hZ_pos : (0 : ℝ) < Z := Real.exp_pos _
  have hZ_ge1 : (1 : ℝ) ≤ Z := Real.one_le_exp (Real.rpow_pos_of_pos hY_pos η).le
  have hC_shell_nn : 0 ≤ C_shell := le_trans hC1 (le_max_left _ _)
  have hA12_all : ∀ ℓ : ℕ, ((A12 ℓ).card : ℝ) ≤ C_shell * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ)) := by
    intro ℓ
    by_cases hge : k0 ≤ ℓ
    · exact (hA12_shell ℓ hge).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_pos_of_pos (by norm_num) _).le)
    · have hcard : (A12 ℓ).card ≤ 2 ^ ℓ := by
        have h1 := Finset.card_le_card (hA12_sub ℓ)
        rw [Int.card_Ico, show 2 * ((2 ^ ℓ : ℕ) : ℤ) - ((2 ^ ℓ : ℕ) : ℤ) = ((2 ^ ℓ : ℕ) : ℤ) by ring,
          Int.toNat_natCast] at h1
        exact h1
      have hcard_r : ((A12 ℓ).card : ℝ) ≤ (2 : ℝ) ^ (ℓ : ℝ) := by
        rw [Real.rpow_natCast]; exact_mod_cast hcard
      have hpow_le : (2 : ℝ) ^ (g' * (ℓ : ℝ)) ≤ (2 : ℝ) ^ (g' * (k0 : ℝ)) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hlt : (ℓ : ℝ) ≤ (k0 : ℝ) := by exact_mod_cast (by omega : ℓ ≤ k0)
        exact mul_le_mul_of_nonneg_left hlt hg'.le
      have hsplit : (2 : ℝ) ^ (ℓ : ℝ) =
          (2 : ℝ) ^ (g' * (ℓ : ℝ)) * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ)) := by
        rw [← Real.rpow_add (by norm_num)]; congr 1; ring
      calc ((A12 ℓ).card : ℝ)
          ≤ (2 : ℝ) ^ (ℓ : ℝ) := hcard_r
        _ = (2 : ℝ) ^ (g' * (ℓ : ℝ)) * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ)) := hsplit
        _ ≤ (2 : ℝ) ^ (g' * (k0 : ℝ)) * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.rpow_pos_of_pos (by norm_num) _).le
        _ ≤ C_shell * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (Real.rpow_pos_of_pos (by norm_num) _).le
  have hfin_raw : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ Z ^ (α ^ (2 : ℕ)) →
      (((@Finset.filter ℤ (staysAbove T Y ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊)
          (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
        ((2 : ℝ) ^ g' / (1 - (2 : ℝ) ^ (-g'))) *
          (F0 * (1 + Real.log (X' : ℝ)) ^ r * C_shell * (X' : ℝ) * (Y : ℝ) ^ (-g')) := by
    intro X' hX' hX'Z
    let ℓ0 : ℕ := Nat.log 2 Y.toNat
    have hY_nat : (Y.toNat : ℤ) = Y := Int.toNat_of_nonneg (by omega)
    have hY_nat_ge1 : 1 ≤ Y.toNat := by omega
    have hY_lt_pow : (Y : ℝ) < (2 : ℝ) ^ (ℓ0 + 1) := by
      have h1 : Y.toNat < 2 ^ (ℓ0 + 1) := Nat.lt_pow_succ_log_self (by decide) Y.toNat
      have h2 : (Y.toNat : ℝ) < ((2 ^ (ℓ0 + 1) : ℕ) : ℝ) := by exact_mod_cast h1
      have h3 : (Y : ℝ) = (Y.toNat : ℝ) := by exact_mod_cast hY_nat.symm
      rw [h3]; simpa using h2
    have hcover : @Finset.filter ℤ (staysAbove T Y ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊)
          (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) ⊆
        (Finset.Ico ℓ0 (Lmax X')).biUnion fun ℓ =>
          (A12 ℓ).biUnion fun m =>
            @Finset.filter ℤ (fun n => ∃ j : ℕ, IsRec n j ∧ T^[j] n = m) (Classical.decPred _)
              (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico] at hn ⊢
      obtain ⟨hnI, hstay⟩ := hn
      by_contra hno
      push Not at hno
      have hno_hit : ∀ j : ℕ, IsRec n j → (Y : ℝ) < (|T^[j] n| : ℝ) →
          ∀ ℓ < Lmax X', T^[j] n ∉ A12 ℓ := by
        intro j hjrec hgt ℓ hℓL hmem
        have hsub := Finset.mem_Ico.mp (hA12_sub ℓ hmem)
        have hpos_m : 0 ≤ T^[j] n := le_trans (by positivity : (0 : ℤ) ≤ ((2 ^ ℓ : ℕ) : ℤ)) hsub.1
        have habs_m : |(T^[j] n : ℝ)| = (T^[j] n : ℝ) := abs_of_nonneg (by exact_mod_cast hpos_m)
        have hY_lt_m : Y < T^[j] n := by
          have : (Y : ℝ) < (T^[j] n : ℝ) := by rwa [habs_m] at hgt
          exact_mod_cast this
        have hY_lt_2 : Y.toNat < 2 ^ (ℓ + 1) := by
          have hlt2 : T^[j] n < ((2 ^ (ℓ + 1) : ℕ) : ℤ) := by
            rw [pow_succ']; push_cast; exact hsub.2
          have : (Y.toNat : ℤ) < ((2 ^ (ℓ + 1) : ℕ) : ℤ) := hY_nat.symm ▸ lt_trans hY_lt_m hlt2
          exact_mod_cast this
        have hℓ0_le : ℓ0 ≤ ℓ := by
          by_contra hlt
          have hle1 : ℓ + 1 ≤ ℓ0 := by omega
          have hp1 : 2 ^ (ℓ + 1) ≤ 2 ^ ℓ0 := Nat.pow_le_pow_right (by decide) hle1
          have hp2 : 2 ^ ℓ0 ≤ Y.toNat := Nat.pow_log_le_self 2 (by omega)
          omega
        exact hno ℓ ⟨hℓ0_le, hℓL⟩ (T^[j] n) hmem hnI j hjrec rfl
      have hX'_ge : (1 / 4 : ℝ) ≤ (X' : ℝ) := by
        have : (1 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'
        linarith
      obtain ⟨j, _, hj_time, hj_le⟩ :=
        two_window_record_stopping_and_shell_sum.1 hX'_ge hY_ge1 hε hβ
          (fun j => (|T^[j] n| : ℝ)) (IsRec n) (hRec0 X' hX' hX'Z n (Finset.mem_Ico.mpr hnI))
          (fun j hjrec hgt => hRec_step X' hX' hX'Z n (Finset.mem_Ico.mpr hnI) j hjrec hgt (hno_hit j hjrec hgt))
      have hj_le_fl : j ≤ ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊ := Nat.le_floor hj_time
      have hgtY := hstay j hj_le_fl
      have hgtY_r : (Y : ℝ) < (|T^[j] n| : ℝ) := by exact_mod_cast hgtY
      linarith
    let F : ℝ := F0 * (1 + Real.log (X' : ℝ)) ^ r
    have hX'_ge1 : (1 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'
    have hlogX'_nn : 0 ≤ Real.log (X' : ℝ) := Real.log_nonneg hX'_ge1
    have hF_nn : 0 ≤ F := mul_nonneg hF0 (Real.rpow_nonneg (by linarith) r)
    have hsum_step : ∑ ℓ ∈ Finset.Ico ℓ0 (Lmax X'),
          ∑ m ∈ A12 ℓ,
            (((@Finset.filter ℤ (fun n => ∃ j : ℕ, IsRec n j ∧ T^[j] n = m) (Classical.decPred _)
                (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
        ∑ ℓ ∈ Finset.Ico ℓ0 (Lmax X'),
          (F * (X' : ℝ) / (2 : ℝ) ^ ℓ) * (C_shell * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ))) := by
      refine Finset.sum_le_sum fun ℓ hℓ => ?_
      have hℓL : ℓ < Lmax X' := (Finset.mem_Ico.mp hℓ).2
      calc ∑ m ∈ A12 ℓ,
            (((@Finset.filter ℤ (fun n => ∃ j : ℕ, IsRec n j ∧ T^[j] n = m) (Classical.decPred _)
                (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ)
          ≤ ∑ _m ∈ A12 ℓ, (F * (X' : ℝ) / (2 : ℝ) ^ ℓ) :=
            Finset.sum_le_sum fun m hm => hFiber X' hX' hX'Z ℓ hℓL m hm
        _ = ((A12 ℓ).card : ℝ) * (F * (X' : ℝ) / (2 : ℝ) ^ ℓ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C_shell * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ))) * (F * (X' : ℝ) / (2 : ℝ) ^ ℓ) :=
            mul_le_mul_of_nonneg_right (hA12_all ℓ) (by positivity)
        _ = (F * (X' : ℝ) / (2 : ℝ) ^ ℓ) * (C_shell * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ))) := by ring
    have hcard_le1 : (((@Finset.filter ℤ (staysAbove T Y ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊)
            (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
        ∑ ℓ ∈ Finset.Ico ℓ0 (Lmax X'),
          ∑ m ∈ A12 ℓ,
            (((@Finset.filter ℤ (fun n => ∃ j : ℕ, IsRec n j ∧ T^[j] n = m) (Classical.decPred _)
                (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) := by
      have h1 := Finset.card_le_card hcover
      have h2 : ((Finset.Ico ℓ0 (Lmax X')).biUnion fun ℓ =>
            (A12 ℓ).biUnion fun m =>
              @Finset.filter ℤ (fun n => ∃ j : ℕ, IsRec n j ∧ T^[j] n = m) (Classical.decPred _)
                (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card ≤
          ∑ ℓ ∈ Finset.Ico ℓ0 (Lmax X'),
            ∑ m ∈ A12 ℓ,
              (@Finset.filter ℤ (fun n => ∃ j : ℕ, IsRec n j ∧ T^[j] n = m) (Classical.decPred _)
                (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card :=
        Finset.card_biUnion_le.trans (Finset.sum_le_sum fun _ _ => Finset.card_biUnion_le)
      exact_mod_cast h1.trans h2
    have hshell_sum := two_window_record_stopping_and_shell_sum.2
      (by positivity : (0 : ℝ) ≤ (X' : ℝ)) hY_pos hg' hF_nn hC_shell_nn ℓ0 (Lmax X') hY_lt_pow
    exact hcard_le1.trans (hsum_step.trans hshell_sum)
  refine ⟨hA12_all, hfin_raw, ?_⟩
  let C_fin : ℝ := max 2 (α ^ (2 : ℕ)) * ε⁻¹ / Real.log 2
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_fin_nn : 0 ≤ C_fin := by dsimp only [C_fin]; positivity
  have h1m2_pos : 0 < 1 - (2 : ℝ) ^ (-g') :=
    sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
  have hC_base0_nn : 0 ≤ C_base0 := by
    dsimp only [C_base0]
    exact mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le h1m2_pos.le)
      (mul_nonneg hF0 (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < 1 + α ^ (2 : ℕ)) r).le)) hC_shell_nn
  have hC_base_nn : 0 ≤ C_base :=
    mul_nonneg (le_trans zero_le_one (le_max_left _ _)) hC_base0_nn
  have hfin_Cbase0 : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ Z ^ (α ^ (2 : ℕ)) →
      (((@Finset.filter ℤ (staysAbove T Y ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊)
          (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
        C_base0 * (X' : ℝ) * (Y : ℝ) ^ (-h) := by
    intro X' hX' hX'Z2
    have hX'_ge1 : (1 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'
    have hX'_pos : (0 : ℝ) < (X' : ℝ) := by linarith
    have hlog_le_Z2 : 1 + Real.log (X' : ℝ) ≤ (1 + α ^ (2 : ℕ)) * (Y : ℝ) ^ η := by
      have h1 : Real.log (X' : ℝ) ≤ α ^ (2 : ℕ) * (Y : ℝ) ^ η := by
        have := Real.log_le_log hX'_pos hX'Z2
        rwa [Real.log_rpow hZ_pos, Real.log_exp] at this
      have h2 : (1 : ℝ) ≤ (Y : ℝ) ^ η := Real.one_le_rpow hY_ge1 hη.le
      nlinarith
    have hpow_log : (1 + Real.log (X' : ℝ)) ^ r ≤
        (1 + α ^ (2 : ℕ)) ^ r * (Y : ℝ) ^ (r * η) := by
      have h1 := Real.rpow_le_rpow (by linarith [Real.log_nonneg hX'_ge1]) hlog_le_Z2 hr
      rw [Real.mul_rpow (by positivity) (Real.rpow_pos_of_pos hY_pos _).le,
        ← Real.rpow_mul hY_pos.le, mul_comm η r] at h1
      exact h1
    have hY_comb : (Y : ℝ) ^ (r * η) * (Y : ℝ) ^ (-g') ≤ (Y : ℝ) ^ (-h) := by
      rw [← Real.rpow_add hY_pos]
      exact Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith)
    calc (((@Finset.filter ℤ (staysAbove T Y ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊)
            (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ)
        ≤ ((2 : ℝ) ^ g' / (1 - (2 : ℝ) ^ (-g'))) *
            (F0 * (1 + Real.log (X' : ℝ)) ^ r * C_shell * (X' : ℝ) * (Y : ℝ) ^ (-g')) :=
            hfin_raw X' hX' hX'Z2
      _ ≤ ((2 : ℝ) ^ g' / (1 - (2 : ℝ) ^ (-g'))) *
            (F0 * ((1 + α ^ (2 : ℕ)) ^ r * (Y : ℝ) ^ (r * η)) * C_shell * (X' : ℝ) * (Y : ℝ) ^ (-g')) := by
            have hcoeff : 0 ≤ ((2 : ℝ) ^ g' / (1 - (2 : ℝ) ^ (-g'))) :=
              div_nonneg (Real.rpow_pos_of_pos (by norm_num) _).le h1m2_pos.le
            have hmul1 := mul_le_mul_of_nonneg_left hpow_log hF0
            have hmul2 := mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hmul1 hC_shell_nn) hX'_pos.le)
              (Real.rpow_pos_of_pos hY_pos (-g')).le
            exact mul_le_mul_of_nonneg_left hmul2 hcoeff
      _ = (C_base0 * (X' : ℝ)) * ((Y : ℝ) ^ (r * η) * (Y : ℝ) ^ (-g')) := by
            dsimp only [C_base0]; ring
      _ ≤ (C_base0 * (X' : ℝ)) * (Y : ℝ) ^ (-h) :=
            mul_le_mul_of_nonneg_left hY_comb (mul_nonneg hC_base0_nn hX'_pos.le)
      _ = C_base0 * (X' : ℝ) * (Y : ℝ) ^ (-h) := by ring
  have hFinShell : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ Z →
      (((@Finset.filter ℤ (staysAbove T Y ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊)
          (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
        C_base * (X' : ℝ) * (Y : ℝ) ^ (-h) := by
    intro X' hX' hX'Z
    have hX'_ge1 : (1 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'
    have hX'_pos : (0 : ℝ) < (X' : ℝ) := by linarith
    have hX'Z2 : (X' : ℝ) ≤ Z ^ (α ^ (2 : ℕ)) :=
      hX'Z.trans (by
        calc Z = Z ^ (1 : ℝ) := (Real.rpow_one Z).symm
          _ ≤ Z ^ (α ^ (2 : ℕ)) := Real.rpow_le_rpow_of_exponent_le hZ_ge1 hα2_ge1)
    have hdead_le : ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊ ≤ ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊ := by
      have hlog_le : Real.log (4 * (X' : ℝ)) ≤ max 2 (α ^ (2 : ℕ)) * Real.log (2 * (X' : ℝ)) := by
        have h4le : 4 * (X' : ℝ) ≤ (2 * (X' : ℝ)) ^ (2 : ℕ) := by nlinarith
        have hlog2X'_nn : 0 ≤ Real.log (2 * (X' : ℝ)) := Real.log_nonneg (by linarith)
        calc Real.log (4 * (X' : ℝ))
            ≤ Real.log ((2 * (X' : ℝ)) ^ (2 : ℕ)) := Real.log_le_log (by positivity) h4le
          _ = 2 * Real.log (2 * (X' : ℝ)) := by rw [Real.log_pow]; norm_num
          _ ≤ max 2 (α ^ (2 : ℕ)) * Real.log (2 * (X' : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) hlog2X'_nn
      have hreal : ε⁻¹ * Real.logb 2 (4 * (X' : ℝ)) ≤ C_fin * Real.log (2 * (X' : ℝ)) := by
        unfold Real.logb; dsimp only [C_fin]
        have h1 : ε⁻¹ * (Real.log (4 * (X' : ℝ)) / Real.log 2) =
            (ε⁻¹ / Real.log 2) * Real.log (4 * (X' : ℝ)) := by ring
        have h2 : max 2 (α ^ (2 : ℕ)) * ε⁻¹ / Real.log 2 * Real.log (2 * (X' : ℝ)) =
            (ε⁻¹ / Real.log 2) * (max 2 (α ^ (2 : ℕ)) * Real.log (2 * (X' : ℝ))) := by ring
        rw [h1, h2]
        exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      have hfl : (⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊ : ℝ) ≤
          (⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊ : ℝ) :=
        (Nat.floor_le (mul_nonneg (inv_nonneg.mpr hε.le)
          (Real.logb_nonneg (by norm_num) (by linarith)))).trans (hreal.trans (Nat.le_ceil _))
      exact_mod_cast hfl
    have hsub : @Finset.filter ℤ (staysAbove T Y ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊)
          (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) ⊆
        @Finset.filter ℤ (staysAbove T Y ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊)
          (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) := by
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      exact ⟨hn.1, fun j hj => hn.2 j (le_trans hj hdead_le)⟩
    have h1 : (((@Finset.filter ℤ (staysAbove T Y ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊)
          (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
        C_base0 * (X' : ℝ) * (Y : ℝ) ^ (-h) :=
      (by exact_mod_cast Finset.card_le_card hsub : _ ≤ _).trans (hfin_Cbase0 X' hX' hX'Z2)
    have hC_base_ge : C_base0 ≤ C_base := by
      dsimp only [C_base]
      calc C_base0 = 1 * C_base0 := (one_mul _).symm
        _ ≤ max 1 (C_w * ((α ^ (2 : ℕ) - α) / Real.log 2 + 2 * α)) * C_base0 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) hC_base0_nn
    exact h1.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hC_base_ge hX'_pos.le) (Real.rpow_pos_of_pos hY_pos (-h)).le)
  have hBaseS : ∀ u : ℝ, Z ^ (1 / α) < u → u ≤ Z →
      ∑ n ∈ suppS (u ^ α),
        @ite ℝ (staysAbove T Y ⌈C_fin * Real.log (2 * u)⌉₊ n)
          (Classical.propDecidable _) (wS (u ^ α) n) 0 ≤ C_base * (Y : ℝ) ^ (-h) := by
    intro u hu_gt hu_le
    have hu_ge1 : (1 : ℝ) < u := lt_of_le_of_lt (le_trans hY_ge1 hYZ) hu_gt
    have hu_pos : (0 : ℝ) < u := by linarith
    have hlogu_gt : (1 / α) * (Y : ℝ) ^ η < Real.log u := by
      have h1 := Real.log_lt_log (Real.rpow_pos_of_pos hZ_pos (1 / α)) hu_gt
      rwa [Real.log_rpow hZ_pos, Real.log_exp] at h1
    have hlogu_pos : (0 : ℝ) < Real.log u :=
      lt_trans (mul_pos (div_pos one_pos hα_pos) (Real.rpow_pos_of_pos hY_pos η)) hlogu_gt
    have hone_le_αlogu : (1 : ℝ) ≤ α * Real.log u := by
      have hYη_ge1 : (1 : ℝ) ≤ (Y : ℝ) ^ η := Real.one_le_rpow hY_ge1 hη.le
      have h1 : 1 / α < Real.log u :=
        lt_of_le_of_lt (by nlinarith [div_pos one_pos hα_pos]) hlogu_gt
      have h2 := mul_lt_mul_of_pos_left h1 hα_pos
      rw [mul_one_div_cancel hα_pos.ne'] at h2
      exact h2.le
    have huα_ge1 : (1 : ℝ) ≤ u ^ α := Real.one_le_rpow hu_ge1.le hα_pos.le
    have huα2_ge : u ^ α ≤ u ^ (α ^ (2 : ℕ)) :=
      Real.rpow_le_rpow_of_exponent_le hu_ge1.le (by nlinarith)
    have huα2_le_Z2 : u ^ (α ^ (2 : ℕ)) ≤ Z ^ (α ^ (2 : ℕ)) :=
      Real.rpow_le_rpow hu_pos.le hu_le (by positivity)
    let flLo : ℕ := ⌊u ^ α⌋₊
    let flHi : ℕ := ⌊u ^ (α ^ (2 : ℕ))⌋₊
    have hflLo_ge1 : 1 ≤ flLo := Nat.le_floor (by simpa using huα_ge1)
    have hflLo_le_Hi : flLo ≤ flHi := Nat.floor_mono huα2_ge
    let k_lo : ℕ := Nat.log 2 flLo
    let k_hi : ℕ := Nat.log 2 flHi + 1
    have hk_le : k_lo ≤ Nat.log 2 flHi := Nat.log_mono_right hflLo_le_Hi
    have hcover_S : suppS (u ^ α) ⊆
        (Finset.Ico k_lo k_hi).biUnion fun ℓ =>
          Finset.Ico ((2 ^ ℓ : ℕ) : ℤ) (2 * ((2 ^ ℓ : ℕ) : ℤ)) := by
      intro n hn
      obtain ⟨hn_lo, hn_hi⟩ := hSuppS_range u hu_gt hu_le n hn
      have hn_ge1_r : (1 : ℝ) ≤ (n : ℝ) := le_trans huα_ge1 hn_lo
      have hn_ge1 : (1 : ℤ) ≤ n := by exact_mod_cast hn_ge1_r
      have hn_nat_eq : (n.toNat : ℤ) = n := Int.toNat_of_nonneg (by omega)
      have hn_nat_r : (n.toNat : ℝ) = (n : ℝ) := by exact_mod_cast hn_nat_eq
      have hflLo_le_n : flLo ≤ n.toNat := by
        exact_mod_cast (Nat.floor_le (by positivity : (0 : ℝ) ≤ u ^ α)).trans (hn_nat_r ▸ hn_lo)
      have hn_le_flHi : n.toNat ≤ flHi := Nat.le_floor (hn_nat_r.symm ▸ hn_hi)
      let ℓ : ℕ := Nat.log 2 n.toNat
      have hℓ_lo : k_lo ≤ ℓ := Nat.log_mono_right hflLo_le_n
      have hℓ_hi : ℓ < k_hi := Nat.lt_succ_of_le (Nat.log_mono_right hn_le_flHi)
      refine Finset.mem_biUnion.mpr ⟨ℓ, Finset.mem_Ico.mpr ⟨hℓ_lo, hℓ_hi⟩, Finset.mem_Ico.mpr ?_⟩
      have hpow_le : 2 ^ ℓ ≤ n.toNat := Nat.pow_log_le_self 2 (by omega)
      have hpow_lt : n.toNat < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by decide) n.toNat
      constructor
      · rw [← hn_nat_eq]; exact_mod_cast hpow_le
      · rw [← hn_nat_eq]
        have hlt2 : n.toNat < 2 * 2 ^ ℓ := by rwa [pow_succ'] at hpow_lt
        exact_mod_cast hlt2
    let fS : ℤ → ℝ := fun n =>
      if n ∈ suppS (u ^ α) then
        @ite ℝ (staysAbove T Y ⌈C_fin * Real.log (2 * u)⌉₊ n) (Classical.propDecidable _)
          (wS (u ^ α) n) 0
      else 0
    have hfS_nn : ∀ n : ℤ, 0 ≤ fS n := by
      intro n; dsimp only [fS]
      split_ifs
      · exact hwS_nn (u ^ α) n
      · exact le_rfl
      · exact le_rfl
    have hsum_le_biUnion : ∑ n ∈ suppS (u ^ α),
          @ite ℝ (staysAbove T Y ⌈C_fin * Real.log (2 * u)⌉₊ n) (Classical.propDecidable _)
            (wS (u ^ α) n) 0 ≤
        ∑ ℓ ∈ Finset.Ico k_lo k_hi,
          ∑ n ∈ Finset.Ico ((2 ^ ℓ : ℕ) : ℤ) (2 * ((2 ^ ℓ : ℕ) : ℤ)), fS n := by
      have h1 : ∑ n ∈ suppS (u ^ α),
            @ite ℝ (staysAbove T Y ⌈C_fin * Real.log (2 * u)⌉₊ n) (Classical.propDecidable _)
              (wS (u ^ α) n) 0 =
          ∑ n ∈ suppS (u ^ α), fS n :=
        Finset.sum_congr rfl fun n hn => by dsimp only [fS]; rw [ite_eq_left hn]
      rw [h1]
      have hbiUnion_le : ∀ (I : Finset ℕ) (g : ℕ → Finset ℤ),
          ∑ n ∈ I.biUnion g, fS n ≤ ∑ ℓ ∈ I, ∑ n ∈ g ℓ, fS n := by
        intro I g
        classical
        induction I using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha]
          have hunion : ∑ n ∈ g a ∪ s.biUnion g, fS n ≤
              (∑ n ∈ g a, fS n) + ∑ n ∈ s.biUnion g, fS n := by
            have := Finset.sum_union_inter (s₁ := g a) (s₂ := s.biUnion g) (f := fS)
            have hinter : 0 ≤ ∑ n ∈ g a ∩ s.biUnion g, fS n :=
              Finset.sum_nonneg fun n _ => hfS_nn n
            linarith
          linarith
      exact (Finset.sum_le_sum_of_subset_of_nonneg hcover_S fun n _ _ => hfS_nn n).trans
        (hbiUnion_le _ _)
    have hshell_each : ∀ ℓ ∈ Finset.Ico k_lo k_hi,
        ∑ n ∈ Finset.Ico ((2 ^ ℓ : ℕ) : ℤ) (2 * ((2 ^ ℓ : ℕ) : ℤ)), fS n ≤
          (C_w / Real.log u) * C_base0 * (Y : ℝ) ^ (-h) := by
      intro ℓ hℓ
      have hℓ_lt : ℓ < k_hi := (Finset.mem_Ico.mp hℓ).2
      have hℓ_le : ℓ ≤ Nat.log 2 flHi := Nat.lt_succ_iff.mp hℓ_lt
      let X' : ℕ := 2 ^ ℓ
      have hX'1 : 1 ≤ X' := Nat.one_le_pow ℓ 2 (by decide)
      have hX'_pos : (0 : ℝ) < (X' : ℝ) := by exact_mod_cast (by omega : 0 < X')
      have hX'_le_uα2 : (X' : ℝ) ≤ u ^ (α ^ (2 : ℕ)) := by
        have h1 : 2 ^ ℓ ≤ 2 ^ (Nat.log 2 flHi) := Nat.pow_le_pow_right (by decide) hℓ_le
        have h2 : 2 ^ (Nat.log 2 flHi) ≤ flHi := Nat.pow_log_le_self 2 (by omega)
        have h3 : (X' : ℝ) ≤ (flHi : ℝ) := by exact_mod_cast h1.trans h2
        exact h3.trans (Nat.floor_le (by positivity))
      have hX'_le_Z2 : (X' : ℝ) ≤ Z ^ (α ^ (2 : ℕ)) := hX'_le_uα2.trans huα2_le_Z2
      have hdead_le : ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊ ≤ ⌈C_fin * Real.log (2 * u)⌉₊ := by
        have hlog_4X' : Real.log (4 * (X' : ℝ)) ≤ max 2 (α ^ (2 : ℕ)) * Real.log (2 * u) := by
          have hlog_4u : Real.log (4 * u ^ (α ^ (2 : ℕ))) = 2 * Real.log 2 + α ^ (2 : ℕ) * Real.log u := by
            rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hu_pos _).ne',
              show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_rpow hu_pos]
            norm_num
          have hlog_2u : Real.log (2 * u) = Real.log 2 + Real.log u :=
            Real.log_mul (by norm_num) hu_pos.ne'
          calc Real.log (4 * (X' : ℝ))
              ≤ Real.log (4 * u ^ (α ^ (2 : ℕ))) :=
                Real.log_le_log (by positivity) (by linarith)
            _ = 2 * Real.log 2 + α ^ (2 : ℕ) * Real.log u := hlog_4u
            _ ≤ max 2 (α ^ (2 : ℕ)) * Real.log 2 + max 2 (α ^ (2 : ℕ)) * Real.log u :=
                add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hln2_pos.le)
                  (mul_le_mul_of_nonneg_right (le_max_right _ _) hlogu_pos.le)
            _ = max 2 (α ^ (2 : ℕ)) * Real.log (2 * u) := by rw [hlog_2u]; ring
        have hreal : ε⁻¹ * Real.logb 2 (4 * (X' : ℝ)) ≤ C_fin * Real.log (2 * u) := by
          unfold Real.logb; dsimp only [C_fin]
          have h1 : ε⁻¹ * (Real.log (4 * (X' : ℝ)) / Real.log 2) =
              (ε⁻¹ / Real.log 2) * Real.log (4 * (X' : ℝ)) := by ring
          have h2 : max 2 (α ^ (2 : ℕ)) * ε⁻¹ / Real.log 2 * Real.log (2 * u) =
              (ε⁻¹ / Real.log 2) * (max 2 (α ^ (2 : ℕ)) * Real.log (2 * u)) := by ring
          rw [h1, h2]
          exact mul_le_mul_of_nonneg_left hlog_4X' (by positivity)
        have hfl : (⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊ : ℝ) ≤
            (⌈C_fin * Real.log (2 * u)⌉₊ : ℝ) :=
          (Nat.floor_le (mul_nonneg (inv_nonneg.mpr hε.le)
            (Real.logb_nonneg (by norm_num) (by
              have : (1 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'1
              linarith)))).trans (hreal.trans (Nat.le_ceil _))
        exact_mod_cast hfl
      have hterm_le : ∀ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
          fS n ≤ @ite ℝ (staysAbove T Y ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊ n)
            (Classical.propDecidable _) (C_w / ((X' : ℝ) * Real.log u)) 0 := by
        intro n hn
        have hn_ge_X' : (X' : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
        dsimp only [fS]
        by_cases hmem : n ∈ suppS (u ^ α)
        · rw [ite_eq_left hmem]
          by_cases hst : staysAbove T Y ⌈C_fin * Real.log (2 * u)⌉₊ n
          · rw [ite_eq_left hst]
            have hst_fl : staysAbove T Y ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊ n :=
              fun j hj => hst j (le_trans hj hdead_le)
            rw [ite_eq_left hst_fl]
            exact (hwS_bound u hu_gt hu_le n hmem).trans
              (div_le_div_of_nonneg_left hC_w (mul_pos hX'_pos hlogu_pos)
                (mul_le_mul_of_nonneg_right hn_ge_X' hlogu_pos.le))
          · rw [ite_eq_right hst]
            split_ifs
            · exact div_nonneg hC_w (mul_pos hX'_pos hlogu_pos).le
            · exact le_rfl
        · rw [ite_eq_right hmem]
          split_ifs
          · exact div_nonneg hC_w (mul_pos hX'_pos hlogu_pos).le
          · exact le_rfl
      have hsum_filt : ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
            @ite ℝ (staysAbove T Y ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊ n)
              (Classical.propDecidable _) (C_w / ((X' : ℝ) * Real.log u)) 0 =
          (((@Finset.filter ℤ (staysAbove T Y ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊)
              (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) *
            (C_w / ((X' : ℝ) * Real.log u)) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      calc ∑ n ∈ Finset.Ico ((2 ^ ℓ : ℕ) : ℤ) (2 * ((2 ^ ℓ : ℕ) : ℤ)), fS n
          ≤ ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
              @ite ℝ (staysAbove T Y ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊ n)
                (Classical.propDecidable _) (C_w / ((X' : ℝ) * Real.log u)) 0 :=
            Finset.sum_le_sum hterm_le
        _ = (((@Finset.filter ℤ (staysAbove T Y ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊)
                (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) *
              (C_w / ((X' : ℝ) * Real.log u)) := hsum_filt
        _ ≤ (C_base0 * (X' : ℝ) * (Y : ℝ) ^ (-h)) * (C_w / ((X' : ℝ) * Real.log u)) :=
            mul_le_mul_of_nonneg_right (hfin_Cbase0 X' hX'1 hX'_le_Z2) (by positivity)
        _ = (C_w / Real.log u) * C_base0 * (Y : ℝ) ^ (-h) := by
            field_simp [hX'_pos.ne', hlogu_pos.ne']
    have hcard_shells : (((Finset.Ico k_lo k_hi).card : ℕ) : ℝ) ≤
        ((α ^ (2 : ℕ) - α) / Real.log 2 + 2 * α) * Real.log u := by
      have hcard_eq : (Finset.Ico k_lo k_hi).card = k_hi - k_lo := Nat.card_Ico k_lo k_hi
      rw [hcard_eq]
      have h1_log : ((Nat.log 2 flHi : ℕ) : ℝ) * Real.log 2 ≤ α ^ (2 : ℕ) * Real.log u := by
        have hp : (2 : ℝ) ^ (Nat.log 2 flHi) ≤ u ^ (α ^ (2 : ℕ)) := by
          have h1 : (2 ^ (Nat.log 2 flHi) : ℕ) ≤ flHi := Nat.pow_log_le_self 2 (by omega)
          exact (by exact_mod_cast h1 : (2 : ℝ) ^ (Nat.log 2 flHi) ≤ (flHi : ℝ)).trans
            (Nat.floor_le (by positivity))
        have hl := Real.log_le_log (by positivity) hp
        rwa [Real.log_pow, Real.log_rpow hu_pos] at hl
      have h2_log : α * Real.log u < ((k_lo + 1 : ℕ) : ℝ) * Real.log 2 := by
        have hp : u ^ α < (2 : ℝ) ^ (k_lo + 1) := by
          have hlt1 : u ^ α < (flLo : ℝ) + 1 := Nat.lt_floor_add_one (u ^ α)
          have hlt2 : flLo + 1 ≤ 2 ^ (k_lo + 1) := Nat.lt_pow_succ_log_self (by decide) flLo
          exact lt_of_lt_of_le hlt1 (by exact_mod_cast hlt2)
        have hl := Real.log_lt_log (Real.rpow_pos_of_pos hu_pos α) hp
        rwa [Real.log_rpow hu_pos, Real.log_pow] at hl
      have hdiff_nat : ((k_hi - k_lo : ℕ) : ℝ) = ((Nat.log 2 flHi : ℕ) : ℝ) - (k_lo : ℝ) + 1 := by
        have hk_sub : k_hi - k_lo = (Nat.log 2 flHi - k_lo) + 1 := by dsimp only [k_hi]; omega
        rw [hk_sub, Nat.cast_add, Nat.cast_sub hk_le, Nat.cast_one]
      have hmul_log2 : ((k_hi - k_lo : ℕ) : ℝ) * Real.log 2 ≤
          (α ^ (2 : ℕ) - α) * Real.log u + 2 * Real.log 2 := by
        rw [hdiff_nat]
        have h2' : α * Real.log u < ((k_lo : ℝ) + 1) * Real.log 2 := by
          rwa [Nat.cast_add, Nat.cast_one] at h2_log
        linarith
      have hdiv := (le_div_iff₀ hln2_pos).mpr hmul_log2
      have h2le : (2 : ℝ) ≤ 2 * α * Real.log u := by linarith
      calc ((k_hi - k_lo : ℕ) : ℝ)
          ≤ ((α ^ (2 : ℕ) - α) * Real.log u + 2 * Real.log 2) / Real.log 2 := hdiv
        _ = (α ^ (2 : ℕ) - α) / Real.log 2 * Real.log u + 2 := by
            field_simp [hln2_pos.ne']
        _ ≤ (α ^ (2 : ℕ) - α) / Real.log 2 * Real.log u + 2 * α * Real.log u := by linarith
        _ = ((α ^ (2 : ℕ) - α) / Real.log 2 + 2 * α) * Real.log u := by ring
    have hcoeff_le : C_w * ((α ^ (2 : ℕ) - α) / Real.log 2 + 2 * α) * C_base0 ≤ C_base :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hC_base0_nn
    calc ∑ n ∈ suppS (u ^ α),
          @ite ℝ (staysAbove T Y ⌈C_fin * Real.log (2 * u)⌉₊ n) (Classical.propDecidable _)
            (wS (u ^ α) n) 0
        ≤ ∑ ℓ ∈ Finset.Ico k_lo k_hi,
            ∑ n ∈ Finset.Ico ((2 ^ ℓ : ℕ) : ℤ) (2 * ((2 ^ ℓ : ℕ) : ℤ)), fS n := hsum_le_biUnion
      _ ≤ ∑ _ℓ ∈ Finset.Ico k_lo k_hi, ((C_w / Real.log u) * C_base0 * (Y : ℝ) ^ (-h)) :=
          Finset.sum_le_sum hshell_each
      _ = (((Finset.Ico k_lo k_hi).card : ℕ) : ℝ) * ((C_w / Real.log u) * C_base0 * (Y : ℝ) ^ (-h)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((α ^ (2 : ℕ) - α) / Real.log 2 + 2 * α) * Real.log u) *
            ((C_w / Real.log u) * C_base0 * (Y : ℝ) ^ (-h)) :=
          mul_le_mul_of_nonneg_right hcard_shells
            (mul_nonneg (mul_nonneg (div_nonneg hC_w hlogu_pos.le) hC_base0_nn)
              (Real.rpow_pos_of_pos hY_pos (-h)).le)
      _ = (C_w * ((α ^ (2 : ℕ) - α) / Real.log 2 + 2 * α) * C_base0) * (Y : ℝ) ^ (-h) := by
          field_simp [hlogu_pos.ne']
      _ ≤ C_base * (Y : ℝ) ^ (-h) :=
          mul_le_mul_of_nonneg_right hcoeff_le (Real.rpow_pos_of_pos hY_pos (-h)).le
  exact (conditional_scale_tower_transfer T hY hα hD hC_step hC_TV hC_late hC_H
    hC_fin_nn hC_base_nn hc_late hh hη hhD hYZ suppS wS hwS_nn
    hTV hNarrow hLateS hLateH hFinShell hBaseS).2

end CollatzBarriers

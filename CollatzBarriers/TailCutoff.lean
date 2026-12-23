/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers.Defs
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# One-Window Tail-Cutoff Exponent Arithmetic & Deadline Obstructions

This module formalizes the exact exponent-comparison and deadline-obstruction theorems of
Paper 4 (*Uniform First-Landing Transport, Quantitative Band Transfer, and Structural Obstructions
Beyond Two Windows*, Propositions 3, 4, and 6, and Theorems 1(b)–(c), 5(b), and 14(a)), proving
without `native_decide` or `sorry`:

1. **Classical Lagarias one-window saving `σ_* = 1 - H_2(log_3 2)` and `1.2 · σ_* > 0.055`:**
   - Binary entropy `H_2(p) = -p log_2 p - (1 - p) log_2 (1 - p)` is strictly decreasing on `(1/2, 1)`
     (`binaryEntropy_strictAntiOn_half_one`, proved via Mean Value Theorem).
   - Pure-`Nat` power bound `3^{63} < 2^{100}` proves `63/100 < log_3 2 < 1`, and
     `100^{1000} < 2^{951} · 63^{630} · 37^{370}` proves `H_2(63/100) < 951/1000`,
     hence `σ_* = 1 - H_2(log_3 2) > 49/1000` and **`(6/5) · σ_* > 55/1000`** (`1.2 · σ_* > 0.055`)!
2. **Decimal Ouroboros fixed-tilt `t = 27/250` row-ratio bound `R`, reverse-kernel stationarity, and `(102/100)(-log_2 R) > 0.0052334`:**
   - Self-contained `t = 27/250` 5-chart row-ratio certificate (Proposition 3):
     all 5 odd-digit `250`-th power ceilings verify every row ratio of `N_{27/250}` on `barrierVec` is
     `≤ R = 4811771190836044491 / 4829054255000000000`, and `8 · R_num^{580} < R_den^{580}` proves
     `-log_2 R > 3/580`, hence **`(102/100) · (-log_2 R) > 52334 / 10^7`** (global spectral
     pressure minimization `ρ ≤ R` over all real tilts `t` and positive test vectors `w` is
     unconditionally proved in `CollatzBarriers.decimal_unconditional_perron_deadline_wall`).
   - Exact 5-chart stationary measure `π = (5, 3, 1, 4, 2)/15`, reverse-kernel stochasticity
     `∑_{s → u} π_s / (2 π_u) = 1`, and 9-step loop additive-difference `lcm(320, 100, 200, 800, 400) = 1600`
     (`decimal_reverse_kernel_stationary`, Proposition 4).
   - Classical 14-bit shell rounding and `K = 2^{40}` constant-absorption arithmetic
     (`classical_shell_rounding_certificates`, Proposition 6).
3. **Avoid-five one-window vs two-window benchmark comparison (`avoidFive_exponent_vs_half_floor`):**
   - Lean checks only `220866 / (2 · 10^6) < 1069/5000 < 220867/10^6` between quoted benchmark
     values (self-collision floor `σ_*/2`, two-window and one-window exponents); it does not
     prove that these numbers equal those quantities.
4. **One-Sided Deadline & Sublinear-Clock Partner Obstructions (Theorem 14(a)):**
   - For ANY shortcut map satisfying `x ≤ 2 · T(x)` (even/odd halving lower bound) and `T(x) ≤ 5x`
     (upper growth cap on both classical Collatz and decimal Ouroboros):
     - Any start `n` reaching `T^k(n) ≥ 2^q · n` automatically satisfies `T^{k+i}(n) ≥ 2^{q-i} · n`
       for all `0 ≤ i ≤ q` (regardless of high bits!).
     - Every smaller partner `m < n` satisfies `T^j(m) < 2^{3H} · n` for every `0 ≤ j ≤ H`
       (since `5 < 8 = 2^3`), so no value `≥ 2^{3H} · n` occurs in the first `H` steps
       (time zero included) of a smaller start `m < n`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace CollatzBarriers

/-! ## 1. Classical Lagarias Entropy `H_2(log_3 2)` and `1.2 · σ_* > 0.055` -/

/-- `binaryEntropy` is strictly decreasing on `(1/2, 1)` (derivative `log_2((1 - p) / p) < 0`). -/
theorem binaryEntropy_strictAntiOn_half_one {p q : ℝ}
    (hp : 1 / 2 < p) (hpq : p < q) (hq : q < 1) :
    binaryEntropy q < binaryEntropy p := by
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hderiv : ∀ x ∈ Set.Icc p q,
      HasDerivAt binaryEntropy (Real.log ((1 - x) / x) / Real.log 2) x := by
    intro x hx
    have hx0 : 0 < x := by linarith [hx.1]
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have h1 : HasDerivAt (fun t => t * Real.log t) (1 * Real.log x + x * x⁻¹) x :=
      (hasDerivAt_id x).mul (Real.hasDerivAt_log hx0.ne')
    have h2 : HasDerivAt (fun t => (1 - t) * Real.log (1 - t))
        ((-1) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x))) x := by
      have hsub : HasDerivAt (fun t => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
      have hlog : HasDerivAt (fun t => Real.log (1 - t)) ((-1) / (1 - x)) x := hsub.log hx1.ne'
      exact hsub.mul hlog
    have hsum : HasDerivAt (fun t => -((t * Real.log t + (1 - t) * Real.log (1 - t)) / Real.log 2))
        (-(((1 * Real.log x + x * x⁻¹) + ((-1) * Real.log (1 - x) + (1 - x) * ((-1) / (1 - x)))) /
          Real.log 2)) x := ((h1.add h2).div_const (Real.log 2)).neg
    have hfun_eq : (fun t => -((t * Real.log t + (1 - t) * Real.log (1 - t)) / Real.log 2)) =
        binaryEntropy := by
      ext t; unfold binaryEntropy Real.logb; ring
    rw [hfun_eq] at hsum
    convert hsum using 1
    rw [Real.log_div hx1.ne' hx0.ne', mul_inv_cancel₀ hx0.ne', mul_div_cancel₀ (-1) hx1.ne']
    ring
  have hcont : ContinuousOn binaryEntropy (Set.Icc p q) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hmvt := exists_hasDerivAt_eq_slope binaryEntropy
    (fun x => Real.log ((1 - x) / x) / Real.log 2) hpq hcont
    (fun x hx => hderiv x ⟨hx.1.le, hx.2.le⟩)
  obtain ⟨c, ⟨hpc, hcq⟩, hslope⟩ := hmvt
  have hc_half : 1 / 2 < c := lt_trans hp hpc
  have hc1 : c < 1 := lt_trans hcq hq
  have hfrac_lt : (1 - c) / c < 1 := by
    rw [div_lt_one (by linarith)]; linarith
  have hfrac_pos : 0 < (1 - c) / c := div_pos (by linarith) (by linarith)
  have hlog_neg : Real.log ((1 - c) / c) < 0 := Real.log_neg hfrac_pos hfrac_lt
  have hderiv_neg : Real.log ((1 - c) / c) / Real.log 2 < 0 :=
    div_neg_of_neg_of_pos hlog_neg hln2_pos
  have hdiv_neg : (binaryEntropy q - binaryEntropy p) / (q - p) < 0 := hslope ▸ hderiv_neg
  have hqp : 0 < q - p := sub_pos.mpr hpq
  have hsub_neg : binaryEntropy q - binaryEntropy p < 0 := by
    simpa using (div_lt_iff₀ hqp).mp hdiv_neg
  linarith only [hsub_neg]

/-- **Classical Lagarias One-Window Saving Bound (`σ_* = 1 - H_2(log_3 2)`):**
1. `63 / 100 < Real.logb 3 2 < 1` (from `3^{63} < 2^{100}` and `2 < 3`);
2. `binaryEntropy (63 / 100) < 951 / 1000` (from `100^{1000} < 2^{951} · 63^{630} · 37^{370}`);
3. Therefore `σ_* := 1 - binaryEntropy (Real.logb 3 2) > 49 / 1000`, and
   **`(6 / 5) · σ_* > 55 / 1000`** (`1.2 · σ_* > 0.055`, comparing the one-window Lagarias rate
   against the classical two-window `0.055` saving)! -/
theorem classical_sigma_star_numeric_bounds :
    let σStar : ℝ := 1 - binaryEntropy (Real.logb 3 2)
    (63 : ℝ) / 100 < Real.logb 3 2 ∧
    Real.logb 3 2 < 1 ∧
    (49 : ℝ) / 1000 < σStar ∧
    (55 : ℝ) / 1000 < (6 / 5 : ℝ) * σStar := by
  intro σStar
  have hln3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp_lo : (63 : ℝ) / 100 < Real.logb 3 2 := by
    unfold Real.logb
    rw [div_lt_div_iff₀ (by norm_num) hln3_pos]
    have hnat : 3 ^ 63 < 2 ^ 100 := by decide +kernel
    have hpow : (3 : ℝ) ^ (63 : ℕ) < (2 : ℝ) ^ (100 : ℕ) := by exact_mod_cast hnat
    have hlog := Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    push_cast at hlog; linarith only [hlog]
  have hp_hi : Real.logb 3 2 < 1 := by
    unfold Real.logb
    rw [div_lt_one hln3_pos]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have hH63 : binaryEntropy (63 / 100 : ℝ) < 951 / 1000 := by
    unfold binaryEntropy Real.logb
    have hnat : 100 ^ 1000 < 2 ^ 951 * 63 ^ 630 * 37 ^ 370 := by decide +kernel
    have hr : (100 : ℝ) ^ (1000 : ℕ) <
        (2 : ℝ) ^ (951 : ℕ) * (63 : ℝ) ^ (630 : ℕ) * (37 : ℝ) ^ (370 : ℕ) := by
      exact_mod_cast hnat
    have hlog := Real.log_lt_log (by positivity) hr
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow, Real.log_pow] at hlog
    have hsub : (1 : ℝ) - 63 / 100 = 37 / 100 := by norm_num
    rw [hsub, Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num)]
    have hcomb : -((63 / 100 : ℝ) * ((Real.log 63 - Real.log 100) / Real.log 2) +
        (37 / 100 : ℝ) * ((Real.log 37 - Real.log 100) / Real.log 2)) =
        (1000 * Real.log 100 - 630 * Real.log 63 - 370 * Real.log 37) / (1000 * Real.log 2) := by
      field_simp [hln2_pos.ne']; ring
    rw [hcomb, div_lt_iff₀ (by positivity)]
    push_cast at hlog
    linarith only [hlog]
  have hH_lt : binaryEntropy (Real.logb 3 2) < binaryEntropy (63 / 100 : ℝ) :=
    binaryEntropy_strictAntiOn_half_one (by norm_num) hp_lo hp_hi
  have hsig : (49 : ℝ) / 1000 < σStar := by
    dsimp [σStar]; linarith only [hH_lt, hH63]
  refine ⟨hp_lo, hp_hi, hsig, ?_⟩
  linarith only [hsig]

/-! ## 2. Decimal Ouroboros Fixed-Tilt Row Ratios (`t = 27 / 250`) and `(102 / 100) · (-log_2 R) > 0.0052334` -/

/-- Pure-kernel verification of the `t = 27 / 250` decimal record-concentration certificate
(`barrier.md`): all 5 `250`-th power ceilings, all 5 Perron row ratios `≤ R`, and `8 R^{580} < 1`. -/
theorem decimal_barrier_t27_250_nat_ok :
    (∀ c : Fin 5, (decDigit c) ^ 27 * (10 ^ 10) ^ 250 ≤ (barrierCeil10 c) ^ 250 * 2 ^ 27) ∧
    (∀ c : Fin 5,
      (barrierCeil10 ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ 3)⟩ * barrierVec (decEvenChart c) +
        barrierCeil10 c * barrierVec (decOddChart c)) * barrierRDen ≤
      barrierRNum * (2 * 10 ^ 10 * barrierVec c)) ∧
    8 * barrierRNum ^ 580 < barrierRDen ^ 580 := by
  decide +kernel

/-- **Decimal Fixed-Tilt Row Ratios and Scaled `-log_2 R` Bound (Paper 4, Proposition 3):**
From the certified 5-chart row-ratio upper bound `R = 4811771190836044491 / 4829054255000000000`
at the fixed tilt `t = 27 / 250`:
1. Every chart row ratio of `N_{27 / 250}` on `barrierVec` is `≤ R`;
2. `3 / 580 < -Real.logb 2 R`;
3. Therefore **`(102 / 100) · (-Real.logb 2 R) > 52334 / 10^7`**.
This theorem certifies the fixed-tilt `t = 27 / 250` numerical bound only; the global
positive-test-vector spectral pressure bound `ρ ≤ R` and its specialization to
`R = barrierRNum / barrierRDen` are proved in `CollatzBarriers.decimal_unconditional_perron_deadline_wall`
(`CollatzBarriers/Thm14Obstructions.lean`). -/
theorem decimal_perron_rows_and_scaled_log_R_bounds :
    (∀ c : Fin 5,
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(27 / 250 : ℝ)) * (barrierVec (decEvenChart c) : ℝ) +
        ((decDigit c : ℝ) / 2) ^ (27 / 250 : ℝ) * (barrierVec (decOddChart c) : ℝ)) /
        (barrierVec c : ℝ) ≤ (barrierRNum : ℝ) / (barrierRDen : ℝ)) ∧
    (3 : ℝ) / 580 < -Real.logb 2 ((barrierRNum : ℝ) / (barrierRDen : ℝ)) ∧
    (52334 : ℝ) / 10 ^ 7 < (102 / 100 : ℝ) * (-Real.logb 2 ((barrierRNum : ℝ) / (barrierRDen : ℝ))) := by
  have hceil_real : ∀ c : Fin 5,
      ((decDigit c : ℝ) / 2) ^ (27 / 250 : ℝ) ≤ (barrierCeil10 c : ℝ) / 10 ^ 10 := by
    intro c
    have hd_pos : (0 : ℝ) < (decDigit c : ℝ) := by unfold decDigit; fin_cases c <;> norm_num
    have hpow : (((decDigit c : ℝ) / 2) ^ (27 / 250 : ℝ)) ^ (250 : ℕ) ≤
        ((barrierCeil10 c : ℝ) / 10 ^ 10) ^ (250 : ℕ) := by
      rw [← Real.rpow_natCast _ 250, ← Real.rpow_mul (by positivity)]
      have h250 : (27 / 250 : ℝ) * (250 : ℕ) = (27 : ℕ) := by norm_num
      rw [h250, Real.rpow_natCast, div_pow, div_pow,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hr : (((decDigit c) ^ 27 * (10 ^ 10) ^ 250 : ℕ) : ℝ) ≤
          (((barrierCeil10 c) ^ 250 * 2 ^ 27 : ℕ) : ℝ) := by
        exact_mod_cast decimal_barrier_t27_250_nat_ok.1 c
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
      exact hr
    exact le_of_pow_le_pow_left₀ (by decide : 250 ≠ 0) (by unfold barrierCeil10; positivity) hpow
  have hrow_all : ∀ c : Fin 5,
      (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(27 / 250 : ℝ)) * (barrierVec (decEvenChart c) : ℝ) +
        ((decDigit c : ℝ) / 2) ^ (27 / 250 : ℝ) * (barrierVec (decOddChart c) : ℝ)) /
        (barrierVec c : ℝ) ≤ (barrierRNum : ℝ) / (barrierRDen : ℝ) := by
    intro c
    have hvc : (0 : ℝ) < (barrierVec c : ℝ) := by unfold barrierVec; fin_cases c <;> norm_num
    have hve : (0 : ℝ) ≤ (barrierVec (decEvenChart c) : ℝ) := Nat.cast_nonneg _
    have hvo : (0 : ℝ) ≤ (barrierVec (decOddChart c) : ℝ) := Nat.cast_nonneg _
    have hce1 : (2 : ℝ) ^ (-(27 / 250 : ℝ)) ≤ (barrierCeil10 ⟨1, by decide⟩ : ℝ) / 10 ^ 10 := by
      have h := hceil_real ⟨1, by decide⟩
      have h1 : ((decDigit ⟨1, by decide⟩ : ℝ) / 2) = (2 : ℝ)⁻¹ := by unfold decDigit; norm_num
      rw [h1, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num)] at h
      exact h
    have hcec := hceil_real c
    have hnum_le :
        (2 : ℝ) ^ (-(27 / 250 : ℝ)) * (barrierVec (decEvenChart c) : ℝ) +
          ((decDigit c : ℝ) / 2) ^ (27 / 250 : ℝ) * (barrierVec (decOddChart c) : ℝ) ≤
        ((barrierCeil10 ⟨1, by decide⟩ : ℝ) / 10 ^ 10) * (barrierVec (decEvenChart c) : ℝ) +
          ((barrierCeil10 c : ℝ) / 10 ^ 10) * (barrierVec (decOddChart c) : ℝ) :=
      add_le_add (mul_le_mul_of_nonneg_right hce1 hve) (mul_le_mul_of_nonneg_right hcec hvo)
    have hstep1 :
        (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(27 / 250 : ℝ)) * (barrierVec (decEvenChart c) : ℝ) +
          ((decDigit c : ℝ) / 2) ^ (27 / 250 : ℝ) * (barrierVec (decOddChart c) : ℝ)) /
          (barrierVec c : ℝ) ≤
        (1 / 2 : ℝ) * (((barrierCeil10 ⟨1, by decide⟩ : ℝ) / 10 ^ 10) * (barrierVec (decEvenChart c) : ℝ) +
          ((barrierCeil10 c : ℝ) / 10 ^ 10) * (barrierVec (decOddChart c) : ℝ)) /
          (barrierVec c : ℝ) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum_le (by norm_num)) hvc.le
    have hstep2 :
        (1 / 2 : ℝ) * (((barrierCeil10 ⟨1, by decide⟩ : ℝ) / 10 ^ 10) * (barrierVec (decEvenChart c) : ℝ) +
          ((barrierCeil10 c : ℝ) / 10 ^ 10) * (barrierVec (decOddChart c) : ℝ)) /
          (barrierVec c : ℝ) ≤ (barrierRNum : ℝ) / (barrierRDen : ℝ) := by
      have hden_pos : (0 : ℝ) < (barrierRDen : ℝ) := by unfold barrierRDen; norm_num
      rw [div_le_div_iff₀ hvc hden_pos]
      have hr : (((barrierCeil10 ⟨1, by decide⟩ * barrierVec (decEvenChart c) +
          barrierCeil10 c * barrierVec (decOddChart c)) * barrierRDen : ℕ) : ℝ) ≤
          ((barrierRNum * (2 * 10 ^ 10 * barrierVec c) : ℕ) : ℝ) := by
        exact_mod_cast decimal_barrier_t27_250_nat_ok.2.1 c
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
      have hscale : (0 : ℝ) < 2 * 10 ^ 10 := by norm_num
      apply le_of_mul_le_mul_right _ hscale
      have hl : (1 / 2 : ℝ) * (((barrierCeil10 ⟨1, by decide⟩ : ℝ) / 10 ^ 10) *
          (barrierVec (decEvenChart c) : ℝ) +
          ((barrierCeil10 c : ℝ) / 10 ^ 10) * (barrierVec (decOddChart c) : ℝ)) *
          (barrierRDen : ℝ) * (2 * 10 ^ 10) =
          ((barrierCeil10 ⟨1, by decide⟩ : ℝ) * (barrierVec (decEvenChart c) : ℝ) +
            (barrierCeil10 c : ℝ) * (barrierVec (decOddChart c) : ℝ)) * (barrierRDen : ℝ) := by ring
      have hr' : (barrierRNum : ℝ) * (barrierVec c : ℝ) * (2 * 10 ^ 10) =
          (barrierRNum : ℝ) * (2 * 10 ^ 10 * (barrierVec c : ℝ)) := by ring
      rw [hl, hr']; exact hr
    exact hstep1.trans hstep2
  have hlogR : (3 : ℝ) / 580 < -Real.logb 2 ((barrierRNum : ℝ) / (barrierRDen : ℝ)) := by
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hRnum : (0 : ℝ) < (barrierRNum : ℝ) := by unfold barrierRNum; norm_num
    have hRden : (0 : ℝ) < (barrierRDen : ℝ) := by unfold barrierRDen; norm_num
    have hr : ((8 * barrierRNum ^ 580 : ℕ) : ℝ) < ((barrierRDen ^ 580 : ℕ) : ℝ) := by
      exact_mod_cast decimal_barrier_t27_250_nat_ok.2.2
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hr
    have hlog := Real.log_lt_log (by positivity) hr
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_pow] at hlog
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow]; norm_num
    rw [h8] at hlog
    unfold Real.logb
    rw [Real.log_div hRnum.ne' hRden.ne', ← neg_div, lt_div_iff₀ hln2_pos]
    push_cast at hlog
    linarith only [hlog]
  refine ⟨hrow_all, hlogR, ?_⟩
  linarith only [hlogR]

/-- **5-Chart Stationary Balance and Reverse-Kernel Stochasticity (Paper 4, Proposition 4):**
1. `∑_{c : Fin 5} π_c = 1` (`5 + 3 + 1 + 4 + 2 = 15`);
2. For EVERY chart `u ∈ Fin 5`, the incoming stationary mass from even and odd transitions
   satisfies `∑_{s : even(s) = u} π_s + ∑_{s : odd(s) = u} π_s = 2 π_u`, so the edge-supported
   reverse kernel `P^*(u, s)` (`decReverseKernel u s`), equal to `π_s / (2 π_u)` on genuine
   reverse edges (`decEvenChart s = u ∨ decOddChart s = u`) and `0` on non-edges (such as `(0, 1)`),
   is exact row-stochastic on every chart;
3. The five 9-step loop additive differences `(320, 100, 200, 800, 400)` have exact least common multiple `1600`. -/
theorem decimal_reverse_kernel_stationary :
    (∑ c : Fin 5, (decStationaryNum c : ℚ) / 15) = 1 ∧
    (∀ u : Fin 5,
      (∑ s : Fin 5, ((if decEvenChart s = u then (decStationaryNum s : ℚ) else 0) +
        (if decOddChart s = u then (decStationaryNum s : ℚ) else 0))) /
        (2 * (decStationaryNum u : ℚ)) = 1) ∧
    Nat.lcm 320 (Nat.lcm 100 (Nat.lcm 200 (Nat.lcm 800 400))) = 1600 := by
  refine ⟨by rw [Fin.sum_univ_five]; norm_num [decStationaryNum],
    fun u => by fin_cases u <;> rw [Fin.sum_univ_five] <;>
      norm_num [decStationaryNum, decEvenChart, decOddChart, decDigit],
    by decide⟩

/-- **Classical Shell Rounding & Absorption Arithmetic (Paper 4, Proposition 6):**
Exact pure-kernel verification of the rational inequalities governing the independent classical
14-bit shell rounding audit, band ratio transfer, and `K = 2^{40}` constant absorption:
- `13 · 2^{84} + 2^{98} < 2^{99}` and `2^{99} · 2^{28} < (2^{64})^2`;
- `(9 / 5)^8 < 2^7`, equivalently `9^8 < 5^8 · 2^7`, and `1/2 + 9/4 + 9/4 = 5`;
- `150801 / 49597 < 3041 / 1000` and `(3041 / 1000) · (94995558 / 10^8) < (306 / 100) · (94476 / 10^5)`;
- `65 + 3 · 41 = 188`, `188 < 439804 / 100`, and `439804 / 100 < (4 / 10^9) · 2^{40}`. -/
theorem classical_shell_rounding_certificates :
    (13 * 2 ^ 84 + 2 ^ 98 < 2 ^ 99 ∧ 2 ^ 99 * 2 ^ 28 < (2 ^ 64) ^ 2) ∧
    (((9 : ℚ) / 5) ^ 8 < 2 ^ 7 ∧ 9 ^ 8 < 5 ^ 8 * 2 ^ 7 ∧ (1 / 2 : ℚ) + 9 / 4 + 9 / 4 = 5) ∧
    ((150801 : ℚ) / 49597 < 3041 / 1000 ∧
      (3041 : ℚ) / 1000 * (94995558 / 10 ^ 8) < (306 / 100) * (94476 / 10 ^ 5)) ∧
    (65 + 3 * 41 = 188 ∧ (188 : ℚ) < 439804 / 100 ∧
      (439804 : ℚ) / 100 < (4 / 10 ^ 9 : ℚ) * 2 ^ 40) := by
  refine ⟨⟨by decide, by decide⟩, ⟨by norm_num, by decide, by norm_num⟩,
    ⟨by norm_num, by norm_num⟩, ⟨by decide, by norm_num, by norm_num⟩⟩

/-- **Avoid-Five One-Window vs Two-Window Comparison (`avoid-five-two-window/README.md`):**
The quoted values satisfy `220866 / (2 · 10^6) < 1069/5000 < 220867/10^6` (self-collision floor `σ_5 / 2`, two-window
and one-window exponents). Lean compares the numbers only; it does not prove they equal those quantities. -/
theorem avoidFive_exponent_vs_half_floor :
    (220866 : ℚ) / (2 * 10 ^ 6) < 1069 / 5000 ∧
    (1069 : ℚ) / 5000 < 220867 / 10 ^ 6 := by
  norm_num

/-! ## 3. One-Sided Deadline & Sublinear-Clock Partner Obstructions -/

/-- **Deadline Halving-Buffer Lemma (`symbolic-window-entropy.md`):**
For ANY map `T : ℕ → ℕ` obeying `x ≤ 2 · T(x)` (every step loses at most one bit),
if `T^[k](n) ≥ 2^q · n`, then for EVERY `0 ≤ i ≤ q`, `T^[k + i](n) ≥ n` — regardless of
what high bits follow step `k`! -/
theorem halving_buffer_preserves_height (T : ℕ → ℕ)
    (hstep : ∀ x : ℕ, x ≤ 2 * T x) (n k q : ℕ)
    (hbuf : 2 ^ q * n ≤ T^[k] n) :
    ∀ i ≤ q, 2 ^ (q - i) * n ≤ T^[k + i] n := by
  intro i hi
  induction i with
  | zero => simpa using hbuf
  | succ i ih =>
      have hprev := ih (by omega)
      have h2 := hstep (T^[k + i] n)
      have hpow : 2 ^ (q - i) = 2 * 2 ^ (q - (i + 1)) := by
        have : q - i = (q - (i + 1)) + 1 := by omega
        rw [this, pow_succ']
      rw [show k + (i + 1) = (k + i) + 1 by omega, Function.iterate_succ_apply']
      rw [hpow] at hprev
      have : 2 * (2 ^ (q - (i + 1)) * n) ≤ 2 * T (T^[k + i] n) := by
        calc 2 * (2 ^ (q - (i + 1)) * n) = 2 * 2 ^ (q - (i + 1)) * n := by ring
          _ ≤ T^[k + i] n := hprev
          _ ≤ 2 * T (T^[k + i] n) := h2
      omega

/-- **Sublinear-Clock Partner Horizon Bound (`sublinear-clocks.md`):**
If `T(x) ≤ 5 · x` for all `x` (true for BOTH classical Collatz `T_3(x) ≤ 2x ≤ 5x` and
decimal Ouroboros `T_10(x) ≤ 5x`), then for EVERY smaller start `m < n` and EVERY step `j ≤ H`,
`T^[j](m) < 2^{3 H} · n`. Thus no value `≥ 2^{3 H} · n` occurs in the first `H` steps (time zero
included) of a smaller partner `m < n`. -/
theorem sublinear_partner_height_cap (T : ℕ → ℕ)
    (hcap : ∀ x : ℕ, T x ≤ 5 * x) {m n : ℕ} (hmn : m < n) (H : ℕ) :
    ∀ j ≤ H, T^[j] m < 2 ^ (3 * H) * n := by
  have h5j : ∀ j : ℕ, T^[j] m ≤ 5 ^ j * m := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        rw [Function.iterate_succ_apply', pow_succ']
        calc T (T^[j] m) ≤ 5 * T^[j] m := hcap _
          _ ≤ 5 * (5 ^ j * m) := Nat.mul_le_mul_left 5 ih
          _ = 5 * 5 ^ j * m := by ring
  intro j hj
  have h5le8 : 5 ^ j ≤ 8 ^ H := by
    calc 5 ^ j ≤ 5 ^ H := Nat.pow_le_pow_right (by decide) hj
      _ ≤ 8 ^ H := Nat.pow_le_pow_left (by decide) H
  have h8eq : 8 ^ H = 2 ^ (3 * H) := by
    rw [show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
  rw [h8eq] at h5le8
  have hpos : 0 < 2 ^ (3 * H) := Nat.two_pow_pos _
  calc T^[j] m ≤ 5 ^ j * m := h5j j
    _ ≤ 2 ^ (3 * H) * m := Nat.mul_le_mul_right m h5le8
    _ < 2 ^ (3 * H) * n := Nat.mul_lt_mul_of_pos_left hmn hpos

/-! ## 4. Full Dynamical Theorem 7 (`passage_exponent_gt_one_finite_attractor`) -/

/-- **Full Dynamical $\theta > 1$ Passage-Exponent Attractor Theorem (Paper 4, Theorem 7):**
Let `T : ℕ → ℕ` preserve positive integers (`∀ n ≥ 1, 1 ≤ T n`), and suppose `T` satisfies
a uniform orbit-minimum tail bound with exponent `θ > 1` and constant `K > 0`:
`#{1 ≤ n ≤ X : Y < orbitMin T n} ≤ K · X · Y^{-θ}` for all `X, Y ≥ 1`.
Setting `B := ⌊1 + (2 K)^{1 / (θ - 1)}⌋₊`:
1. *Global orbit-minimum bound:* For every `n ≥ 1`, `orbitMin T n ≤ 1 + (2 K)^{1 / (θ - 1)}`
   (hence `orbitMin T n ≤ B`).
2. *Infinite return of every forward tail:* For every `n ≥ 1` and `k : ℕ`, there exists `j ≥ k`
   with `T^[j] n ≤ B`.
3. *Finite cycle attractor:* Every start `n ≥ 1` eventually enters a periodic cycle passing
   through `[1, B]` (`∃ j0 p, 1 ≤ p ∧ T^[j0] n ≤ B ∧ ∀ t, T^[j0 + p + t] n = T^[j0 + t] n`),
   so at most `B` periodic cycles attract all positive integer starts. -/
theorem passage_exponent_gt_one_finite_attractor (T : ℕ → ℕ)
    (hT_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ T n) {K θ : ℝ} (hK : 0 < K) (hθ : 1 < θ)
    (hTail : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
      (((@Finset.filter ℕ (fun n => Y < orbitMin T n) (Classical.decPred _)
          (Finset.Icc 1 X)).card : ℕ) : ℝ) ≤ K * (X : ℝ) * (Y : ℝ) ^ (-θ)) :
    let B : ℕ := ⌊1 + (2 * K) ^ ((θ - 1)⁻¹)⌋₊
    (∀ n : ℕ, 1 ≤ n → (orbitMin T n : ℝ) ≤ 1 + (2 * K) ^ ((θ - 1)⁻¹) ∧ orbitMin T n ≤ B) ∧
    (∀ n k : ℕ, 1 ≤ n → ∃ j : ℕ, k ≤ j ∧ T^[j] n ≤ B) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ j0 p : ℕ, 1 ≤ p ∧ T^[j0] n ≤ B ∧
      ∀ t : ℕ, T^[j0 + p + t] n = T^[j0 + t] n) := by
  intro B
  have hT_iter_pos : ∀ (n k : ℕ), 1 ≤ n → 1 ≤ T^[k] n := by
    intro n k hn
    induction k with
    | zero => simpa using hn
    | succ k ih => rw [Function.iterate_succ_apply']; exact hT_pos _ ih
  have horb_mem : ∀ n : ℕ, ∃ k : ℕ, T^[k] n = orbitMin T n := fun n =>
    @Nat.find_spec (fun m : ℕ => ∃ k : ℕ, T^[k] n = m) (Classical.decPred _) ⟨n, 0, rfl⟩
  have horb_le : ∀ n k : ℕ, orbitMin T n ≤ T^[k] n := fun n k =>
    @Nat.find_min' (fun m : ℕ => ∃ j : ℕ, T^[j] n = m) (Classical.decPred _) ⟨n, 0, rfl⟩
      (T^[k] n) ⟨k, rfl⟩
  have hpow_nn : 0 ≤ (2 * K) ^ ((θ - 1)⁻¹) := Real.rpow_nonneg (by positivity) _
  have hpart1 : ∀ n : ℕ, 1 ≤ n →
      (orbitMin T n : ℝ) ≤ 1 + (2 * K) ^ ((θ - 1)⁻¹) ∧ orbitMin T n ≤ B := by
    intro n hn
    set a := orbitMin T n
    obtain ⟨ka, hka⟩ := horb_mem n
    have ha_ge1 : 1 ≤ a := by dsimp only [a]; rw [← hka]; exact hT_iter_pos n ka hn
    have hbound_r : (a : ℝ) ≤ 1 + (2 * K) ^ ((θ - 1)⁻¹) := by
      by_cases ha1 : a ≤ 1
      · have : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
        linarith
      · have ha2 : 2 ≤ a := by omega
        have ha_fix : orbitMin T a = a := by
          apply le_antisymm
          · exact horb_le a 0
          · obtain ⟨j, hj⟩ := horb_mem a
            have hreach : T^[j + ka] n = orbitMin T a := by
              rw [Function.iterate_add_apply, hka, hj]
            exact hreach ▸ horb_le n (j + ka)
        have hmem : a ∈ @Finset.filter ℕ (fun m => a - 1 < orbitMin T m) (Classical.decPred _)
            (Finset.Icc 1 a) := by
          simp only [Finset.mem_filter, Finset.mem_Icc]
          exact ⟨⟨ha_ge1, le_rfl⟩, by rw [ha_fix]; omega⟩
        have hcard1 : (1 : ℝ) ≤ (((@Finset.filter ℕ (fun m => a - 1 < orbitMin T m)
            (Classical.decPred _) (Finset.Icc 1 a)).card : ℕ) : ℝ) := by
          exact_mod_cast Finset.one_le_card.mpr ⟨a, hmem⟩
        have htail_a := hTail a (a - 1) ha_ge1 (by omega)
        have hcast_sub : ((a - 1 : ℕ) : ℝ) = (a : ℝ) - 1 := by
          rw [Nat.cast_sub ha_ge1, Nat.cast_one]
        rw [hcast_sub] at htail_a
        have ha2_r : (2 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha2
        have ha_sub_pos : (0 : ℝ) < (a : ℝ) - 1 := by linarith
        have hpow_pos : (0 : ℝ) < ((a : ℝ) - 1) ^ θ := Real.rpow_pos_of_pos ha_sub_pos θ
        have h1 : (1 : ℝ) ≤ K * (a : ℝ) * ((a : ℝ) - 1) ^ (-θ) := hcard1.trans htail_a
        rw [Real.rpow_neg ha_sub_pos.le, ← div_eq_mul_inv, one_le_div hpow_pos] at h1
        have h2 : ((a : ℝ) - 1) ^ θ ≤ 2 * K * ((a : ℝ) - 1) := by
          have ha_le : (a : ℝ) ≤ 2 * ((a : ℝ) - 1) := by linarith
          calc ((a : ℝ) - 1) ^ θ ≤ K * (a : ℝ) := h1
            _ ≤ K * (2 * ((a : ℝ) - 1)) := mul_le_mul_of_nonneg_left ha_le hK.le
            _ = 2 * K * ((a : ℝ) - 1) := by ring
        have h3 : ((a : ℝ) - 1) ^ (θ - 1) ≤ 2 * K := by
          have hsplit : ((a : ℝ) - 1) ^ θ = ((a : ℝ) - 1) ^ (θ - 1) * ((a : ℝ) - 1) := by
            conv_lhs => rw [show θ = (θ - 1) + 1 by ring]
            rw [Real.rpow_add ha_sub_pos, Real.rpow_one]
          rw [hsplit] at h2
          exact le_of_mul_le_mul_right h2 ha_sub_pos
        have hθ1 : 0 < θ - 1 := by linarith
        have h4 := Real.rpow_le_rpow (Real.rpow_nonneg ha_sub_pos.le _) h3 (inv_nonneg.mpr hθ1.le)
        rw [← Real.rpow_mul ha_sub_pos.le, mul_inv_cancel₀ hθ1.ne', Real.rpow_one] at h4
        linarith
    exact ⟨hbound_r, Nat.le_floor hbound_r⟩
  have hpart2 : ∀ n k : ℕ, 1 ≤ n → ∃ j : ℕ, k ≤ j ∧ T^[j] n ≤ B := by
    intro n k hn
    have hnk : 1 ≤ T^[k] n := hT_iter_pos n k hn
    obtain ⟨m, hm⟩ := horb_mem (T^[k] n)
    refine ⟨m + k, Nat.le_add_left k m, ?_⟩
    rw [Function.iterate_add_apply, hm]
    exact (hpart1 (T^[k] n) hnk).2
  refine ⟨hpart1, hpart2, ?_⟩
  intro n hn
  have hex : ∀ r : ℕ, ∃ j : ℕ, r ≤ j ∧ T^[j] n ≤ B := fun r => hpart2 n r hn
  let visit : ℕ → ℕ := fun t =>
    Nat.rec (Classical.choose (hex 0))
      (fun _ prev => Classical.choose (hex (prev + 1))) t
  have hvisit_lt : ∀ t : ℕ, visit t < visit (t + 1) := fun t =>
    Nat.lt_of_succ_le (Classical.choose_spec (hex (visit t + 1))).1
  have hvisit_strict : StrictMono visit := strictMono_nat_of_lt_succ hvisit_lt
  have hvisit_le : ∀ t : ℕ, T^[visit t] n ≤ B := by
    intro t
    cases t with
    | zero => exact (Classical.choose_spec (hex 0)).2
    | succ t => exact (Classical.choose_spec (hex (visit t + 1))).2
  have hmaps : ∀ t ∈ Finset.range (B + 1), T^[visit t] n ∈ Finset.Icc 1 B := by
    intro t _
    exact Finset.mem_Icc.mpr ⟨hT_iter_pos n (visit t) hn, hvisit_le t⟩
  have hcard_lt : (Finset.Icc 1 B).card < (Finset.range (B + 1)).card := by
    rw [Nat.card_Icc, Finset.card_range]; omega
  obtain ⟨t1, _, t2, _, hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt hmaps
  have hordered : ∃ a b : ℕ, a < b ∧ T^[visit a] n = T^[visit b] n := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨t1, t2, h, heq⟩
    · exact ⟨t2, t1, h, heq.symm⟩
  obtain ⟨a, b, hab, hval⟩ := hordered
  have hv_lt : visit a < visit b := hvisit_strict hab
  refine ⟨visit a, visit b - visit a, by omega, hvisit_le a, fun t => ?_⟩
  have hadd : visit a + (visit b - visit a) = visit b := by omega
  rw [hadd, add_comm (visit b) t, Function.iterate_add_apply, ← hval,
    ← Function.iterate_add_apply, add_comm]

end CollatzBarriers

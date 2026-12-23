/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers.Defs
public import CollatzBarriers.TailCutoff

import CollatzBarriers.OriginalReductions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Theorem 1 Cores: 9-Step Loops, Reverse-Path Mass, and Decimal Drift/Clock

Pure-kernel Lean 4 formalization of the algebraic and quantitative cores of Paper 4,
Theorem 1 (*Uniform First-Landing Transport on `T_10`*):

1. `decimal_nine_step_nonalignment_loops`: five triples (A, B, baseline) of 9-step loop words on the
   5-chart decimal chain. A and B share the products `(15, 225, 525, 225, 525)`, 15 times the baseline's;
   their additive differences are `Δ_s = (320, 100, 200, 800, 400)`, with `lcm = 1600`.
2. `decimal_reverse_path_mass_exact`: exact telescoping terminally reweighted reverse-path mass
   under stationary start `π(u_0)`, edge-supported reverse kernel `P^*(u, s)` (equal to
   `π_s / (2 π_u)` on genuine reverse edges and `0` on non-edges),
   and positive terminal reward `1 / (5 π(u_n))`. The full reweighted path mass is
   `1 / (5 · 2^n)` on admissible length-`n` paths and `0` on inadmissible paths.
3. `decimal_stationary_rates_and_log_R_bounds`: exact stationary prime rates `(4/15, 1/6, 1/30)`,
   mean logarithmic drift `μ ∈ (-67080580/10^9, -67080579/10^9)`, first-passage clock
   `1 / (-μ) ∈ (14907444/10^6, 14907445/10^6)`, and fixed-tilt `-log_2 R > 517263 / 10^8`
   (unconditional global positive-test-vector spectral pressure minimization `ρ ≤ R` over all
   real tilts `t` and positive test vectors `w` is proved in
   `decimal_unconditional_perron_deadline_wall` in `Thm14Obstructions.lean`).
4. `conditional_scale_tower_transfer`: from assumed `(T)` and finite-range inputs, first-landing
   pushforward, harmonic-shell domination, scale-tower transfer, and dyadic-shell summation to `[1, X]` for Theorem 1(b).
5. `decimal_polylog_window_and_prime_fiber_reduction`: window-minimizer contraction, geometric
   square-root sum, and refined 3-prime product count `(2W + 1)^3` for Theorem 1(c).

Generated and checked by AI systems.
-/

@[expose] public section

namespace CollatzBarriers

/-- **Five 9-Step Non-Alignment Loops on `T_10` (Paper 4, Theorem 1(b)):**
On every chart `s ∈ Fin 5`, the length-9 words `decLoopWordA s`, `decLoopWordB s` and `decLoopWord0 s` all return
to `s`. Words A and B share the multiplier product `decLoopProd s`, which is 15 times that of the baseline word
`decLoopWord0 s`. Their additive terms satisfy `b_A - b_B = Δ_s = (320, 100, 200, 800, 400)`, and `lcm Δ_s = 1600`. -/
theorem decimal_nine_step_nonalignment_loops :
    (∀ s : Fin 5,
      (decLoopWordA s).length = 9 ∧
      (decLoopWordB s).length = 9 ∧
      (decLoopWord0 s).length = 9 ∧
      (decAffineWord s (decLoopWordA s)).1 = s ∧
      (decAffineWord s (decLoopWordB s)).1 = s ∧
      (decAffineWord s (decLoopWord0 s)).1 = s ∧
      (decAffineWord s (decLoopWordA s)).2.1 = decLoopProd s ∧
      (decAffineWord s (decLoopWordB s)).2.1 = decLoopProd s ∧
      (decAffineWord s (decLoopWordA s)).2.1 = 15 * (decAffineWord s (decLoopWord0 s)).2.1 ∧
      (decAffineWord s (decLoopWordA s)).2.2 =
        (decAffineWord s (decLoopWordB s)).2.2 + decLoopDelta s) ∧
    Nat.lcm (decLoopDelta 0)
      (Nat.lcm (decLoopDelta 1)
        (Nat.lcm (decLoopDelta 2) (Nat.lcm (decLoopDelta 3) (decLoopDelta 4)))) = 1600 := by
  decide

private theorem decStationaryNum_ne_zero (c : Fin 5) : (decStationaryNum c : ℚ) ≠ 0 := by
  fin_cases c <;> norm_num [decStationaryNum]

/-- **Terminally Reweighted Edge-Supported Reverse-Kernel Path Mass (Paper 4, Theorem 1(b)):**
For every length `n : ℕ` and every sequence of decimal charts `u : Fin (n + 1) → Fin 5`,
starting from stationary law `π(u_0)`, stepping via the edge-supported reverse kernel
`decReverseKernel (u_i) (u_{i+1})` (equal to `π(u_{i+1}) / (2 π(u_i))` on genuine reverse
edges and `0` on non-edges), and multiplying by terminal reward `h(u_n) = 1 / (5 π(u_n))`:
- equals `1 / (5 · 2^n)` on every admissible reverse path (`decReversePathAdmissible n u`),
- equals `0` on every inadmissible chart sequence (`¬ decReversePathAdmissible n u`). -/
theorem decimal_reverse_path_mass_exact (n : ℕ) (u : Fin (n + 1) → Fin 5) :
    (decReversePathAdmissible n u →
      ((decStationaryNum (u 0) : ℚ) / 15) *
        (∏ i : Fin n, decReverseKernel (u i.castSucc) (u i.succ)) *
        (1 / (5 * ((decStationaryNum (u (Fin.last n)) : ℚ) / 15))) =
      1 / (5 * (2 : ℚ) ^ n)) ∧
    (¬ decReversePathAdmissible n u →
      ((decStationaryNum (u 0) : ℚ) / 15) *
        (∏ i : Fin n, decReverseKernel (u i.castSucc) (u i.succ)) *
        (1 / (5 * ((decStationaryNum (u (Fin.last n)) : ℚ) / 15))) = 0) := by
  constructor
  · intro hadm
    have hprod_eq : (∏ i : Fin n, decReverseKernel (u i.castSucc) (u i.succ)) =
        ∏ i : Fin n,
          (decStationaryNum (u i.succ) : ℚ) / (2 * (decStationaryNum (u i.castSucc) : ℚ)) := by
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold decReverseKernel
      rw [if_pos (hadm i)]
    rw [hprod_eq]
    have htelesc : ∀ (m : ℕ) (v : Fin (m + 1) → Fin 5),
        ((decStationaryNum (v 0) : ℚ)) *
          (∏ i : Fin m,
            (decStationaryNum (v i.succ) : ℚ) / (2 * (decStationaryNum (v i.castSucc) : ℚ))) =
        (decStationaryNum (v (Fin.last m)) : ℚ) / (2 : ℚ) ^ m := by
      intro m
      induction m with
      | zero =>
          intro v
          simp [Fin.last]
      | succ m ih =>
          intro v
          rw [Fin.prod_univ_castSucc, ← mul_assoc]
          have hprev := ih (fun i => v i.castSucc)
          have h0 : (0 : Fin (m + 1)).castSucc = (0 : Fin (m + 2)) := rfl
          have hstep_eq :
              (∏ i : Fin m, (decStationaryNum (v i.castSucc.succ) : ℚ) /
                (2 * (decStationaryNum (v i.castSucc.castSucc) : ℚ))) =
              (∏ i : Fin m, (decStationaryNum (v i.succ.castSucc) : ℚ) /
                (2 * (decStationaryNum (v i.castSucc.castSucc) : ℚ))) := by
            rfl
          rw [h0, ← hstep_eq] at hprev
          rw [hprev]
          have hne : (decStationaryNum (v (Fin.last m).castSucc) : ℚ) ≠ 0 :=
            decStationaryNum_ne_zero _
          have hlast_eq : (Fin.last m).succ = Fin.last (m + 1) := by ext; simp
          rw [hlast_eq, pow_succ]
          field_simp [hne]
    have h1 := htelesc n u
    have hne_last : (decStationaryNum (u (Fin.last n)) : ℚ) ≠ 0 := decStationaryNum_ne_zero _
    calc ((decStationaryNum (u 0) : ℚ) / 15) *
          (∏ i : Fin n,
            (decStationaryNum (u i.succ) : ℚ) / (2 * (decStationaryNum (u i.castSucc) : ℚ))) *
          (1 / (5 * ((decStationaryNum (u (Fin.last n)) : ℚ) / 15)))
        = (((decStationaryNum (u 0) : ℚ)) *
            (∏ i : Fin n,
              (decStationaryNum (u i.succ) : ℚ) / (2 * (decStationaryNum (u i.castSucc) : ℚ)))) *
          (1 / (5 * (decStationaryNum (u (Fin.last n)) : ℚ))) := by field_simp [hne_last]
      _ = ((decStationaryNum (u (Fin.last n)) : ℚ) / (2 : ℚ) ^ n) *
          (1 / (5 * (decStationaryNum (u (Fin.last n)) : ℚ))) := by rw [h1]
      _ = 1 / (5 * (2 : ℚ) ^ n) := by field_simp [hne_last]
  · intro hinadm
    have hex : ∃ i : Fin n, ¬ (decEvenChart (u i.succ) = u i.castSucc ∨
        decOddChart (u i.succ) = u i.castSucc) := by
      by_contra hall
      apply hinadm
      intro i
      by_contra hni
      exact hall ⟨i, hni⟩
    obtain ⟨i₀, hi₀⟩ := hex
    have hzero_factor : decReverseKernel (u i₀.castSucc) (u i₀.succ) = 0 := by
      unfold decReverseKernel
      rw [if_neg hi₀]
    have hprod_zero : (∏ i : Fin n, decReverseKernel (u i.castSucc) (u i.succ)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i₀) hzero_factor
    rw [hprod_zero, mul_zero, zero_mul]

private theorem log_one_sub_bounds_t1 {x : ℝ} (hx : |x| < 1) (n : ℕ) :
    -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) - |x| ^ (n + 1) / (1 - |x|) ≤
      Real.log (1 - x) ∧
    Real.log (1 - x) ≤
      -(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + |x| ^ (n + 1) / (1 - |x|) := by
  have h := abs_le.mp (Real.abs_log_sub_add_sum_range_le hx n)
  constructor <;> linarith [h.1, h.2]

private theorem pow_sq_bounds_t1 {x a b lo hi : ℝ}
    (hx_lo : a ≤ x) (hx_hi : x ≤ b) (ha : 0 ≤ a)
    (hlo : lo ≤ a * a) (hhi : b * b ≤ hi) :
    lo ≤ x ^ 2 ∧ x ^ 2 ≤ hi := by
  have hx_nn : 0 ≤ x := ha.trans hx_lo
  rw [sq]
  exact ⟨hlo.trans (mul_le_mul hx_lo hx_lo ha hx_nn),
    (mul_le_mul hx_hi hx_hi hx_nn (hx_nn.trans hx_hi)).trans hhi⟩

private theorem pow_step_bounds_t1 {k : ℕ} {x a b c d lo hi : ℝ}
    (hx_lo : a ≤ x) (hx_hi : x ≤ b) (hpk_lo : c ≤ x ^ k) (hpk_hi : x ^ k ≤ d)
    (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hlo : lo ≤ c * a) (hhi : d * b ≤ hi) :
    lo ≤ x ^ (k + 1) ∧ x ^ (k + 1) ≤ hi := by
  have hx_nn : 0 ≤ x := ha.trans hx_lo
  have hpk_nn : 0 ≤ x ^ k := hc.trans hpk_lo
  rw [pow_succ]
  exact ⟨hlo.trans (mul_le_mul hpk_lo hx_lo ha hpk_nn),
    (mul_le_mul hpk_hi hx_hi hx_nn (hpk_nn.trans hpk_hi)).trans hhi⟩

private theorem sum_range_7_neg (p : ℝ) :
    -(∑ i ∈ Finset.range 7, (-p) ^ (i + 1) / (i + 1)) =
      p - p ^ 2 / 2 + p ^ 3 / 3 - p ^ 4 / 4 + p ^ 5 / 5 - p ^ 6 / 6 + p ^ 7 / 7 := by
  simp [Finset.sum_range_succ]
  ring

private theorem sum_range_3_pos (w : ℝ) :
    (∑ i ∈ Finset.range 3, w ^ (i + 1) / (i + 1)) = w + w ^ 2 / 2 + w ^ 3 / 3 := by
  simp [Finset.sum_range_succ]
  ring

/-- **Decimal Stationary Prime Rates, Mean Log-Slope `μ`, Clock `1/|μ|`, and Fixed-Tilt `-log_2 R > 0.00517263`
(Paper 4, Theorem 1(b)–(c)):**
1. Exact stationary prime rates `ν_3 = 4/15`, `ν_5 = 1/6`, `ν_7 = 1/30`;
2. Exact mean log-slope `μ = (1/30) log(3^8 · 5^5 · 7 / 2^{30}) ∈ (-67080580/10^9, -67080579/10^9)`;
3. Exact first-passage clock `1 / (-μ) ∈ (14907444/10^6, 14907445/10^6)`;
4. Exact fixed-tilt `t = 27 / 250` bound `-log_2 R > 517263 / 10^8` (this numerical certificate
   covers the fixed tilt `t = 27 / 250` only; the global positive-test-vector spectral pressure
   bound `ρ ≤ R` and its specialization to `R = barrierRNum / barrierRDen` are proved in
   `CollatzBarriers.decimal_unconditional_perron_deadline_wall` in `Thm14Obstructions.lean`). -/
theorem decimal_stationary_rates_and_log_R_bounds :
    let μ : ℝ := (1 / 30 : ℝ) * Real.log (((3 ^ 8 * 5 ^ 5 * 7 : ℕ) : ℝ) / (2 ^ 30 : ℝ))
    ((decStationaryNum 3 + 2 * decStationaryNum 4 : ℚ) / 30 = 4 / 15) ∧
    ((decStationaryNum 0 : ℚ) / 30 = 1 / 6) ∧
    ((decStationaryNum 2 : ℚ) / 30 = 1 / 30) ∧
    (-(67080580 : ℝ) / 10 ^ 9 < μ ∧ μ < -(67080579 : ℝ) / 10 ^ 9) ∧
    ((14907444 : ℝ) / 10 ^ 6 < 1 / (-μ) ∧ 1 / (-μ) < (14907445 : ℝ) / 10 ^ 6) ∧
    ((517263 : ℝ) / 10 ^ 8 < -Real.logb 2 ((barrierRNum : ℝ) / (barrierRDen : ℝ))) := by
  intro μ
  have hln2 := abs_le.mp Real.log_two_near_10
  rw [show (10 ^ 10 : ℝ) = 10000000000 by norm_num] at hln2
  have hln2_lo : (287209 : ℝ) / 414355 - 1 / 10000000000 ≤ Real.log 2 := by linarith [hln2.1]
  have hln2_hi : Real.log 2 ≤ (287209 : ℝ) / 414355 + 1 / 10000000000 := by linarith [hln2.2]
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h10_9 : (10 ^ 9 : ℝ) = 1000000000 := by norm_num
  have h10_8 : (10 ^ 8 : ℝ) = 100000000 := by norm_num
  have h10_6 : (10 ^ 6 : ℝ) = 1000000 := by norm_num
  have hmu_lo_hi : -(67080580 : ℝ) / 1000000000 < μ ∧ μ < -(67080579 : ℝ) / 1000000000 := by
    let p : ℝ := (9304147 : ℝ) / 134217728
    have hp1 : (6932129710 : ℝ) / 100000000000 ≤ p ∧ p ≤ (6932129711 : ℝ) / 100000000000 := by
      dsimp [p]; constructor <;> norm_num
    have hp_pos : 0 < p := lt_of_lt_of_le (by norm_num) hp1.1
    have hx_abs : |-p| < 1 := by
      rw [abs_neg, abs_of_pos hp_pos]
      exact lt_of_le_of_lt hp1.2 (by norm_num)
    have h1mx : (((3 ^ 8 * 5 ^ 5 * 7 : ℕ) : ℝ) / (2 ^ 30 : ℝ)) = (1 - (-p)) / (2 : ℝ) ^ (3 : ℕ) := by
      dsimp [p]; norm_num
    have hlog_arg : Real.log (((3 ^ 8 * 5 ^ 5 * 7 : ℕ) : ℝ) / (2 ^ 30 : ℝ)) =
        Real.log (1 - (-p)) - 3 * Real.log 2 := by
      have hpos1 : (0 : ℝ) < 1 - (-p) := by linarith [hp1.1]
      rw [h1mx, Real.log_div hpos1.ne' (by norm_num), Real.log_pow]
      push_cast; ring
    have hp2 : (480544223 : ℝ) / 100000000000 ≤ p ^ 2 ∧ p ^ 2 ≤ (480544224 : ℝ) / 100000000000 :=
      pow_sq_bounds_t1 hp1.1 hp1.2 (by norm_num) (by norm_num) (by norm_num)
    have hp3 : (33311948 : ℝ) / 100000000000 ≤ p ^ 3 ∧ p ^ 3 ≤ (33311949 : ℝ) / 100000000000 :=
      pow_step_bounds_t1 hp1.1 hp1.2 hp2.1 hp2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp4 : (2309227 : ℝ) / 100000000000 ≤ p ^ 4 ∧ p ^ 4 ≤ (2309228 : ℝ) / 100000000000 :=
      pow_step_bounds_t1 hp1.1 hp1.2 hp3.1 hp3.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp5 : (160078 : ℝ) / 100000000000 ≤ p ^ 5 ∧ p ^ 5 ≤ (160079 : ℝ) / 100000000000 :=
      pow_step_bounds_t1 hp1.1 hp1.2 hp4.1 hp4.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp6 : (11096 : ℝ) / 100000000000 ≤ p ^ 6 ∧ p ^ 6 ≤ (11097 : ℝ) / 100000000000 :=
      pow_step_bounds_t1 hp1.1 hp1.2 hp5.1 hp5.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp7 : (769 : ℝ) / 100000000000 ≤ p ^ 7 ∧ p ^ 7 ≤ (770 : ℝ) / 100000000000 :=
      pow_step_bounds_t1 hp1.1 hp1.2 hp6.1 hp6.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp8 : (53 : ℝ) / 100000000000 ≤ p ^ 8 ∧ p ^ 8 ≤ (54 : ℝ) / 100000000000 :=
      pow_step_bounds_t1 hp1.1 hp1.2 hp7.1 hp7.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp_sub : (9 : ℝ) / 10 ≤ 1 - p := by linarith [hp1.2]
    have hrem : p ^ 8 / (1 - p) ≤ (60 : ℝ) / 100000000000 := by
      have hp_sub_pos : (0 : ℝ) < 1 - p := lt_of_lt_of_le (by norm_num) hp_sub
      rw [div_le_iff₀ hp_sub_pos]
      linarith [hp8.2, hp_sub]
    have hbx := log_one_sub_bounds_t1 hx_abs 7
    have habs : |-p| = p := by rw [abs_neg, abs_of_pos hp_pos]
    rw [habs, sum_range_7_neg p, show (7 + 1 : ℕ) = 8 from rfl] at hbx
    have hsum_lo : (670241447 : ℝ) / 10000000000 < Real.log (1 - (-p)) := by
      linarith [hbx.1, hp1.1, hp2.2, hp3.1, hp4.2, hp5.1, hp6.2, hp7.1, hrem]
    have hsum_hi : Real.log (1 - (-p)) < (670241463 : ℝ) / 10000000000 := by
      linarith [hbx.2, hp1.2, hp2.1, hp3.2, hp4.1, hp5.2, hp6.1, hp7.2, hrem]
    have hmu_eq : μ = (1 / 30 : ℝ) * (Real.log (1 - (-p)) - 3 * Real.log 2) := by
      dsimp only [μ]; rw [hlog_arg]
    constructor <;> rw [hmu_eq] <;> linarith [hsum_lo, hsum_hi, hln2_lo, hln2_hi]
  have hclk : (14907444 : ℝ) / 10 ^ 6 < 1 / (-μ) ∧ 1 / (-μ) < (14907445 : ℝ) / 10 ^ 6 := by
    have hneg_pos : 0 < -μ := by linarith [hmu_lo_hi.2]
    rw [h10_6]
    constructor
    · rw [lt_div_iff₀ hneg_pos]; linarith [hmu_lo_hi.1]
    · rw [div_lt_iff₀ hneg_pos]; linarith [hmu_lo_hi.2]
  have hsig : (517263 : ℝ) / 10 ^ 8 < -Real.logb 2 ((barrierRNum : ℝ) / (barrierRDen : ℝ)) := by
    let w : ℝ := 1 - (barrierRNum : ℝ) / (barrierRDen : ℝ)
    have hw1 : (35789749 : ℝ) / 10000000000 ≤ w ∧ w ≤ (35789750 : ℝ) / 10000000000 := by
      dsimp [w]; unfold barrierRNum barrierRDen; constructor <;> norm_num
    have hw_pos : 0 < w := lt_of_lt_of_le (by norm_num) hw1.1
    have hw_abs : |w| < 1 := by rw [abs_of_pos hw_pos]; linarith [hw1.2]
    have h1mw : (barrierRNum : ℝ) / (barrierRDen : ℝ) = 1 - w := by dsimp [w]; ring
    have hw2 : (128090 : ℝ) / 10000000000 ≤ w ^ 2 ∧ w ^ 2 ≤ (128091 : ℝ) / 10000000000 :=
      pow_sq_bounds_t1 hw1.1 hw1.2 (by norm_num) (by norm_num) (by norm_num)
    have hw3 : (458 : ℝ) / 10000000000 ≤ w ^ 3 ∧ w ^ 3 ≤ (459 : ℝ) / 10000000000 :=
      pow_step_bounds_t1 hw1.1 hw1.2 hw2.1 hw2.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hw4 : (1 : ℝ) / 10000000000 ≤ w ^ 4 ∧ w ^ 4 ≤ (2 : ℝ) / 10000000000 :=
      pow_step_bounds_t1 hw1.1 hw1.2 hw3.1 hw3.2 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hw_sub : (99 : ℝ) / 100 ≤ 1 - w := by linarith [hw1.2]
    have hw_rem : w ^ 4 / (1 - w) ≤ (3 : ℝ) / 10000000000 := by
      rw [div_le_iff₀ (by linarith [hw1.2])]
      linarith [hw4.2, hw_sub]
    have hbw := (log_one_sub_bounds_t1 hw_abs 3).2
    rw [abs_of_pos hw_pos, sum_range_3_pos w, show (3 + 1 : ℕ) = 4 from rfl] at hbw
    have hw_bound : (517263 : ℝ) / 100000000 * ((287209 : ℝ) / 414355 + 1 / 10000000000) <
        (w + w ^ 2 / 2 + w ^ 3 / 3) - w ^ 4 / (1 - w) := by
      linarith [hw1.1, hw2.1, hw3.1, hw_rem]
    unfold Real.logb
    rw [h10_8, h1mw, ← neg_div, lt_div_iff₀ hln2_pos]
    have h1 : (517263 : ℝ) / 100000000 * Real.log 2 ≤
        (517263 : ℝ) / 100000000 * ((287209 : ℝ) / 414355 + 1 / 10000000000) :=
      mul_le_mul_of_nonneg_left hln2_hi (by norm_num)
    linarith [hbw, hw_bound, h1]
  refine ⟨by norm_num [decStationaryNum], by norm_num [decStationaryNum],
    by norm_num [decStationaryNum], ?_, hclk, hsig⟩
  rw [h10_9]
  exact hmu_lo_hi

/-- **Theorem 1(b) Landing Event Inclusion and Scale-Tower Probability Chaining
(Paper 4, Theorem 1(b)):**
1. *Event inclusion:* For any `T : ℤ → ℤ`, `Y ≤ v`, `k, t, L : ℕ`, and `n : ℤ`:
   - (`A`-start) if `L ≤ k` and `∀ j ≤ k + t, Y < |T^[j] n|`, then `∀ r ≤ t, Y < |T^[r] (T^[L] n)|`;
   - (`B`-start) if `∀ i < L, v < |T^[i] n|` and `∀ r ≤ t, Y < |T^[r] (T^[L] n)|`, then `∀ j ≤ t, Y < |T^[j] n|`.
2. *Scale-tower chaining and bounded-density comparison:* Given `α > 1`, `D > 0`, `B > 0`,
   `C_D ≥ 0`, `ρ ≥ 0`, scale logs `L i ≥ α^(i - 1) B`, step times `stepT`, one-step `(T)` transfer
   `tail (i + 1) (t + stepT i) ≤ tail i t + C_D · L(i)^{-D}` for `i < j`, and narrow-shell /
   uniform comparison `p_unif ≤ ρ · (tail j (t0 + ∑_{i < j} stepT i) + E_narrow)`, we have
   `p_unif ≤ ρ · (tail 0 t0 + C_D · α^D B^{-D} / (1 - α^{-D}) + E_narrow)`. -/
theorem transport_landing_event_and_tower_bound :
    (∀ (T : ℤ → ℤ) (Y v : ℤ) (k t L : ℕ) (n : ℤ), Y ≤ v →
      ((L ≤ k → (∀ j ≤ k + t, Y < |T^[j] n|) → ∀ r ≤ t, Y < |T^[r] (T^[L] n)|) ∧
       ((∀ i < L, v < |T^[i] n|) → (∀ r ≤ t, Y < |T^[r] (T^[L] n)|) → ∀ j ≤ t, Y < |T^[j] n|))) ∧
    (∀ {α D B C_D ρ t0 E_narrow p_unif : ℝ} (_hα : 1 < α) (_hD : 0 < D) (_hB : 0 < B)
      (_hC : 0 ≤ C_D) (_hρ : 0 ≤ ρ) (j : ℕ) (L stepT : ℕ → ℝ) (tail : ℕ → ℝ → ℝ),
      (∀ i : ℕ, α ^ ((i : ℝ) - 1) * B ≤ L i) →
      (∀ i < j, ∀ t : ℝ, tail (i + 1) (t + stepT i) ≤ tail i t + C_D * (L i) ^ (-D)) →
      p_unif ≤ ρ * (tail j (t0 + ∑ i ∈ Finset.range j, stepT i) + E_narrow) →
      p_unif ≤ ρ * (tail 0 t0 + C_D * (α ^ D * B ^ (-D) / (1 - α ^ (-D))) + E_narrow)) := by
  constructor
  · intro T Y v k t L n hYv
    constructor
    · intro hLk hstay r hr
      rw [← Function.iterate_add_apply]
      exact hstay (r + L) (by omega)
    · intro hpre hpost j hj
      by_cases hlt : j < L
      · exact lt_of_le_of_lt hYv (hpre j hlt)
      · have hsub : j = (j - L) + L := by omega
        rw [hsub, Function.iterate_add_apply]
        exact hpost (j - L) (by omega)
  · intro α D B C_D ρ t0 E_narrow p_unif hα hD hB hC hρ j L stepT tail hL hstep hunif
    have hind : ∀ m : ℕ, m ≤ j →
        tail m (t0 + ∑ i ∈ Finset.range m, stepT i) ≤
          tail 0 t0 + C_D * ∑ i ∈ Finset.range m, (L i) ^ (-D) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ← add_assoc]
        have h1 := hstep m (by omega) (t0 + ∑ i ∈ Finset.range m, stepT i)
        have h2 := ih (by omega)
        rw [Finset.sum_range_succ, mul_add]
        linarith
    have htail_j := hind j le_rfl
    have hgeom := (scale_tower_geometric_sums hα hD hB L hL).1 j
    have hscaled : C_D * ∑ i ∈ Finset.range j, (L i) ^ (-D) ≤
        C_D * (α ^ D * B ^ (-D) / (1 - α ^ (-D))) :=
      mul_le_mul_of_nonneg_left hgeom hC
    have hinner : tail j (t0 + ∑ i ∈ Finset.range j, stepT i) + E_narrow ≤
        tail 0 t0 + C_D * (α ^ D * B ^ (-D) / (1 - α ^ (-D))) + E_narrow := by
      linarith
    exact hunif.trans (mul_le_mul_of_nonneg_left hinner hρ)

private theorem bernoulli_ge_one_add {α : ℝ} (hα : 1 < α) (n : ℕ) :
    1 + (n : ℝ) * (α - 1) ≤ α ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    push_cast
    have hα0 : 0 ≤ α := by linarith
    have hstep : (1 + (n : ℝ) * (α - 1)) * α ≤ α ^ n * α :=
      mul_le_mul_of_nonneg_right ih hα0
    have hrem : 0 ≤ (n : ℝ) * ((α - 1) * (α - 1)) :=
      mul_nonneg (Nat.cast_nonneg n) (mul_nonneg (by linarith) (by linarith))
    have heq : (1 + (n : ℝ) * (α - 1)) * α =
        1 + ((n : ℝ) + 1) * (α - 1) + (n : ℝ) * ((α - 1) * (α - 1)) := by ring
    linarith

private theorem harmonicShell_nonneg_and_dominates {X' : ℕ} (hX' : 1 ≤ X') (P : ℤ → Prop) :
    (∀ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), 0 ≤ harmonicShellWeight X' n) ∧
    (((@Finset.filter ℤ P (Classical.decPred _)
        (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
      2 * (X' : ℝ) *
        ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
          @ite ℝ (P n) (Classical.propDecidable _) (harmonicShellWeight X' n) 0 := by
  let I : Finset ℤ := Finset.Ico (X' : ℤ) (2 * (X' : ℤ))
  have hX'_pos : (0 : ℝ) < (X' : ℝ) := by exact_mod_cast hX'
  have hI_card : I.card = X' := by
    dsimp only [I]
    rw [Int.card_Ico]
    have : 2 * (X' : ℤ) - (X' : ℤ) = (X' : ℤ) := by ring
    rw [this, Int.toNat_natCast]
  have hZ_pos : 0 < ∑ m ∈ I, (1 / (m : ℝ)) := by
    refine Finset.sum_pos (fun m hm => ?_) ⟨(X' : ℤ), Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have hm_ge : (X' : ℤ) ≤ m := (Finset.mem_Ico.mp hm).1
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hX'_pos (by exact_mod_cast hm_ge)
    exact one_div_pos.mpr hm_pos
  have hZ_le_one : ∑ m ∈ I, (1 / (m : ℝ)) ≤ 1 := by
    have hterm : ∀ m ∈ I, (1 / (m : ℝ)) ≤ 1 / (X' : ℝ) := by
      intro m hm
      have hm_ge : (X' : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
      exact one_div_le_one_div_of_le hX'_pos hm_ge
    calc ∑ m ∈ I, (1 / (m : ℝ))
        ≤ ∑ _m ∈ I, (1 / (X' : ℝ)) := Finset.sum_le_sum hterm
      _ = (I.card : ℝ) * (1 / (X' : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (X' : ℝ) * (1 / (X' : ℝ)) := by rw [hI_card]
      _ = 1 := mul_one_div_cancel hX'_pos.ne'
  have hw_ge : ∀ n ∈ I, 1 / (2 * (X' : ℝ)) ≤ harmonicShellWeight X' n := by
    intro n hn
    have hn_lt : (n : ℝ) ≤ 2 * (X' : ℝ) := by
      have : n < 2 * (X' : ℤ) := (Finset.mem_Ico.mp hn).2
      have hr : (n : ℝ) < ((2 * (X' : ℤ) : ℤ) : ℝ) := by exact_mod_cast this
      push_cast at hr; linarith
    have hn_pos : (0 : ℝ) < (n : ℝ) :=
      lt_of_lt_of_le hX'_pos (by exact_mod_cast (Finset.mem_Ico.mp hn).1)
    have h1 : 1 / (2 * (X' : ℝ)) ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos hn_lt
    unfold harmonicShellWeight
    calc 1 / (2 * (X' : ℝ))
        ≤ 1 / (n : ℝ) := h1
      _ = (1 / (n : ℝ)) / 1 := (div_one _).symm
      _ ≤ (1 / (n : ℝ)) / ∑ m ∈ I, (1 / (m : ℝ)) :=
          div_le_div_of_nonneg_left (one_div_nonneg.mpr hn_pos.le) hZ_pos hZ_le_one
  refine ⟨fun n hn => le_trans (by positivity) (hw_ge n hn), ?_⟩
  rw [Finset.mul_sum]
  have hcard_eq : (((@Finset.filter ℤ P (Classical.decPred _) I).card : ℕ) : ℝ) =
      ∑ n ∈ I, @ite ℝ (P n) (Classical.propDecidable _) 1 0 := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases h : P n <;> simp [h]
  rw [hcard_eq]
  refine Finset.sum_le_sum fun n hn => ?_
  by_cases h : P n
  · simp only [h, ↓reduceIte]
    have hmul := mul_le_mul_of_nonneg_left (hw_ge n hn) (by positivity : (0 : ℝ) ≤ 2 * (X' : ℝ))
    have hcancel : 2 * (X' : ℝ) * (1 / (2 * (X' : ℝ))) = 1 :=
      mul_one_div_cancel (by positivity)
    linarith
  · simp [h]

private theorem firstLanding_one_step_transfer (T : ℤ → ℤ) {Y v : ℤ} (hYv : Y ≤ v)
    (k t : ℕ) (suppA suppB : Finset ℤ) (wA wB : ℤ → ℝ)
    (hwA : ∀ n ∈ suppA, 0 ≤ wA n) (hwB : ∀ n ∈ suppB, 0 ≤ wB n)
    {C_dom err_TV err_late : ℝ} (hC : 0 ≤ C_dom)
    (hTV : pushforwardProb T v suppA wA
        {o : Option ℤ | match o with | none => True | some m => staysAbove T Y t m} ≤
      C_dom * pushforwardProb T v suppB wB
        {o : Option ℤ | match o with | none => True | some m => staysAbove T Y t m} + err_TV)
    (hLate : ∑ n ∈ suppA, @ite ℝ (staysAbove T v k n) (Classical.propDecidable _) (wA n) 0 ≤
      err_late) :
    ∑ n ∈ suppA, @ite ℝ (staysAbove T Y (k + t) n) (Classical.propDecidable _) (wA n) 0 ≤
      C_dom * (∑ n ∈ suppB, @ite ℝ (staysAbove T Y t n) (Classical.propDecidable _) (wB n) 0) +
        err_TV + err_late := by
  let E : Set (Option ℤ) := {o | match o with | none => True | some m => staysAbove T Y t m}
  have hA_le : ∑ n ∈ suppA, @ite ℝ (staysAbove T Y (k + t) n) (Classical.propDecidable _) (wA n) 0 ≤
      pushforwardProb T v suppA wA E +
        ∑ n ∈ suppA, @ite ℝ (staysAbove T v k n) (Classical.propDecidable _) (wA n) 0 := by
    unfold pushforwardProb
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    have hwn := hwA n hn
    by_cases hstay : staysAbove T Y (k + t) n
    · rw [if_pos hstay]
      by_cases hex : ∃ j : ℕ, |T^[j] n| ≤ v
      · let L : ℕ := @Nat.find (fun j : ℕ => |T^[j] n| ≤ v) (Classical.decPred _) hex
        have hfl : firstLanding T v n = some (T^[L] n) := by
          unfold firstLanding; rw [dif_pos hex]
        by_cases hLk : L ≤ k
        · have hmem : firstLanding T v n ∈ E := by
            rw [hfl]
            exact (transport_landing_event_and_tower_bound.1 T Y v k t L n hYv).1 hLk hstay
          rw [if_pos hmem]
          split_ifs <;> linarith
        · have hlate_n : staysAbove T v k n := by
            intro j hj
            have hlt : j < L := by omega
            have hnot := @Nat.find_min (fun j : ℕ => |T^[j] n| ≤ v) (Classical.decPred _) hex j hlt
            linarith
          rw [if_pos hlate_n]
          split_ifs <;> linarith
      · have hfl : firstLanding T v n = none := by
          unfold firstLanding; rw [dif_neg hex]
        have hmem : firstLanding T v n ∈ E := by rw [hfl]; trivial
        rw [if_pos hmem]
        split_ifs <;> linarith
    · rw [if_neg hstay]
      split_ifs <;> linarith
  have hB_le : pushforwardProb T v suppB wB E ≤
      ∑ n ∈ suppB, @ite ℝ (staysAbove T Y t n) (Classical.propDecidable _) (wB n) 0 := by
    unfold pushforwardProb
    refine Finset.sum_le_sum fun n hn => ?_
    have hwn := hwB n hn
    by_cases hmem : firstLanding T v n ∈ E
    · rw [if_pos hmem]
      have hstayB : staysAbove T Y t n := by
        by_cases hex : ∃ j : ℕ, |T^[j] n| ≤ v
        · let L : ℕ := @Nat.find (fun j : ℕ => |T^[j] n| ≤ v) (Classical.decPred _) hex
          have hfl : firstLanding T v n = some (T^[L] n) := by
            unfold firstLanding; rw [dif_pos hex]
          rw [hfl] at hmem
          have hpre : ∀ i < L, v < |T^[i] n| := by
            intro i hi
            have hnot := @Nat.find_min (fun j : ℕ => |T^[j] n| ≤ v) (Classical.decPred _) hex i hi
            linarith
          exact (transport_landing_event_and_tower_bound.1 T Y v k t L n hYv).2 hpre hmem
        · intro j _
          have hnot : ¬ |T^[j] n| ≤ v := fun hj => hex ⟨j, hj⟩
          linarith
      rw [if_pos hstayB]
    · rw [if_neg hmem]
      split_ifs <;> linarith
  have hCmul : C_dom * pushforwardProb T v suppB wB E ≤
      C_dom * ∑ n ∈ suppB, @ite ℝ (staysAbove T Y t n) (Classical.propDecidable _) (wB n) 0 :=
    mul_le_mul_of_nonneg_left hB_le hC
  linarith

private theorem pow_div_factorial_le_exp_local (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t ^ m / (m.factorial : ℝ) ≤ Real.exp t := by
  have h1 : t ^ m / (m.factorial : ℝ) ≤ ∑ k ∈ Finset.range (m + 1), t ^ k / (k.factorial : ℝ) :=
    Finset.single_le_sum (f := fun k => t ^ k / (k.factorial : ℝ))
      (fun k _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))
  exact h1.trans (Real.sum_le_exp_of_nonneg ht (m + 1))

private theorem rpow_neg_late_le_of_ge_Zinv {Y : ℤ} (hY : 1 ≤ Y)
    {α c_late δ η v : ℝ} (hα : 1 < α) (hc_late : 0 < c_late) (hδ : 0 < δ) (hη : 0 < η)
    (hv : (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) ≤ v) :
    let m_late : ℕ := ⌈δ / η⌉₊
    v ^ (-c_late) ≤ ((m_late.factorial : ℝ) * (α / c_late) ^ m_late) * (Y : ℝ) ^ (-δ) := by
  intro m_late
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hα_pos : 0 < α := by linarith
  have hB_pos : (0 : ℝ) < (Y : ℝ) ^ η := Real.rpow_pos_of_pos hY_pos η
  have hZinv_pos : 0 < (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) :=
    Real.rpow_pos_of_pos (Real.exp_pos _) _
  have hv_pos : 0 < v := lt_of_lt_of_le hZinv_pos hv
  let t : ℝ := (c_late / α) * (Y : ℝ) ^ η
  have ht_pos : 0 < t := mul_pos (div_pos hc_late hα_pos) hB_pos
  have hlogv_ge : (Y : ℝ) ^ η / α ≤ Real.log v := by
    have h1 := Real.log_le_log hZinv_pos hv
    rw [Real.log_rpow (Real.exp_pos _), Real.log_exp] at h1
    linarith [show (1 / α) * (Y : ℝ) ^ η = (Y : ℝ) ^ η / α by ring]
  have hcl_ge : t ≤ c_late * Real.log v := by
    have h1 := mul_le_mul_of_nonneg_left hlogv_ge hc_late.le
    dsimp only [t]
    linarith [show c_late * ((Y : ℝ) ^ η / α) = (c_late / α) * (Y : ℝ) ^ η by ring]
  have hv_exp : v ^ (-c_late) ≤ (Real.exp t)⁻¹ := by
    rw [Real.rpow_def_of_pos hv_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  have hfact_pos : (0 : ℝ) < (m_late.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m_late)
  have hinv_exp : (Real.exp t)⁻¹ ≤ (m_late.factorial : ℝ) / t ^ m_late := by
    have h1 := pow_div_factorial_le_exp_local m_late ht_pos.le
    have h2 : t ^ m_late / (m_late.factorial : ℝ) > 0 := div_pos (pow_pos ht_pos m_late) hfact_pos
    have h3 := inv_anti₀ h2 h1
    rwa [inv_div] at h3
  have hm_eta : δ ≤ (m_late : ℝ) * η := by
    have h1 : δ / η ≤ (m_late : ℝ) := Nat.le_ceil (δ / η)
    exact (div_le_iff₀ hη).mp h1
  have hY_pow : ((Y : ℝ) ^ η) ^ (-(m_late : ℝ)) ≤ (Y : ℝ) ^ (-δ) := by
    rw [← Real.rpow_mul hY_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith)
  have halg : (m_late.factorial : ℝ) / t ^ m_late =
      ((m_late.factorial : ℝ) * (α / c_late) ^ m_late) * ((Y : ℝ) ^ η) ^ (-(m_late : ℝ)) := by
    dsimp only [t]
    rw [mul_pow, Real.rpow_neg hB_pos.le, Real.rpow_natCast, div_pow, ← div_eq_mul_inv]
    have hca : c_late ^ m_late ≠ 0 := pow_ne_zero m_late hc_late.ne'
    have hαm : α ^ m_late ≠ 0 := pow_ne_zero m_late hα_pos.ne'
    have hBm : ((Y : ℝ) ^ η) ^ m_late ≠ 0 := pow_ne_zero m_late hB_pos.ne'
    field_simp [hca, hαm, hBm]
    rw [← mul_pow, mul_div_cancel₀ _ hc_late.ne']
  have hcoeff_nn : 0 ≤ (m_late.factorial : ℝ) * (α / c_late) ^ m_late := by positivity
  calc v ^ (-c_late) ≤ (Real.exp t)⁻¹ := hv_exp
    _ ≤ (m_late.factorial : ℝ) / t ^ m_late := hinv_exp
    _ = ((m_late.factorial : ℝ) * (α / c_late) ^ m_late) * ((Y : ℝ) ^ η) ^ (-(m_late : ℝ)) := halg
    _ ≤ ((m_late.factorial : ℝ) * (α / c_late) ^ m_late) * (Y : ℝ) ^ (-δ) :=
        mul_le_mul_of_nonneg_left hY_pow hcoeff_nn

/-- **Complete Conditional Scale-Tower First-Landing Transfer (Paper 4, Theorem 1(b) / U1):**
Instantiates the concrete first-landing map `firstLanding T x` (with cemetery `none`), pushforward
probability `pushforwardProb`, and normalized harmonic shell `harmonicShellWeight` on `[X', 2X')`.
Let `Y ≥ 1`, `α > 1`, `Z = exp(Y^η)`, `0 < δ ≤ η D` and `Y ≤ Z^{1/α}`. Given atomic `(T)` inputs (one-sided comparison
of `H_v S_{v^{α^2}}` with `H_v S_{v^α}` up to `C_TV (log v)^{-D}`, narrow-shell domination of `H_x H_{X'}` by
`C_H · H_x S_{x^α}` (`C_H ≥ 1`) up to `C_TV (log x)^{-D}`, late/cemetery landing decay `C_late · v^{-c_late}` for ANY `c_late > 0`, with
NO `δ ≤ c_late` restriction) and finite-range bounds on `X' ≤ Z` and `S_{u^α}` (`Z^{1/α} < u ≤ Z`), completes the induction and
dyadic-shell summation over `1 ≤ n ≤ X` with explicit deadline
`C_dead = C_fin + (log 2)⁻¹ + (C_step + α) / (α - 1)` depending ONLY on `(C_fin, C_step, α)`. -/
theorem conditional_scale_tower_transfer
    (T : ℤ → ℤ) {Y : ℤ} (hY : 1 ≤ Y)
    {α D C_step C_TV C_late C_H C_fin C_base c_late δ η : ℝ}
    (hα : 1 < α) (hD : 0 < D) (hC_step : 0 < C_step)
    (hC_TV : 0 ≤ C_TV) (hC_late : 0 ≤ C_late) (hC_H : 1 ≤ C_H)
    (hC_fin : 0 ≤ C_fin) (hC_base : 0 ≤ C_base)
    (hc_late : 0 < c_late) (hδ : 0 < δ) (hη : 0 < η)
    (hδD : δ ≤ η * D)
    (hYZ : (Y : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α))
    (suppS : ℝ → Finset ℤ) (wS : ℝ → ℤ → ℝ)
    (hwS_nn : ∀ (z : ℝ) (n : ℤ), 0 ≤ wS z n)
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
          (harmonicShellWeight X' n) 0 ≤ C_late * x ^ (-c_late))
    (hFinShell : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ Real.exp ((Y : ℝ) ^ η) →
      (((@Finset.filter ℤ (staysAbove T Y ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊) (Classical.decPred _)
          (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
        C_base * (X' : ℝ) * (Y : ℝ) ^ (-δ))
    (hBaseS : ∀ u : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) < u → u ≤ Real.exp ((Y : ℝ) ^ η) →
      ∑ n ∈ suppS (u ^ α),
        @ite ℝ (staysAbove T Y ⌈C_fin * Real.log (2 * u)⌉₊ n) (Classical.propDecidable _)
          (wS (u ^ α) n) 0 ≤ C_base * (Y : ℝ) ^ (-δ)) :
    let m_late : ℕ := ⌈δ / η⌉₊
    let K_late : ℝ := (m_late.factorial : ℝ) * (α / c_late) ^ m_late
    let C_dead : ℝ := C_fin + (Real.log 2)⁻¹ + (C_step + α) / (α - 1)
    let K_shell : ℝ := max C_base
      (2 * (C_H * (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) +
          C_late * K_late / (1 - Real.exp (-(c_late * (α - 1) / α)))) +
        C_TV * α ^ D + C_late * K_late))
    (∀ X' : ℕ, 1 ≤ X' →
      (((@Finset.filter ℤ (staysAbove T Y ⌈C_dead * Real.log (2 * (X' : ℝ))⌉₊) (Classical.decPred _)
          (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
        K_shell * (X' : ℝ) * (Y : ℝ) ^ (-δ)) ∧
    (∀ X : ℕ, 1 ≤ X →
      (((@Finset.filter ℤ (staysAbove T Y ⌈C_dead * Real.log (2 * (X : ℝ))⌉₊) (Classical.decPred _)
          (Finset.Icc (1 : ℤ) (X : ℤ))).card : ℕ) : ℝ) ≤
        2 * K_shell * (X : ℝ) * (Y : ℝ) ^ (-δ)) := by
  intro m_late K_late C_dead K_shell
  let Z : ℝ := Real.exp ((Y : ℝ) ^ η)
  have hY_ge1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by linarith
  have hα_pos : 0 < α := by linarith
  have hB_ge1 : (1 : ℝ) ≤ (Y : ℝ) ^ η := Real.one_le_rpow hY_ge1 hη.le
  have hB_pos : (0 : ℝ) < (Y : ℝ) ^ η := by linarith
  have hZ_pos : 0 < Z := Real.exp_pos _
  have hlogZ : Real.log Z = (Y : ℝ) ^ η := Real.log_exp _
  have hZ_inv_pos : 0 < Z ^ (1 / α) := Real.rpow_pos_of_pos hZ_pos _
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hY_pow_D : ((Y : ℝ) ^ η) ^ (-D) ≤ (Y : ℝ) ^ (-δ) := by
    rw [← Real.rpow_mul hY_pos.le]
    exact Real.rpow_le_rpow_of_exponent_le hY_ge1 (by linarith)
  have hK_late_nn : 0 ≤ K_late := by dsimp only [K_late]; positivity
  have hC_dead_ge_fin : C_fin ≤ C_dead := by
    dsimp only [C_dead]
    have h1 : 0 < (Real.log 2)⁻¹ := inv_pos.mpr hln2_pos
    have h2 : 0 < (C_step + α) / (α - 1) := div_pos (by linarith) (by linarith)
    linarith
  have hshell : ∀ X' : ℕ, 1 ≤ X' →
      (((@Finset.filter ℤ (staysAbove T Y ⌈C_dead * Real.log (2 * (X' : ℝ))⌉₊) (Classical.decPred _)
          (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
        K_shell * (X' : ℝ) * (Y : ℝ) ^ (-δ) := by
    intro X' hX'
    have hX'_pos : (0 : ℝ) < (X' : ℝ) := by exact_mod_cast hX'
    have hX'_ge1 : (1 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'
    have h2X'_ge2 : (2 : ℝ) ≤ 2 * (X' : ℝ) := by linarith
    have hlog2X'_ge : Real.log 2 ≤ Real.log (2 * (X' : ℝ)) :=
      Real.log_le_log (by norm_num) h2X'_ge2
    have hlog2X'_pos : 0 < Real.log (2 * (X' : ℝ)) := lt_of_lt_of_le hln2_pos hlog2X'_ge
    by_cases hleZ : (X' : ℝ) ≤ Z
    · -- Finite-range shell `X' ≤ Z`
      have hceil_le : ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊ ≤ ⌈C_dead * Real.log (2 * (X' : ℝ))⌉₊ :=
        Nat.ceil_mono (mul_le_mul_of_nonneg_right hC_dead_ge_fin hlog2X'_pos.le)
      have hsub : @Finset.filter ℤ (staysAbove T Y ⌈C_dead * Real.log (2 * (X' : ℝ))⌉₊) (Classical.decPred _)
            (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) ⊆
          @Finset.filter ℤ (staysAbove T Y ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊) (Classical.decPred _)
            (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) := by
        intro n hn
        simp only [Finset.mem_filter] at hn ⊢
        exact ⟨hn.1, fun j hj => hn.2 j (le_trans hj hceil_le)⟩
      have hcard_le : (((@Finset.filter ℤ (staysAbove T Y ⌈C_dead * Real.log (2 * (X' : ℝ))⌉₊)
            (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
          C_base * (X' : ℝ) * (Y : ℝ) ^ (-δ) :=
        le_trans (by exact_mod_cast Finset.card_le_card hsub) (hFinShell X' hX' hleZ)
      have hK_ge : C_base ≤ K_shell := le_max_left _ _
      exact hcard_le.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hK_ge hX'_pos.le) (Real.rpow_pos_of_pos hY_pos _).le)
    · -- Tower shell `X' > Z`
      push Not at hleZ
      let x : ℝ := (X' : ℝ) ^ (1 / α)
      have hx_pos : 0 < x := Real.rpow_pos_of_pos hX'_pos _
      have hlogx : Real.log x = Real.log (X' : ℝ) / α := by
        dsimp only [x]; rw [Real.log_rpow hX'_pos]; ring
      have hZ_lt_xpow : Z < x ^ α := by
        dsimp only [x]
        rw [← Real.rpow_mul hX'_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
        exact hleZ
      have hx_gt_Zinv : Z ^ (1 / α) < x :=
        Real.rpow_lt_rpow hZ_pos.le hleZ (one_div_pos.mpr hα_pos)
      have hlogx_pos : 0 < Real.log x := by
        have : 1 < x := lt_of_le_of_lt (le_trans hY_ge1 hYZ) hx_gt_Zinv
        exact Real.log_pos this
      have hex_m : ∃ m : ℕ, x ^ (α ^ (-(m : ℝ))) ≤ Z := by
        obtain ⟨m, hm⟩ := exists_nat_gt ((Real.log x / Real.log Z) / (α - 1))
        refine ⟨m, ?_⟩
        have hαm : Real.log x / Real.log Z ≤ α ^ m := by
          have h1 : Real.log x / Real.log Z < (m : ℝ) * (α - 1) :=
            (div_lt_iff₀ (by linarith : 0 < α - 1)).mp hm
          linarith [bernoulli_ge_one_add hα m]
        have hαm_pos : 0 < α ^ m := pow_pos hα_pos m
        have hlog_le : Real.log x * α ^ (-(m : ℝ)) ≤ Real.log Z := by
          rw [Real.rpow_neg hα_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
            div_le_iff₀ hαm_pos]
          have hlogZ_pos : 0 < Real.log Z := by rw [hlogZ]; exact hB_pos
          have hmul := mul_le_mul_of_nonneg_right hαm hlogZ_pos.le
          rw [div_mul_cancel₀ _ hlogZ_pos.ne', mul_comm (α ^ m)] at hmul
          exact hmul
        rw [Real.rpow_def_of_pos hx_pos]
        exact (Real.exp_le_exp.mpr hlog_le).trans (Real.exp_log hZ_pos).le
      classical
      let j : ℕ := Nat.find hex_m
      let u : ℝ := x ^ (α ^ (-(j : ℝ)))
      have hu_pos : 0 < u := Real.rpow_pos_of_pos hx_pos _
      have hu_le_Z : u ≤ Z := Nat.find_spec hex_m
      have hu_gt_Zinv : Z ^ (1 / α) < u := by
        cases hj : j with
        | zero =>
          dsimp only [u]
          rw [hj]; simpa using hx_gt_Zinv
        | succ m =>
          have hnot : ¬ x ^ (α ^ (-(m : ℝ))) ≤ Z := Nat.find_min hex_m (by omega)
          push Not at hnot
          have hu_pow : u ^ α = x ^ (α ^ (-(m : ℝ))) := by
            dsimp only [u]
            rw [hj, ← Real.rpow_mul hx_pos.le]
            congr 1
            calc α ^ (-((m + 1 : ℕ) : ℝ)) * α
                = α ^ (-((m + 1 : ℕ) : ℝ)) * α ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = α ^ (-((m + 1 : ℕ) : ℝ) + 1) := (Real.rpow_add hα_pos _ _).symm
              _ = α ^ (-(m : ℝ)) := by congr 1; push_cast; ring
          have h1 : Z < u ^ α := hu_pow ▸ hnot
          have h2 := Real.rpow_lt_rpow hZ_pos.le h1 (one_div_pos.mpr hα_pos)
          rwa [← Real.rpow_mul hu_pos.le, mul_one_div_cancel hα_pos.ne', Real.rpow_one] at h2
      let xSeq : ℕ → ℝ := fun i => u ^ (α ^ i)
      have hxSeq_pos : ∀ i : ℕ, 0 < xSeq i := fun i => Real.rpow_pos_of_pos hu_pos _
      have hxSeq_j : xSeq j = x := by
        dsimp only [xSeq, u]
        rw [← Real.rpow_mul hx_pos.le, ← Real.rpow_natCast α j, ← Real.rpow_add hα_pos,
          neg_add_cancel, Real.rpow_zero, Real.rpow_one]
      have hlogu_gt : (Y : ℝ) ^ η / α < Real.log u := by
        have h1 : Real.log (Z ^ (1 / α)) < Real.log u := Real.log_lt_log hZ_inv_pos hu_gt_Zinv
        rw [Real.log_rpow hZ_pos, hlogZ] at h1
        linarith [show (1 / α) * (Y : ℝ) ^ η = (Y : ℝ) ^ η / α by ring]
      have hlogu_pos : 0 < Real.log u := lt_trans (div_pos hB_pos hα_pos) hlogu_gt
      have hxSeq_ge_Zinv : ∀ i : ℕ, Z ^ (1 / α) ≤ xSeq i := by
        intro i
        have hu_gt1 : 1 ≤ u := le_trans (le_trans hY_ge1 hYZ) hu_gt_Zinv.le
        have hαi_ge1 : (1 : ℝ) ≤ α ^ i := one_le_pow₀ hα.le
        exact hu_gt_Zinv.le.trans (by
          simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hu_gt1 hαi_ge1)
      have hlog_xSeq : ∀ i : ℕ, Real.log (xSeq i) = α ^ i * Real.log u := by
        intro i; dsimp only [xSeq]; rw [Real.log_rpow hu_pos, mul_comm]
      have hlog_xSeq_ge : ∀ i : ℕ, α ^ ((i : ℝ) - 1) * (Y : ℝ) ^ η ≤ Real.log (xSeq i) := by
        intro i
        rw [hlog_xSeq i]
        have h1 : α ^ ((i : ℝ) - 1) * (Y : ℝ) ^ η = α ^ i * ((Y : ℝ) ^ η / α) := by
          rw [Real.rpow_sub hα_pos, Real.rpow_natCast, Real.rpow_one]; ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left hlogu_gt.le (pow_nonneg hα_pos.le i)
      let t0 : ℕ := ⌈C_fin * Real.log (2 * u)⌉₊
      let stepK : ℕ → ℕ := fun i => ⌈C_step * Real.log (xSeq i)⌉₊
      let cumK : ℕ → ℕ := fun m => t0 + ∑ i ∈ Finset.range m, stepK i
      -- Tower induction on `S_{xSeq m ^ α}`
      have htower_ind : ∀ m : ℕ, m ≤ j →
          ∑ n ∈ suppS ((xSeq m) ^ α),
            @ite ℝ (staysAbove T Y (cumK m) n) (Classical.propDecidable _)
              (wS ((xSeq m) ^ α) n) 0 ≤
          C_base * (Y : ℝ) ^ (-δ) +
            C_TV * (∑ i ∈ Finset.range m, (Real.log (xSeq i)) ^ (-D)) +
            C_late * (∑ i ∈ Finset.range m, (xSeq i) ^ (-c_late)) := by
        intro m
        induction m with
        | zero =>
          intro _
          have hx0 : xSeq 0 = u := by simp [xSeq]
          simp only [hx0, cumK, Finset.sum_range_zero, add_zero, mul_zero]
          exact hBaseS u hu_gt_Zinv hu_le_Z
        | succ m ih =>
          intro hm
          have hxm_eq : (xSeq (m + 1)) ^ α = (xSeq m) ^ (α ^ (2 : ℕ)) := by
            dsimp only [xSeq]
            rw [← Real.rpow_mul hu_pos.le, ← Real.rpow_mul hu_pos.le, pow_succ, sq]
            congr 1; ring
          have hY_le_fl : Y ≤ ⌊xSeq m⌋ :=
            Int.le_floor.mpr (hYZ.trans (hxSeq_ge_Zinv m))
          have hcum_eq : cumK (m + 1) = stepK m + cumK m := by
            dsimp only [cumK]; rw [Finset.sum_range_succ]; omega
          have hstep_m := firstLanding_one_step_transfer T hY_le_fl (stepK m) (cumK m)
            (suppS ((xSeq m) ^ (α ^ (2 : ℕ)))) (suppS ((xSeq m) ^ α))
            (wS ((xSeq m) ^ (α ^ (2 : ℕ)))) (wS ((xSeq m) ^ α))
            (fun n _ => hwS_nn _ n) (fun n _ => hwS_nn _ n) (by norm_num : (0 : ℝ) ≤ 1)
            (by simpa [one_mul] using hTV (xSeq m) (hxSeq_ge_Zinv m) _)
            (hLateS (xSeq m) (hxSeq_ge_Zinv m))
          rw [one_mul] at hstep_m
          rw [hxm_eq, hcum_eq]
          have hih := ih (by omega)
          rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
          linarith
      -- Sum the TV error and late error across `i < j`
      have hTV_sum : ∑ i ∈ Finset.range j, (Real.log (xSeq i)) ^ (-D) ≤
          α ^ D / (1 - α ^ (-D)) * (Y : ℝ) ^ (-δ) := by
        have h1 := (scale_tower_geometric_sums hα hD hB_pos (fun i => Real.log (xSeq i))
          hlog_xSeq_ge).1 j
        have h2 : α ^ D * ((Y : ℝ) ^ η) ^ (-D) / (1 - α ^ (-D)) =
            α ^ D / (1 - α ^ (-D)) * ((Y : ℝ) ^ η) ^ (-D) := by ring
        have hden : 0 < 1 - α ^ (-D) :=
          sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg hα (by linarith))
        have h3 : α ^ D / (1 - α ^ (-D)) * ((Y : ℝ) ^ η) ^ (-D) ≤
            α ^ D / (1 - α ^ (-D)) * (Y : ℝ) ^ (-δ) :=
          mul_le_mul_of_nonneg_left hY_pow_D
            (div_nonneg (Real.rpow_pos_of_pos hα_pos _).le hden.le)
        linarith
      let rLate : ℝ := Real.exp (-(c_late * (α - 1) / α))
      have hrLate_pos : 0 < rLate := Real.exp_pos _
      have hrLate_lt1 : rLate < 1 := by
        dsimp only [rLate]
        rw [Real.exp_lt_one_iff]
        have : 0 < c_late * (α - 1) / α := div_pos (mul_pos hc_late (by linarith)) hα_pos
        linarith
      have hLate_sum : ∑ i ∈ Finset.range j, (xSeq i) ^ (-c_late) ≤
          (K_late / (1 - rLate)) * (Y : ℝ) ^ (-δ) := by
        have hterm : ∀ i ∈ Finset.range j, (xSeq i) ^ (-c_late) ≤ K_late * (Y : ℝ) ^ (-δ) * rLate ^ i := by
          intro i _
          have hlogu_ge_inv : 1 / α ≤ Real.log u :=
            le_trans (div_le_div_of_nonneg_right hB_ge1 hα_pos.le) hlogu_gt.le
          have hbern : 1 + (i : ℝ) * (α - 1) ≤ α ^ i := bernoulli_ge_one_add hα i
          have hexp_ge : c_late * Real.log u + (i : ℝ) * (c_late * (α - 1) / α) ≤
              c_late * (α ^ i * Real.log u) := by
            have h1 : (i : ℝ) * (c_late * (α - 1) / α) ≤ (i : ℝ) * (c_late * (α - 1) * Real.log u) := by
              have hsub : c_late * (α - 1) / α ≤ c_late * (α - 1) * Real.log u := by
                have := mul_le_mul_of_nonneg_left hlogu_ge_inv
                  (mul_nonneg hc_late.le (by linarith : 0 ≤ α - 1))
                rwa [mul_one_div] at this
              exact mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg i)
            have h2 : c_late * Real.log u + (i : ℝ) * (c_late * (α - 1) * Real.log u) =
                (1 + (i : ℝ) * (α - 1)) * (c_late * Real.log u) := by ring
            have h3 := mul_le_mul_of_nonneg_right hbern (mul_nonneg hc_late.le hlogu_pos.le)
            have h4 : α ^ i * (c_late * Real.log u) = c_late * (α ^ i * Real.log u) := by ring
            linarith
          have hpow_eq : (xSeq i) ^ (-c_late) = Real.exp (-(c_late * (α ^ i * Real.log u))) := by
            rw [Real.rpow_def_of_pos (hxSeq_pos i), hlog_xSeq i]; congr 1; ring
          have hrhs_eq : u ^ (-c_late) * rLate ^ i =
              Real.exp (-(c_late * Real.log u + (i : ℝ) * (c_late * (α - 1) / α))) := by
            rw [Real.rpow_def_of_pos hu_pos, ← Real.exp_nat_mul, ← Real.exp_add]
            congr 1; ring
          have hu_le : u ^ (-c_late) ≤ K_late * (Y : ℝ) ^ (-δ) :=
            rpow_neg_late_le_of_ge_Zinv hY hα hc_late hδ hη hu_gt_Zinv.le
          calc (xSeq i) ^ (-c_late)
              = Real.exp (-(c_late * (α ^ i * Real.log u))) := hpow_eq
            _ ≤ Real.exp (-(c_late * Real.log u + (i : ℝ) * (c_late * (α - 1) / α))) :=
                Real.exp_le_exp.mpr (by linarith)
            _ = u ^ (-c_late) * rLate ^ i := hrhs_eq.symm
            _ ≤ K_late * (Y : ℝ) ^ (-δ) * rLate ^ i :=
                mul_le_mul_of_nonneg_right hu_le (pow_nonneg hrLate_pos.le i)
        calc ∑ i ∈ Finset.range j, (xSeq i) ^ (-c_late)
            ≤ ∑ i ∈ Finset.range j, K_late * (Y : ℝ) ^ (-δ) * rLate ^ i := Finset.sum_le_sum hterm
          _ = K_late * (Y : ℝ) ^ (-δ) * ∑ i ∈ Finset.range j, rLate ^ i := (Finset.mul_sum _ _ _).symm
          _ ≤ K_late * (Y : ℝ) ^ (-δ) * (rLate ^ 0 / (1 - rLate)) := by
              rw [Finset.range_eq_Ico]
              exact mul_le_mul_of_nonneg_left
                (geom_sum_Ico_le_of_lt_one hrLate_pos.le hrLate_lt1)
                (mul_nonneg hK_late_nn (Real.rpow_pos_of_pos hY_pos _).le)
          _ = (K_late / (1 - rLate)) * (Y : ℝ) ^ (-δ) := by rw [pow_zero]; ring
      -- Top narrow-shell step on `harmonicShellWeight X'`
      have hY_le_flx : Y ≤ ⌊x⌋ := Int.le_floor.mpr (hYZ.trans hx_gt_Zinv.le)
      have htop := firstLanding_one_step_transfer T hY_le_flx (stepK j) (cumK j)
        (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) (suppS (x ^ α))
        (harmonicShellWeight X') (wS (x ^ α))
        (harmonicShell_nonneg_and_dominates hX' (fun _ => True)).1 (fun n _ => hwS_nn _ n)
        (by linarith : 0 ≤ C_H)
        (hNarrow X' hleZ _)
        (by simpa only [stepK, hxSeq_j] using hLateH X' hleZ)
      have hlogx_bound : (Real.log x) ^ (-D) ≤ α ^ D * (Y : ℝ) ^ (-δ) := by
        have hlogx_ge : (Y : ℝ) ^ η / α ≤ Real.log x := by
          have h1 : Real.log (Z ^ (1 / α)) ≤ Real.log x := Real.log_le_log hZ_inv_pos hx_gt_Zinv.le
          rw [Real.log_rpow hZ_pos, hlogZ] at h1
          linarith [show (1 / α) * (Y : ℝ) ^ η = (Y : ℝ) ^ η / α by ring]
        have hpos_div : 0 < (Y : ℝ) ^ η / α := div_pos hB_pos hα_pos
        calc (Real.log x) ^ (-D)
            ≤ ((Y : ℝ) ^ η / α) ^ (-D) := Real.rpow_le_rpow_of_nonpos hpos_div hlogx_ge (by linarith)
          _ = α ^ D * ((Y : ℝ) ^ η) ^ (-D) := by
              rw [Real.div_rpow hB_pos.le hα_pos.le, Real.rpow_neg hα_pos.le, div_inv_eq_mul, mul_comm]
          _ ≤ α ^ D * (Y : ℝ) ^ (-δ) :=
              mul_le_mul_of_nonneg_left hY_pow_D (Real.rpow_pos_of_pos hα_pos _).le
      have hx_late_bound : x ^ (-c_late) ≤ K_late * (Y : ℝ) ^ (-δ) :=
        rpow_neg_late_le_of_ge_Zinv hY hα hc_late hδ hη hx_gt_Zinv.le
      -- Explicit deadline bound `stepK j + cumK j ≤ ⌈C_dead * Real.log (2 * X')⌉₊`
      have hdead_le : stepK j + cumK j ≤ ⌈C_dead * Real.log (2 * (X' : ℝ))⌉₊ := by
        have hsum_step : ((∑ i ∈ Finset.range (j + 1), stepK i : ℕ) : ℝ) ≤
            (C_step + α) / (α - 1) * Real.log (X' : ℝ) := by
          have hterm_le : ∀ i ∈ Finset.range (j + 1),
              (stepK i : ℝ) ≤ (C_step + α) * Real.log (xSeq i) := by
            intro i _
            have h1 : (1 : ℝ) ≤ α * Real.log (xSeq i) := by
              have hge : 1 / α ≤ Real.log (xSeq i) := by
                have hlu : 1 / α ≤ Real.log u :=
                  le_trans (div_le_div_of_nonneg_right hB_ge1 hα_pos.le) hlogu_gt.le
                have hαi : (1 : ℝ) ≤ α ^ i := one_le_pow₀ hα.le
                rw [hlog_xSeq i]
                calc 1 / α = 1 * (1 / α) := (one_mul _).symm
                  _ ≤ α ^ i * Real.log u := mul_le_mul hαi hlu (by positivity) (by positivity)
              have := mul_le_mul_of_nonneg_left hge hα_pos.le
              rwa [mul_one_div_cancel hα_pos.ne'] at this
            have hceil_lt : (stepK i : ℝ) < C_step * Real.log (xSeq i) + 1 :=
              Nat.ceil_lt_add_one (mul_nonneg hC_step.le (by
                rw [hlog_xSeq i]; exact mul_nonneg (pow_nonneg hα_pos.le i) hlogu_pos.le))
            rw [add_mul]; linarith
          have hsum1 : ((∑ i ∈ Finset.range (j + 1), stepK i : ℕ) : ℝ) ≤
              (C_step + α) * (Real.log u * ∑ i ∈ Finset.range (j + 1), α ^ i) := by
            rw [Nat.cast_sum]
            calc ∑ i ∈ Finset.range (j + 1), (stepK i : ℝ)
                ≤ ∑ i ∈ Finset.range (j + 1), (C_step + α) * Real.log (xSeq i) :=
                  Finset.sum_le_sum hterm_le
              _ = (C_step + α) * ∑ i ∈ Finset.range (j + 1), α ^ i * Real.log u := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_; rw [hlog_xSeq i]
              _ = (C_step + α) * (Real.log u * ∑ i ∈ Finset.range (j + 1), α ^ i) := by
                  congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          have hgeom2 := (scale_tower_geometric_sums hα hD hB_pos (fun i => Real.log (xSeq i))
            hlog_xSeq_ge).2 j
          have hlog_eq : Real.log u * (α / (α - 1) * α ^ j) = Real.log (X' : ℝ) / (α - 1) := by
            have hux : α ^ j * Real.log u = Real.log (X' : ℝ) / α := by
              rw [← hlog_xSeq j, hxSeq_j, hlogx]
            calc Real.log u * (α / (α - 1) * α ^ j)
                = α / (α - 1) * (α ^ j * Real.log u) := by ring
              _ = α / (α - 1) * (Real.log (X' : ℝ) / α) := by rw [hux]
              _ = Real.log (X' : ℝ) / (α - 1) := by field_simp [hα_pos.ne']
          calc ((∑ i ∈ Finset.range (j + 1), stepK i : ℕ) : ℝ)
              ≤ (C_step + α) * (Real.log u * ∑ i ∈ Finset.range (j + 1), α ^ i) := hsum1
            _ ≤ (C_step + α) * (Real.log u * (α / (α - 1) * α ^ j)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left hgeom2 hlogu_pos.le) (by linarith)
            _ = (C_step + α) / (α - 1) * Real.log (X' : ℝ) := by rw [hlog_eq]; ring
        have ht0_le : (t0 : ℝ) ≤ (C_fin + (Real.log 2)⁻¹) * Real.log (2 * (X' : ℝ)) := by
          have h2u_le : 2 * u ≤ 2 * (X' : ℝ) := by linarith
          have hlog2u_pos : 0 ≤ Real.log (2 * u) :=
            Real.log_nonneg (by have : 1 ≤ u := le_trans (le_trans hY_ge1 hYZ) hu_gt_Zinv.le; linarith)
          have hlog2u_le : Real.log (2 * u) ≤ Real.log (2 * (X' : ℝ)) :=
            Real.log_le_log (by linarith) h2u_le
          have hceil_t0 : (t0 : ℝ) < C_fin * Real.log (2 * u) + 1 :=
            Nat.ceil_lt_add_one (mul_nonneg hC_fin hlog2u_pos)
          have h1_le : (1 : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (2 * (X' : ℝ)) := by
            rw [← div_eq_inv_mul, one_le_div hln2_pos]; exact hlog2X'_ge
          have hCfin_le := mul_le_mul_of_nonneg_left hlog2u_le hC_fin
          rw [add_mul]; linarith
        have hlogX'_le : Real.log (X' : ℝ) ≤ Real.log (2 * (X' : ℝ)) :=
          Real.log_le_log hX'_pos (by linarith)
        have htot_real : ((stepK j + cumK j : ℕ) : ℝ) ≤ C_dead * Real.log (2 * (X' : ℝ)) := by
          have hnat_eq : stepK j + cumK j = t0 + ∑ i ∈ Finset.range (j + 1), stepK i := by
            dsimp only [cumK]; rw [Finset.sum_range_succ]; omega
          rw [hnat_eq, Nat.cast_add]
          have h2 := mul_le_mul_of_nonneg_left hlogX'_le
            (div_nonneg (by linarith : 0 ≤ C_step + α) (by linarith : 0 ≤ α - 1))
          dsimp only [C_dead]
          rw [add_mul]; linarith
        have hceil_ge : ((stepK j + cumK j : ℕ) : ℝ) ≤ (⌈C_dead * Real.log (2 * (X' : ℝ))⌉₊ : ℝ) :=
          htot_real.trans (Nat.le_ceil _)
        exact_mod_cast hceil_ge
      have hsub_dead : @Finset.filter ℤ (staysAbove T Y ⌈C_dead * Real.log (2 * (X' : ℝ))⌉₊)
            (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) ⊆
          @Finset.filter ℤ (staysAbove T Y (stepK j + cumK j))
            (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) := by
        intro n hn
        simp only [Finset.mem_filter] at hn ⊢
        exact ⟨hn.1, fun m hm => hn.2 m (le_trans hm hdead_le)⟩
      have hdom := (harmonicShell_nonneg_and_dominates hX' (staysAbove T Y (stepK j + cumK j))).2
      have hbase_j := htower_ind j le_rfl
      rw [hxSeq_j] at hbase_j
      have hcomb_S : ∑ n ∈ suppS (x ^ α),
            @ite ℝ (staysAbove T Y (cumK j) n) (Classical.propDecidable _) (wS (x ^ α) n) 0 ≤
          (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - rLate)) * (Y : ℝ) ^ (-δ) := by
        have h1 := mul_le_mul_of_nonneg_left hTV_sum hC_TV
        have h2 := mul_le_mul_of_nonneg_left hLate_sum hC_late
        calc ∑ n ∈ suppS (x ^ α),
              @ite ℝ (staysAbove T Y (cumK j) n) (Classical.propDecidable _) (wS (x ^ α) n) 0
            ≤ C_base * (Y : ℝ) ^ (-δ) +
                C_TV * (α ^ D / (1 - α ^ (-D)) * (Y : ℝ) ^ (-δ)) +
                C_late * ((K_late / (1 - rLate)) * (Y : ℝ) ^ (-δ)) := by linarith
          _ = (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - rLate)) * (Y : ℝ) ^ (-δ) := by ring
      have hcomb_H : ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
            @ite ℝ (staysAbove T Y (stepK j + cumK j) n) (Classical.propDecidable _)
              (harmonicShellWeight X' n) 0 ≤
          (C_H * (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - rLate)) +
            C_TV * α ^ D + C_late * K_late) * (Y : ℝ) ^ (-δ) := by
        have h1 := mul_le_mul_of_nonneg_left hcomb_S (by linarith : 0 ≤ C_H)
        have h2 := mul_le_mul_of_nonneg_left hlogx_bound hC_TV
        have h3 := mul_le_mul_of_nonneg_left hx_late_bound hC_late
        calc ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
              @ite ℝ (staysAbove T Y (stepK j + cumK j) n) (Classical.propDecidable _)
                (harmonicShellWeight X' n) 0
            ≤ C_H * ((C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - rLate)) * (Y : ℝ) ^ (-δ)) +
                C_TV * (α ^ D * (Y : ℝ) ^ (-δ)) + C_late * (K_late * (Y : ℝ) ^ (-δ)) := by linarith
          _ = (C_H * (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - rLate)) +
                C_TV * α ^ D + C_late * K_late) * (Y : ℝ) ^ (-δ) := by ring
      have hK_ge2 : 2 * (C_H * (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - rLate)) +
            C_TV * α ^ D + C_late * K_late) ≤ K_shell := le_max_right _ _
      calc (((@Finset.filter ℤ (staysAbove T Y ⌈C_dead * Real.log (2 * (X' : ℝ))⌉₊)
              (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ)
          ≤ (((@Finset.filter ℤ (staysAbove T Y (stepK j + cumK j))
              (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) := by
              exact_mod_cast Finset.card_le_card hsub_dead
        _ ≤ 2 * (X' : ℝ) * ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
              @ite ℝ (staysAbove T Y (stepK j + cumK j) n) (Classical.propDecidable _)
                (harmonicShellWeight X' n) 0 := hdom
        _ ≤ 2 * (X' : ℝ) * ((C_H * (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) +
              C_late * K_late / (1 - rLate)) + C_TV * α ^ D + C_late * K_late) * (Y : ℝ) ^ (-δ)) :=
            mul_le_mul_of_nonneg_left hcomb_H (by positivity)
        _ = (2 * (C_H * (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) +
              C_late * K_late / (1 - rLate)) + C_TV * α ^ D + C_late * K_late)) * (X' : ℝ) * (Y : ℝ) ^ (-δ) := by ring
        _ ≤ K_shell * (X' : ℝ) * (Y : ℝ) ^ (-δ) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hK_ge2 hX'_pos.le) (Real.rpow_pos_of_pos hY_pos _).le
  refine ⟨hshell, fun X hX => ?_⟩
  let L : ℕ := Nat.log 2 X
  have hcover : @Finset.filter ℤ (staysAbove T Y ⌈C_dead * Real.log (2 * (X : ℝ))⌉₊)
        (Classical.decPred _) (Finset.Icc (1 : ℤ) (X : ℤ)) ⊆
      (Finset.range (L + 1)).biUnion fun m =>
        @Finset.filter ℤ (staysAbove T Y ⌈C_dead * Real.log (2 * ((2 ^ m : ℕ) : ℝ))⌉₊)
          (Classical.decPred _) (Finset.Ico ((2 ^ m : ℕ) : ℤ) (2 * ((2 ^ m : ℕ) : ℤ))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_Ico] at hn ⊢
    obtain ⟨⟨hn1, hnX⟩, hstay⟩ := hn
    let k : ℕ := n.toNat
    have hk_eq : (k : ℤ) = n := Int.toNat_of_nonneg (by omega)
    have hk1 : 1 ≤ k := by omega
    have hkX : k ≤ X := by omega
    let m : ℕ := Nat.log 2 k
    have hm_le : m ≤ L := Nat.log_mono_right hkX
    have hpow_le : 2 ^ m ≤ k := Nat.pow_log_le_self 2 (by omega)
    have hlt_pow : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) k
    have h2m_le_X : (2 ^ m : ℕ) ≤ X := le_trans hpow_le hkX
    have hC_dead_nn : 0 ≤ C_dead := le_trans hC_fin hC_dead_ge_fin
    have hdead_mono : ⌈C_dead * Real.log (2 * ((2 ^ m : ℕ) : ℝ))⌉₊ ≤
        ⌈C_dead * Real.log (2 * (X : ℝ))⌉₊ := by
      apply Nat.ceil_mono
      apply mul_le_mul_of_nonneg_left _ hC_dead_nn
      apply Real.log_le_log (by positivity)
      have hr : ((2 ^ m : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast h2m_le_X
      linarith
    refine ⟨m, Nat.lt_succ_of_le hm_le, ⟨?_, ?_⟩, fun j hj => hstay j (le_trans hj hdead_mono)⟩
    · rw [← hk_eq]; exact_mod_cast hpow_le
    · rw [← hk_eq]; have : k < 2 * 2 ^ m := by rw [pow_succ'] at hlt_pow; exact hlt_pow
      exact_mod_cast this
  have hK_nn : 0 ≤ K_shell := le_trans hC_base (le_max_left _ _)
  have hsum_pow : ∑ m ∈ Finset.range (L + 1), ((2 ^ m : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
    have hgeom : ∑ m ∈ Finset.range (L + 1), (2 : ℝ) ^ m = (2 : ℝ) ^ (L + 1) - 1 := by
      rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
    have h2L : (2 ^ L : ℕ) ≤ X := Nat.pow_log_le_self 2 (by omega)
    have h2L_real : (2 : ℝ) ^ L ≤ (X : ℝ) := by exact_mod_cast h2L
    calc ∑ m ∈ Finset.range (L + 1), ((2 ^ m : ℕ) : ℝ)
        = ∑ m ∈ Finset.range (L + 1), (2 : ℝ) ^ m := by simp
      _ = (2 : ℝ) ^ (L + 1) - 1 := hgeom
      _ ≤ 2 * (X : ℝ) := by rw [pow_succ']; linarith
  calc (((@Finset.filter ℤ (staysAbove T Y ⌈C_dead * Real.log (2 * (X : ℝ))⌉₊)
          (Classical.decPred _) (Finset.Icc (1 : ℤ) (X : ℤ))).card : ℕ) : ℝ)
      ≤ (((Finset.range (L + 1)).biUnion fun m =>
          @Finset.filter ℤ (staysAbove T Y ⌈C_dead * Real.log (2 * ((2 ^ m : ℕ) : ℝ))⌉₊)
            (Classical.decPred _) (Finset.Ico ((2 ^ m : ℕ) : ℤ) (2 * ((2 ^ m : ℕ) : ℤ)))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ m ∈ Finset.range (L + 1),
          (((@Finset.filter ℤ (staysAbove T Y ⌈C_dead * Real.log (2 * ((2 ^ m : ℕ) : ℝ))⌉₊)
            (Classical.decPred _) (Finset.Ico ((2 ^ m : ℕ) : ℤ) (2 * ((2 ^ m : ℕ) : ℤ)))).card : ℕ) : ℝ) := by
          rw [← Nat.cast_sum]
          exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ m ∈ Finset.range (L + 1), K_shell * ((2 ^ m : ℕ) : ℝ) * (Y : ℝ) ^ (-δ) := by
          refine Finset.sum_le_sum fun m _ => hshell (2 ^ m) (Nat.one_le_pow m 2 (by decide))
    _ = (K_shell * (Y : ℝ) ^ (-δ)) * ∑ m ∈ Finset.range (L + 1), ((2 ^ m : ℕ) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ => by ring
    _ ≤ (K_shell * (Y : ℝ) ^ (-δ)) * (2 * (X : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_pow
            (mul_nonneg hK_nn (Real.rpow_pos_of_pos hY_pos _).le)
    _ = 2 * K_shell * (X : ℝ) * (Y : ℝ) ^ (-δ) := by ring

/-- **Theorem 1(c) Selected-Window Contraction, Geometric Deviation Sum, and Refined 3-Prime Count
(Paper 4, Theorem 1(c)):**
1. *Selected window minimizer contraction:* If `ℓ > 0`, `log N ≥ 0`, `|U_ℓ - (μ + λ) ℓ| ≤ C_A √(ℓ log N)`,
   `U_{i^*} ≤ U_ℓ`, and `C_A √(log N / ℓ) ≤ -(μ + λ) / 2`, then `U_{i^*} ≤ ((μ + λ) / 2) ℓ`.
2. *Geometric square-root sum:* If `0 < c_0 < 1`, all `L_r ≥ 0`, and `L_{r+1} ≤ (1 - c_0) L_r` for all `r < s`,
   then `∑_{r < s} √(L_r) ≤ √(L_0) / (1 - √(1 - c_0))`.
3. *Refined 3-prime exceptional product count:* Any set of integers `3^{u_3} 5^{u_5} 7^{u_7}` whose
   prime exponents each lie in `[c_p - W, c_p + W]` has cardinality at most `(2 W + 1)^3`. -/
theorem decimal_polylog_window_and_prime_fiber_reduction :
    (∀ {μ lam C_A logN ℓ U_min U_ell : ℝ},
      0 < ℓ → 0 ≤ logN →
      U_min ≤ U_ell →
      |U_ell - (μ + lam) * ℓ| ≤ C_A * Real.sqrt (ℓ * logN) →
      C_A * Real.sqrt (logN / ℓ) ≤ -(μ + lam) / 2 →
      U_min ≤ ((μ + lam) / 2) * ℓ) ∧
    (∀ {c0 : ℝ} (_hc0 : 0 < c0) (_hc1 : c0 < 1) (L : ℕ → ℝ) (s : ℕ),
      (∀ r : ℕ, 0 ≤ L r) →
      (∀ r < s, L (r + 1) ≤ (1 - c0) * L r) →
      ∑ r ∈ Finset.range s, Real.sqrt (L r) ≤
        Real.sqrt (L 0) / (1 - Real.sqrt (1 - c0))) ∧
    (∀ (c3 c5 c7 W : ℕ),
      {A : ℕ | ∃ u3 u5 u7 : ℕ,
        c3 ≤ u3 + W ∧ u3 ≤ c3 + W ∧
        c5 ≤ u5 + W ∧ u5 ≤ c5 + W ∧
        c7 ≤ u7 + W ∧ u7 ≤ c7 + W ∧
        A = 3 ^ u3 * 5 ^ u5 * 7 ^ u7}.ncard ≤ (2 * W + 1) ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro μ lam C_A logN ℓ U_min U_ell hℓ hlogN hmin hdev hmargin
    have hsqrt_eq : Real.sqrt (ℓ * logN) = ℓ * Real.sqrt (logN / ℓ) := by
      have hsq : Real.sqrt (ℓ * logN) = Real.sqrt (ℓ ^ 2 * (logN / ℓ)) := by
        congr 1; field_simp [hℓ.ne']
      rw [hsq, Real.sqrt_mul (sq_nonneg ℓ), Real.sqrt_sq hℓ.le]
    have h1 := (abs_le.mp hdev).2
    rw [hsqrt_eq] at h1
    have h2 : C_A * (ℓ * Real.sqrt (logN / ℓ)) = ℓ * (C_A * Real.sqrt (logN / ℓ)) := by ring
    have h3 := mul_le_mul_of_nonneg_left hmargin hℓ.le
    linarith
  · intro c0 hc0 hc1 L s hL_nn hL_step
    let q : ℝ := Real.sqrt (1 - c0)
    have h1mc_pos : 0 < 1 - c0 := by linarith
    have hq_nn : 0 ≤ q := Real.sqrt_nonneg _
    have hq_lt1 : q < 1 := by
      dsimp only [q]
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hind : ∀ r ≤ s, Real.sqrt (L r) ≤ Real.sqrt (L 0) * q ^ r := by
      intro r
      induction r with
      | zero => intro _; simp
      | succ r ih =>
        intro hrs
        have hstep := hL_step r (by omega)
        have hsq := Real.sqrt_le_sqrt hstep
        rw [Real.sqrt_mul h1mc_pos.le] at hsq
        have hih := ih (by omega)
        calc Real.sqrt (L (r + 1))
            ≤ q * Real.sqrt (L r) := hsq
          _ ≤ q * (Real.sqrt (L 0) * q ^ r) := mul_le_mul_of_nonneg_left hih hq_nn
          _ = Real.sqrt (L 0) * q ^ (r + 1) := by rw [pow_succ]; ring
    calc ∑ r ∈ Finset.range s, Real.sqrt (L r)
        ≤ ∑ r ∈ Finset.range s, Real.sqrt (L 0) * q ^ r :=
          Finset.sum_le_sum fun r hr => hind r (Finset.mem_range.mp hr).le
      _ = Real.sqrt (L 0) * ∑ r ∈ Finset.range s, q ^ r := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt (L 0) * (q ^ 0 / (1 - q)) := by
          rw [Finset.range_eq_Ico]
          exact mul_le_mul_of_nonneg_left (geom_sum_Ico_le_of_lt_one hq_nn hq_lt1)
            (Real.sqrt_nonneg _)
      _ = Real.sqrt (L 0) / (1 - q) := by rw [pow_zero]; ring
  · intro c3 c5 c7 W
    let I3 := Finset.Icc (c3 - W) (c3 + W)
    let I5 := Finset.Icc (c5 - W) (c5 + W)
    let I7 := Finset.Icc (c7 - W) (c7 + W)
    let F : Finset ℕ := (I3 ×ˢ (I5 ×ˢ I7)).image (fun p => 3 ^ p.1 * 5 ^ p.2.1 * 7 ^ p.2.2)
    have hsub : {A : ℕ | ∃ u3 u5 u7 : ℕ,
        c3 ≤ u3 + W ∧ u3 ≤ c3 + W ∧
        c5 ≤ u5 + W ∧ u5 ≤ c5 + W ∧
        c7 ≤ u7 + W ∧ u7 ≤ c7 + W ∧
        A = 3 ^ u3 * 5 ^ u5 * 7 ^ u7} ⊆ (F : Set ℕ) := by
      rintro A ⟨u3, u5, u7, h3l, h3u, h5l, h5u, h7l, h7u, rfl⟩
      rw [Finset.mem_coe]
      refine Finset.mem_image.mpr ⟨(u3, (u5, u7)), ?_, rfl⟩
      simp only [Finset.mem_product, I3, I5, I7, Finset.mem_Icc]
      omega
    have hcard_Icc : ∀ c : ℕ, (Finset.Icc (c - W) (c + W)).card ≤ 2 * W + 1 := by
      intro c; rw [Nat.card_Icc]; omega
    calc _ ≤ (F : Set ℕ).ncard := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      _ = F.card := Set.ncard_coe_finset _
      _ ≤ (I3 ×ˢ (I5 ×ˢ I7)).card := Finset.card_image_le
      _ = I3.card * (I5.card * I7.card) := by rw [Finset.card_product, Finset.card_product]
      _ ≤ (2 * W + 1) * ((2 * W + 1) * (2 * W + 1)) :=
          Nat.mul_le_mul (hcard_Icc c3) (Nat.mul_le_mul (hcard_Icc c5) (hcard_Icc c7))
      _ = (2 * W + 1) ^ 3 := by ring

/-- **Theorem 1(a) Signed Exceptional-Shell Markov Count & Signed Record-Time Stopping
(Paper 4, Theorem 1(a)):**
1. *Signed exceptional-shell Markov count:* For base `b ≥ 2`, modulus `L ≥ 1` with `b ∣ L`,
   scale `Z = b^ℓ`, and ANY signed exceptional predicate `Exc : ℤ → Prop` periodic modulo
   `M = L * b^ℓ` whose residue classes obey, for some `t > 0` and `C_M ≥ 0`, the exponential-moment bound
   `∀ r : Fin M, Exc r → 1 ≤ exp (t * U_ell r)` with
   `(1 / M) ∑_{r : Fin M} exp (t * U_ell r) ≤ C_M · b^{-σ ℓ}`, the FULL signed shell
   `{m ∈ ℤ : Z ≤ |m| < b * Z}` (both positive and negative integers!) contains at most
   `2 · L · C_M · Z^{1 - σ}` exceptional integers.
2. *Signed record-time stopping:* For any orbit `orb : ℕ → ℤ`, `b ≥ 2`, `0 < λ < log b`,
   `X ≥ 1 / 4`, `Y ≥ 1`, and record predicate `IsRec` with `IsRec 0`: if every record `j` with
   `|orb j| > Y` satisfies `j ≤ λ⁻¹ log(4 X / |orb j|)` and admits a next record `j' > j` with
   `j' ≤ j + log_b |orb j|`, then some record `j ≤ ⌊λ⁻¹ log(4 X)⌋₊` achieves `|orb j| ≤ Y`. -/
theorem signed_shell_exceptional_count_and_record_stopping :
    (∀ (b L ℓ : ℕ) (_hb : 2 ≤ b) (_hL : 1 ≤ L) (_hbL : b ∣ L)
      (Exc : ℤ → Prop) (U_ell : Fin (L * b ^ ℓ) → ℝ) {t σ C_M : ℝ},
      0 < t → 0 ≤ C_M →
      (∀ m1 m2 : ℤ, m1 % ((L * b ^ ℓ : ℕ) : ℤ) = m2 % ((L * b ^ ℓ : ℕ) : ℤ) → (Exc m1 ↔ Exc m2)) →
      (∀ r : Fin (L * b ^ ℓ), Exc (r.val : ℤ) → 1 ≤ Real.exp (t * U_ell r)) →
      ((1 : ℝ) / ((L * b ^ ℓ : ℕ) : ℝ)) * ∑ r : Fin (L * b ^ ℓ), Real.exp (t * U_ell r) ≤
        C_M * (b : ℝ) ^ (-σ * (ℓ : ℝ)) →
      let Z : ℕ := b ^ ℓ
      let Shell : Finset ℤ :=
        Finset.Ico (Z : ℤ) ((b * Z : ℕ) : ℤ) ∪ Finset.Ioc (-((b * Z : ℕ) : ℤ)) (-(Z : ℤ))
      (((@Finset.filter ℤ Exc (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤
        2 * (L : ℝ) * C_M * ((Z : ℕ) : ℝ) ^ (1 - σ)) ∧
    (∀ (b : ℕ) (_hb : 2 ≤ b) {X Y lam : ℝ},
      (1 / 4 : ℝ) ≤ X → 1 ≤ Y → 0 < lam → lam < Real.log (b : ℝ) →
      ∀ (orb : ℕ → ℤ) (IsRec : ℕ → Prop),
        IsRec 0 →
        (∀ j : ℕ, IsRec j → Y < (|orb j| : ℝ) →
          (j : ℝ) ≤ lam⁻¹ * Real.log (4 * X / (|orb j| : ℝ)) ∧
          ∃ j' : ℕ, j < j' ∧ IsRec j' ∧
            (j' : ℝ) ≤ (j : ℝ) + Real.logb (b : ℝ) (|orb j| : ℝ)) →
        ∃ j : ℕ, IsRec j ∧ j ≤ ⌊lam⁻¹ * Real.log (4 * X)⌋₊ ∧ (|orb j| : ℝ) ≤ Y) := by
  constructor
  · intro b L ℓ hb hL hbL Exc U_ell t σ C_M _ht hCM hper hmark hmom Z Shell
    let M : ℕ := L * b ^ ℓ
    have hM_pos : 0 < M := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hb_le_L : b ≤ L := Nat.le_of_dvd (by omega) hbL
    have hbZ_le_M : b * Z ≤ M := Nat.mul_le_mul_right Z hb_le_L
    let Spos : Finset ℤ := Finset.Ico (Z : ℤ) ((b * Z : ℕ) : ℤ)
    let Sneg : Finset ℤ := Finset.Ioc (-((b * Z : ℕ) : ℤ)) (-(Z : ℤ))
    let modFin : ℤ → Fin M := fun m =>
      ⟨(m % (M : ℤ)).toNat, by
        have hnn : 0 ≤ m % (M : ℤ) := Int.emod_nonneg m (by exact_mod_cast hM_pos.ne')
        have hlt : m % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos m (by exact_mod_cast hM_pos)
        omega⟩
    have hmod_eq : ∀ m : ℤ, ((modFin m).val : ℤ) = m % (M : ℤ) := by
      intro m
      dsimp only [modFin]
      exact Int.toNat_of_nonneg (Int.emod_nonneg m (by exact_mod_cast hM_pos.ne'))
    let ExcFin : Finset (Fin M) := @Finset.filter (Fin M) (fun r => Exc (r.val : ℤ))
      (Classical.decPred _) Finset.univ
    have hpos_inj : Set.InjOn modFin (Spos : Set ℤ) := by
      intro x hx y hy heq
      have hx' := Finset.mem_Ico.mp (Finset.mem_coe.mp hx)
      have hy' := Finset.mem_Ico.mp (Finset.mem_coe.mp hy)
      have hmod : x % (M : ℤ) = y % (M : ℤ) := by
        rw [← hmod_eq x, ← hmod_eq y, heq]
      have hdiv : (M : ℤ) ∣ (x - y) :=
        ⟨x / (M : ℤ) - y / (M : ℤ), by
          have hx0 := Int.mul_ediv_add_emod x (M : ℤ)
          have hy0 := Int.mul_ediv_add_emod y (M : ℤ)
          linarith⟩
      have hlen : |x - y| < (M : ℤ) := by
        have hMZ : ((b * Z : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast hbZ_le_M
        have hZ0 : (0 : ℤ) ≤ (Z : ℤ) := by positivity
        rw [abs_lt]; constructor <;> omega
      rcases hdiv with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hne
        have habs1 : 1 ≤ |q| := Int.one_le_abs hne
        have habsM : (M : ℤ) ≤ |(M : ℤ) * q| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast hM_pos : (0 : ℤ) < (M : ℤ))]
          nlinarith
        rw [← hq] at habsM; omega
      rw [hq0, mul_zero] at hq; omega
    have hneg_inj : Set.InjOn modFin (Sneg : Set ℤ) := by
      intro x hx y hy heq
      have hx' := Finset.mem_Ioc.mp (Finset.mem_coe.mp hx)
      have hy' := Finset.mem_Ioc.mp (Finset.mem_coe.mp hy)
      have hmod : x % (M : ℤ) = y % (M : ℤ) := by
        rw [← hmod_eq x, ← hmod_eq y, heq]
      have hdiv : (M : ℤ) ∣ (x - y) :=
        ⟨x / (M : ℤ) - y / (M : ℤ), by
          have hx0 := Int.mul_ediv_add_emod x (M : ℤ)
          have hy0 := Int.mul_ediv_add_emod y (M : ℤ)
          linarith⟩
      have hlen : |x - y| < (M : ℤ) := by
        have hMZ : ((b * Z : ℕ) : ℤ) ≤ (M : ℤ) := by exact_mod_cast hbZ_le_M
        have hZ0 : (0 : ℤ) ≤ (Z : ℤ) := by positivity
        rw [abs_lt]; constructor <;> omega
      rcases hdiv with ⟨q, hq⟩
      have hq0 : q = 0 := by
        by_contra hne
        have habs1 : 1 ≤ |q| := Int.one_le_abs hne
        have habsM : (M : ℤ) ≤ |(M : ℤ) * q| := by
          rw [abs_mul, abs_of_pos (by exact_mod_cast hM_pos : (0 : ℤ) < (M : ℤ))]
          nlinarith
        rw [← hq] at habsM; omega
      rw [hq0, mul_zero] at hq; omega
    have hmap_sub : ∀ (S : Finset ℤ),
        (@Finset.filter ℤ Exc (Classical.decPred _) S).image modFin ⊆ ExcFin := by
      classical
      intro S r hr
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
      have hmE : Exc m := (Finset.mem_filter.mp hm).2
      simp only [ExcFin, Finset.mem_filter, Finset.mem_univ, true_and]
      have hmod_r : ((modFin m).val : ℤ) % (M : ℤ) = m % (M : ℤ) := by
        rw [hmod_eq m, Int.emod_emod]
      exact (hper _ _ hmod_r).mpr hmE
    have hpos_card : (@Finset.filter ℤ Exc (Classical.decPred _) Spos).card ≤ ExcFin.card := by
      classical
      have hinj : Set.InjOn modFin ((@Finset.filter ℤ Exc (Classical.decPred _) Spos) : Set ℤ) :=
        hpos_inj.mono (fun x hx => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (hmap_sub Spos)
    have hneg_card : (@Finset.filter ℤ Exc (Classical.decPred _) Sneg).card ≤ ExcFin.card := by
      classical
      have hinj : Set.InjOn modFin ((@Finset.filter ℤ Exc (Classical.decPred _) Sneg) : Set ℤ) :=
        hneg_inj.mono (fun x hx => Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).1)
      rw [← Finset.card_image_of_injOn hinj]
      exact Finset.card_le_card (hmap_sub Sneg)
    have hshell_card : (@Finset.filter ℤ Exc (Classical.decPred _) Shell).card ≤ 2 * ExcFin.card := by
      classical
      have hsub : @Finset.filter ℤ Exc (Classical.decPred _) Shell ⊆
          (@Finset.filter ℤ Exc (Classical.decPred _) Spos) ∪
            (@Finset.filter ℤ Exc (Classical.decPred _) Sneg) := by
        intro m hm
        simp only [Shell, Spos, Sneg, Finset.mem_filter, Finset.mem_union] at hm ⊢
        rcases hm.1 with h | h
        · exact Or.inl ⟨h, hm.2⟩
        · exact Or.inr ⟨h, hm.2⟩
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
    have hmark_card : (ExcFin.card : ℝ) ≤ ∑ r : Fin M, Real.exp (t * U_ell r) := by
      classical
      have h1 : (ExcFin.card : ℝ) ≤ ∑ r ∈ ExcFin, Real.exp (t * U_ell r) := by
        rw [← mul_one (ExcFin.card : ℝ), ← nsmul_eq_mul, ← Finset.sum_const]
        refine Finset.sum_le_sum fun r hr => ?_
        exact hmark r (Finset.mem_filter.mp hr).2
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun _ _ _ => (Real.exp_pos _).le)
    have hM_real_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    have hsum_le : ∑ r : Fin M, Real.exp (t * U_ell r) ≤ (M : ℝ) * (C_M * (b : ℝ) ^ (-σ * (ℓ : ℝ))) := by
      have := mul_le_mul_of_nonneg_left hmom hM_real_pos.le
      rw [← mul_assoc, mul_one_div_cancel hM_real_pos.ne', one_mul] at this
      exact this
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hZ_pow : ((Z : ℕ) : ℝ) ^ (1 - σ) = ((Z : ℕ) : ℝ) * (b : ℝ) ^ (-σ * (ℓ : ℝ)) := by
      have hZ_eq : ((Z : ℕ) : ℝ) = (b : ℝ) ^ (ℓ : ℝ) := by
        dsimp only [Z]; rw [Nat.cast_pow, Real.rpow_natCast]
      rw [hZ_eq, ← Real.rpow_mul hb_pos.le, ← Real.rpow_add hb_pos]
      congr 1; ring
    have hM_eq : (M : ℝ) = (L : ℝ) * ((Z : ℕ) : ℝ) := by
      dsimp only [M, Z]; push_cast; rfl
    calc (((@Finset.filter ℤ Exc (Classical.decPred _) Shell).card : ℕ) : ℝ)
        ≤ 2 * (ExcFin.card : ℝ) := by exact_mod_cast hshell_card
      _ ≤ 2 * ∑ r : Fin M, Real.exp (t * U_ell r) := by linarith
      _ ≤ 2 * ((M : ℝ) * (C_M * (b : ℝ) ^ (-σ * (ℓ : ℝ)))) := by linarith
      _ = 2 * (L : ℝ) * C_M * (((Z : ℕ) : ℝ) * (b : ℝ) ^ (-σ * (ℓ : ℝ))) := by rw [hM_eq]; ring
      _ = 2 * (L : ℝ) * C_M * ((Z : ℕ) : ℝ) ^ (1 - σ) := by rw [hZ_pow]
  · intro b hb X Y lam hX hY hlam hlam_lt orb IsRec hrec0 hstep
    have hb_gt1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
    have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb_gt1
    have h4X_ge1 : (1 : ℝ) ≤ 4 * X := by linarith
    have hlog4X_nn : 0 ≤ Real.log (4 * X) := Real.log_nonneg h4X_ge1
    let N : ℕ := ⌊lam⁻¹ * Real.log (4 * X)⌋₊
    have haux : ∀ (d j : ℕ), N + 1 - j ≤ d → IsRec j → j ≤ N →
        ∃ k : ℕ, IsRec k ∧ k ≤ N ∧ (|orb k| : ℝ) ≤ Y := by
      intro d
      induction d with
      | zero => intro j hd _ hjN; omega
      | succ d ih =>
        intro j hd hjrec hjN
        by_cases hle : (|orb j| : ℝ) ≤ Y
        · exact ⟨j, hjrec, hjN, hle⟩
        · push Not at hle
          obtain ⟨hj_bound, j', hjj', hj'rec, hj'_bound⟩ := hstep j hjrec hle
          have hm_gt1 : (1 : ℝ) < (|orb j| : ℝ) := lt_of_le_of_lt hY hle
          have hm_pos : (0 : ℝ) < (|orb j| : ℝ) := by linarith
          have hlogm_nn : 0 ≤ Real.log (|orb j| : ℝ) := Real.log_nonneg hm_gt1.le
          have hinv_le : (Real.log (b : ℝ))⁻¹ ≤ lam⁻¹ :=
            (inv_le_inv₀ hlogb_pos hlam).mpr hlam_lt.le
          have hlog_div : Real.log (4 * X / (|orb j| : ℝ)) =
              Real.log (4 * X) - Real.log (|orb j| : ℝ) :=
            Real.log_div (by linarith) hm_pos.ne'
          have hj'_real : (j' : ℝ) ≤ lam⁻¹ * Real.log (4 * X) := by
            have hlogb_eq : Real.logb (b : ℝ) (|orb j| : ℝ) =
                (Real.log (b : ℝ))⁻¹ * Real.log (|orb j| : ℝ) := by
              unfold Real.logb; ring
            have hdiff := mul_le_mul_of_nonneg_right hinv_le hlogm_nn
            rw [hlog_div] at hj_bound
            rw [hlogb_eq] at hj'_bound
            linarith
          have hj'N : j' ≤ N := Nat.le_floor hj'_real
          exact ih j' (by omega) hj'rec hj'N
    exact haux (N + 1) 0 (by omega) hrec0 (Nat.zero_le N)

end CollatzBarriers

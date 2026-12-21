/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# CollatzBarriers.Sanity

Kernel-checked sanity suite for `Challenge.lean`:
1. Affirmative and negative named theorem tests covering all 77 public definitions
   and inductives exposed in `Challenge.lean`.
2. Exact kernel-bound hypothesis-satisfiability witnesses (`∃ b₁, …, ∃ bₙ, True`) for every
   binder-bearing compared theorem in `Challenge.lean`.

Generated and checked by AI systems.
-/

@[expose] public section

namespace CollatzBarriers.Sanity

/-! ## Part 1: Affirmative and Negative Tests for All 77 Challenge Definitions -/

theorem binaryEntropy_aff : binaryEntropy (1 / 2) = 1 := by
  unfold binaryEntropy Real.logb
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv,
    neg_div, div_self hln2.ne']
  norm_num

theorem binaryEntropy_neg : binaryEntropy (1 / 2) ≠ 0 := by
  rw [binaryEntropy_aff]; norm_num

theorem decDigit_aff : decDigit 0 = 5 := rfl
theorem decDigit_neg : decDigit 0 ≠ 1 := by decide

theorem decEvenChart_aff : decEvenChart 1 = 3 := rfl
theorem decEvenChart_neg : decEvenChart 1 ≠ 0 := by decide

theorem decOddChart_aff : decOddChart 0 = 3 := rfl
theorem decOddChart_neg : decOddChart 0 ≠ 0 := by decide

theorem barrierVec_aff : barrierVec 0 = 10000000000 := rfl
theorem barrierVec_neg : barrierVec 0 ≠ 0 := by decide

theorem barrierCeil10_aff : barrierCeil10 0 = 11040214744 := rfl
theorem barrierCeil10_neg : barrierCeil10 0 ≠ 0 := by decide

theorem barrierRNum_aff : barrierRNum = 4811771190836044491 := rfl
theorem barrierRNum_neg : barrierRNum ≠ 0 := by decide

theorem barrierRDen_aff : barrierRDen = 4829054255000000000 := rfl
theorem barrierRDen_neg : barrierRDen ≠ 0 := by decide

theorem decStationaryNum_aff : decStationaryNum 0 = 5 := rfl
theorem decStationaryNum_neg : decStationaryNum 0 ≠ 0 := by decide

theorem decReverseKernel_aff : decReverseKernel 0 0 = 1 / 2 := by
  unfold decReverseKernel decEvenChart decOddChart decDigit decStationaryNum
  norm_num

theorem decReverseKernel_nonedge : decReverseKernel 0 1 = 0 := by
  unfold decReverseKernel decEvenChart decOddChart decDigit decStationaryNum
  decide

theorem decReverseKernel_neg : decReverseKernel 0 1 ≠ 1 / 2 := by
  rw [decReverseKernel_nonedge]
  norm_num

theorem decReversePathAdmissible_aff :
    decReversePathAdmissible 1 (fun _ => (0 : Fin 5)) := by
  intro i
  left
  rfl

theorem decReversePathAdmissible_neg :
    ¬ decReversePathAdmissible 1 (fun k : Fin 2 => if k.val = 0 then (0 : Fin 5) else 1) := by
  intro h
  have h0 := h ⟨0, by decide⟩
  simp [decEvenChart, decOddChart, decDigit] at h0

theorem fiberOf_aff : fiberOf ({0, 1} : Finset ℕ) (fun x => x % 2) 0 = {0} := by
  ext x
  simp only [fiberOf, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem fiberOf_neg : fiberOf ({0, 1} : Finset ℕ) (fun x => x % 2) 0 ≠ ∅ := by
  rw [fiberOf_aff]
  exact Finset.singleton_ne_empty 0

theorem collisionCount_aff : collisionCount ({0, 1} : Finset ℕ) (fun x => x % 2) = 2 := by
  have hf0 : fiberOf ({0, 1} : Finset ℕ) (fun x => x % 2) 0 = {0} := fiberOf_aff
  have hf1 : fiberOf ({0, 1} : Finset ℕ) (fun x => x % 2) 1 = {1} := by
    ext x
    simp only [fiberOf, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    omega
  have himg : ({0, 1} : Finset ℕ).image (fun x => x % 2) = {0, 1} := by
    ext y
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩ <;> simp
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨1, Or.inr rfl, rfl⟩
  rw [collisionCount, himg, Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), hf0, hf1]
  simp

theorem collisionCount_neg : collisionCount ({0, 1} : Finset ℕ) (fun x => x % 2) ≠ 0 := by
  rw [collisionCount_aff]; decide

theorem T3_aff : T3 5 = 8 := rfl
theorem T3_neg : T3 5 ≠ 5 := by decide

theorem T10_aff : T10 5 = 13 := rfl
theorem T10_neg : T10 5 ≠ 5 := by decide

theorem spineT_aff : spineT 2 1 = 3 := rfl
theorem spineT_neg : spineT 2 1 ≠ 2 := by decide

theorem spineS_aff : spineS 2 0 = 4725 := rfl
theorem spineS_neg : spineS 2 0 ≠ 0 := by decide

theorem decAffineStep_aff : decAffineStep (0, 1, 0) true 0 = (3, 5, 1) := rfl
theorem decAffineStep_neg : decAffineStep (0, 1, 0) true 0 ≠ (0, 1, 0) := by decide

theorem decAffineWordAux_aff : decAffineWordAux 0 (0, 1, 0) [true] = (3, 5, 1) := rfl
theorem decAffineWordAux_neg : decAffineWordAux 0 (0, 1, 0) [true] ≠ (0, 1, 0) := by decide

theorem decAffineWord_aff : decAffineWord 0 [true] = (3, 5, 1) := rfl
theorem decAffineWord_neg : decAffineWord 0 [true] ≠ (0, 1, 0) := by decide

theorem decLoopWordA_aff : (decLoopWordA 0).length = 9 := rfl
theorem decLoopWordA_neg : (decLoopWordA 0).length ≠ 0 := by decide

theorem decLoopWordB_aff : (decLoopWordB 0).length = 9 := rfl
theorem decLoopWordB_neg : (decLoopWordB 0).length ≠ 0 := by decide

theorem decLoopWord0_aff : (decLoopWord0 0).length = 9 := rfl
theorem decLoopWord0_neg : (decLoopWord0 0).length ≠ 0 := by decide

theorem decLoopProd_aff : decLoopProd 0 = 15 := rfl
theorem decLoopProd_neg : decLoopProd 0 ≠ 0 := by decide

theorem decLoopDelta_aff : decLoopDelta 0 = 320 := rfl
theorem decLoopDelta_neg : decLoopDelta 0 ≠ 0 := by decide

theorem cap24FirstV_aff : cap24FirstV 0 = 2 := rfl
theorem cap24FirstV_neg : cap24FirstV 0 ≠ 1 := by decide

theorem cap24NextH_aff : cap24NextH 0 2 = 1 := rfl
theorem cap24NextH_neg : cap24NextH 0 2 ≠ 0 := by decide

theorem dirichletKernel_aff : dirichletKernel 0 0 = 1 := by
  unfold dirichletKernel; simp

theorem dirichletKernel_neg : dirichletKernel 0 0 ≠ 0 := by
  rw [dirichletKernel_aff]; norm_num

theorem fejerKernel_aff : fejerKernel 1 0 = 1 := by
  unfold fejerKernel; simp

theorem fejerKernel_neg : fejerKernel 1 0 ≠ 0 := by
  rw [fejerKernel_aff]; norm_num

theorem finDFT_aff : finDFT 1 (fun _ => 1) 0 = 1 := by
  unfold finDFT; simp

theorem finDFT_neg : finDFT 1 (fun _ => 1) 0 ≠ 0 := by
  rw [finDFT_aff]; norm_num

theorem dyadicFejerCoeff_aff : dyadicFejerCoeff 0 0 = 10 := by
  unfold dyadicFejerCoeff
  simp

theorem dyadicFejerCoeff_neg : dyadicFejerCoeff 0 0 ≠ 0 := by
  rw [dyadicFejerCoeff_aff]; norm_num

theorem rationalShiftWeight_aff : rationalShiftWeight 0 0 1 0 0 ⟨0, by norm_num⟩ = 1 := by
  unfold rationalShiftWeight
  simp

theorem rationalShiftWeight_neg : rationalShiftWeight 0 0 1 0 0 ⟨0, by norm_num⟩ ≠ 0 := by
  rw [rationalShiftWeight_aff]; norm_num

theorem rationalShiftMajorant_aff : rationalShiftMajorant 0 0 1 0 0 ⟨0, by norm_num⟩ = 100 := by
  unfold rationalShiftMajorant
  simp [dyadicFejerCoeff_aff]
  norm_num

theorem rationalShiftMajorant_neg : rationalShiftMajorant 0 0 1 0 0 ⟨0, by norm_num⟩ ≠ 0 := by
  rw [rationalShiftMajorant_aff]; norm_num

theorem afSym_aff : AFSym.a = AFSym.a := rfl
theorem afSym_neg : AFSym.a ≠ AFSym.b := fun h => AFSym.noConfusion h

theorem afStepVal_aff : afStepVal 1 AFSym.a = 2 := rfl
theorem afStepVal_neg : afStepVal 1 AFSym.a ≠ 0 := by decide

theorem afDecodeBody_aff : afDecodeBody 1 [AFSym.a, AFSym.b] = 5 := rfl
theorem afDecodeBody_neg : afDecodeBody 1 [AFSym.a, AFSym.b] ≠ 0 := by decide

theorem afMap_aff : afMap 2 = some 1 := rfl
theorem afMap_neg : afMap 1 ≠ some 0 := by decide

theorem afIsBin_aff : afIsBin AFSym.a = true := rfl
theorem afIsBin_neg : afIsBin AFSym.e ≠ true := by decide

theorem afIsTern_aff : afIsTern AFSym.e = true := rfl
theorem afIsTern_neg : afIsTern AFSym.a ≠ true := by decide

theorem afCountBin_aff : afCountBin [AFSym.a, AFSym.e] = 1 := rfl
theorem afCountBin_neg : afCountBin [AFSym.a, AFSym.e] ≠ 0 := by decide

theorem afCountTern_aff : afCountTern [AFSym.a, AFSym.e] = 1 := rfl
theorem afCountTern_neg : afCountTern [AFSym.a, AFSym.e] ≠ 0 := by decide

theorem afBinTernInversions_aff : afBinTernInversions [AFSym.a, AFSym.e] = 1 := rfl
theorem afBinTernInversions_neg : afBinTernInversions [AFSym.e, AFSym.a] ≠ 1 := by decide

theorem afCarryRules_aff : ([AFSym.a, AFSym.e], [AFSym.e, AFSym.a]) ∈ afCarryRules :=
  List.Mem.head _
theorem afCarryRules_neg : afCarryRules ≠ [] := by
  unfold afCarryRules; simp

theorem afLeadRules_aff : ([AFSym.c, AFSym.e], [AFSym.c, AFSym.b]) ∈ afLeadRules :=
  List.Mem.head _
theorem afLeadRules_neg : afLeadRules ≠ [] := by
  unfold afLeadRules; simp

theorem findSpineIndexAux_aff : findSpineIndexAux 2 4725 0 = some 0 := rfl
theorem findSpineIndexAux_neg : findSpineIndexAux 2 0 0 ≠ some 0 := by decide

theorem spineComparisonMap_aff : spineComparisonMap 2 4 = 2 := rfl
theorem spineComparisonMap_neg : spineComparisonMap 2 4 ≠ 1 := by decide

theorem cap24LiftChild_aff : cap24LiftChild 1 1 ⟨2, by decide⟩ = ⟨1, by decide⟩ := rfl
theorem cap24LiftChild_neg : cap24LiftChild 1 1 ⟨2, by decide⟩ ≠ ⟨0, by decide⟩ := by decide

theorem cap24LiftEligible_aff : cap24LiftEligible 1 1 ⟨2, by decide⟩ = true := rfl
theorem cap24LiftEligible_neg : cap24LiftEligible 1 1 ⟨5, by decide⟩ ≠ true := by decide

theorem decStepChart_aff : decStepChart 3 true = 0 := rfl
theorem decStepChart_neg : decStepChart 3 true ≠ 3 := by decide

theorem decWalkEnd_aff : decWalkEnd 0 [false] = 0 := rfl
theorem decWalkEnd_neg : decWalkEnd 0 [true] ≠ 0 := by decide

theorem decWalkEdgeCount_aff : decWalkEdgeCount 0 0 false [false] = 1 := rfl
theorem decWalkEdgeCount_neg : decWalkEdgeCount 0 0 true [false] ≠ 1 := by decide

theorem decTreeBit_aff : decTreeBit 3 = true := rfl
theorem decTreeBit_neg : decTreeBit 1 ≠ true := by decide

theorem afDynRules_aff : ([AFSym.a, AFSym.d], [AFSym.d]) ∈ afDynRules := List.Mem.head _
theorem afDynRules_neg : afDynRules ≠ [] := by unfold afDynRules; simp

theorem afAllRules_aff : ([AFSym.a, AFSym.d], [AFSym.d]) ∈ afAllRules := List.Mem.head _
theorem afAllRules_neg : afAllRules ≠ [] := by unfold afAllRules afDynRules; simp

theorem afStepBy_aff : afStepBy afAllRules [.c, .a, .d] [.c, .d] :=
  ⟨([.a, .d], [.d]), List.Mem.head _, [.c], [], rfl, rfl⟩
theorem afStepBy_neg : ¬ afStepBy [] [.c, .d] [.c, .d] := by
  rintro ⟨_, h, _⟩; simp at h

theorem afIsDigit_aff : afIsDigit AFSym.a = true := rfl
theorem afIsDigit_neg : afIsDigit AFSym.c ≠ true := by decide

theorem afWellFormed_aff : afWellFormed [.c, .d] :=
  ⟨[], fun _ h => by simp at h, rfl⟩
theorem afWellFormed_neg : ¬ afWellFormed [] := by
  rintro ⟨_, _, h⟩; cases h

theorem afBinDigitsAux_aff : afBinDigitsAux 2 2 = [AFSym.a] := rfl
theorem afBinDigitsAux_neg : afBinDigitsAux 2 2 ≠ [] := by simp [afBinDigitsAux]

theorem afBinDigits_aff : afBinDigits 2 = [AFSym.a] := rfl
theorem afBinDigits_neg : afBinDigits 2 ≠ [] := by simp [afBinDigits, afBinDigitsAux]

theorem afBinWord_aff : afBinWord 1 = [AFSym.c, AFSym.d] := rfl
theorem afBinWord_neg : afBinWord 2 ≠ [AFSym.c, AFSym.d] := by
  simp [afBinWord, afBinDigits, afBinDigitsAux]

theorem firstLanding_aff : firstLanding (fun _ => 0) 0 0 = some 0 := by
  unfold firstLanding
  split_ifs with hex
  · congr 1
    have hzero : ∀ j : ℕ, (fun _ : ℤ => (0 : ℤ))^[j] 0 = 0 := fun j => by
      cases j with
      | zero => rfl
      | succ k => exact Function.iterate_succ_apply' (fun _ : ℤ => (0 : ℤ)) k 0
    exact hzero _
  · exact absurd ⟨0, by simp⟩ hex

theorem firstLanding_neg : firstLanding (fun _ => 0) 0 0 ≠ none := by
  rw [firstLanding_aff]; simp

theorem pushforwardProb_aff :
    pushforwardProb (fun _ => 0) 0 {0} (fun _ => 1) {some 0} = 1 := by
  unfold pushforwardProb
  simp only [Finset.sum_singleton, Set.mem_singleton_iff, firstLanding_aff, ↓reduceIte]

theorem pushforwardProb_neg :
    pushforwardProb (fun _ => 0) 0 {0} (fun _ => 1) {some 0} ≠ 0 := by
  rw [pushforwardProb_aff]; norm_num

theorem staysAbove_aff : staysAbove (fun n => n) 0 0 1 := by
  intro j hj
  have : j = 0 := by omega
  subst this; simp

theorem staysAbove_neg : ¬ staysAbove (fun _ => 0) 0 0 0 := by
  intro h; have := h 0 le_rfl; simp at this

theorem harmonicShellWeight_aff : harmonicShellWeight 1 1 = 1 := by
  unfold harmonicShellWeight
  have hI : Finset.Ico ((1 : ℕ) : ℤ) (2 * ((1 : ℕ) : ℤ)) = {1} := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
  rw [hI]; norm_num

theorem harmonicShellWeight_neg : harmonicShellWeight 1 1 ≠ 0 := by
  rw [harmonicShellWeight_aff]; norm_num

theorem oddPartAux_aff : oddPartAux 4 12 = 3 := rfl
theorem oddPartAux_neg : oddPartAux 4 12 ≠ 12 := by decide

theorem oddPart_aff : oddPart 12 = 3 := rfl
theorem oddPart_neg : oddPart 12 ≠ 12 := by decide

theorem collatzOddAccel_aff : collatzOddAccel 5 = 1 := rfl
theorem collatzOddAccel_neg : collatzOddAccel 5 ≠ 5 := by decide

theorem unrestrictedOp_aff : unrestrictedOp 1 1 (fun _ => 0) ⟨1, by decide⟩ = 0 := by
  unfold unrestrictedOp; simp

theorem unrestrictedOp_neg : unrestrictedOp 1 1 (fun _ => 1) ⟨2, by decide⟩ ≠ 0 := by
  unfold unrestrictedOp
  let f : ℕ → ℝ := fun j =>
    if (2 ^ (j + 1) * 2) % 3 = 1 then ((3 : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (1 : ℝ) * 1 else 0
  have hf_nn : ∀ j, 0 ≤ f j := fun j => by
    dsimp only [f]; split_ifs
    · positivity
    · exact le_rfl
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le hf_nn (fun j => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left (3 / 2 : ℝ))
    dsimp only [f]; split_ifs
    · exact le_of_eq (by
        rw [Real.rpow_one, mul_one, pow_succ, one_div, inv_pow,
          div_eq_mul_inv, div_eq_mul_inv, mul_inv]
        ring)
    · positivity
  have h0 : (3 / 2 : ℝ) ≤ f 0 := by
    dsimp only [f]; rw [if_pos (by decide), Real.rpow_one]; norm_num
  have hle : f 0 ≤ ∑' j, f j := hf_sum.le_tsum 0 (fun j _ => hf_nn j)
  change ∑' j, f j ≠ 0
  linarith

theorem orbitMin_aff : orbitMin (fun _ => 0) 0 = 0 :=
  Nat.eq_zero_of_le_zero (@Nat.find_min' (fun m : ℕ => ∃ k : ℕ, (fun _ : ℕ => 0)^[k] 0 = m)
    (Classical.decPred _) ⟨0, 0, rfl⟩ 0 ⟨0, rfl⟩)

theorem orbitMin_neg : orbitMin (fun n => n) 1 ≠ 0 := by
  classical
  unfold orbitMin
  intro h0
  have hsp := Nat.find_spec (⟨1, 0, rfl⟩ : ∃ m : ℕ, ∃ k : ℕ, (fun n : ℕ => n)^[k] 1 = m)
  rw [h0] at hsp
  obtain ⟨k, hk⟩ := hsp
  have hid : ∀ j : ℕ, (fun n : ℕ => n)^[j] 1 = 1 := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply']; exact ih
  rw [hid k] at hk
  omega

theorem decWordSurplus_aff : decWordSurplus 0 [false] = -1 := by
  simp [decWordSurplus]

theorem decWordSurplus_neg : decWordSurplus 0 [false] ≠ 0 := by
  rw [decWordSurplus_aff]; norm_num

theorem decWordProd_aff : decWordProd 0 [true] = 5 := rfl
theorem decWordProd_neg : decWordProd 0 [true] ≠ 1 := by decide

theorem decOddAccel_aff : decOddAccel 3 = 5 := rfl
theorem decOddAccel_neg : decOddAccel 3 ≠ 0 := by decide

theorem T3Int_aff : T3Int 3 = 5 := rfl
theorem T3Int_neg : T3Int 3 ≠ 0 := by decide

theorem T10Int_aff : T10Int 3 = 5 := rfl
theorem T10Int_neg : T10Int 3 ≠ 0 := by decide

theorem binaryTiltEnt_aff : binaryTiltEnt 2 1 (1 / 2) = 2 := by
  unfold binaryTiltEnt
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.logb_inv,
    Real.logb_self_eq_one (by norm_num)]
  norm_num

theorem binaryTiltEnt_neg : binaryTiltEnt 2 1 (1 / 2) ≠ 0 := by
  rw [binaryTiltEnt_aff]; norm_num

theorem T3OddCount_aff : T3OddCount 2 3 = 2 := by decide
theorem T3OddCount_neg : T3OddCount 2 3 ≠ 0 := by decide

theorem T10PrimeExp_aff : T10PrimeExp 3 1 9 = 2 := by decide
theorem T10PrimeExp_neg : T10PrimeExp 3 1 9 ≠ 0 := by decide

/-! ## Part 2: Hypothesis-Satisfiability Witnesses for All Binder-Bearing Compared Theorems -/

theorem affine_orbit_expansion_nonvacuous :
    ∃ (b : ℝ) (a c x : ℕ → ℝ)
      (_ : ∀ i : ℕ, x (i + 1) = (a i / b) * x i + c i / b) (_j : ℕ), True :=
  ⟨1, fun _ => 1, fun _ => 0, fun _ => 0, fun _ => by simp, 0, trivial⟩

theorem geom_reverse_sum_le_nonvacuous :
    ∃ (r : ℝ) (_ : 0 ≤ r) (_ : r < 1) (_j : ℕ), True :=
  ⟨0, le_rfl, by norm_num, 0, trivial⟩

theorem record_time_geometric_offset_bound_nonvacuous :
    ∃ (b C lam : ℝ) (_ : 0 < b) (_ : 0 ≤ C) (_ : 0 < lam)
      (a c x : ℕ → ℝ)
      (_ : ∀ i : ℕ, x (i + 1) = (a i / b) * x i + c i / b)
      (_ : ∀ i : ℕ, |c i| ≤ C)
      (j : ℕ)
      (_ : ∀ i < j, |∏ k ∈ Finset.Ico (i + 1) j, (a k / b)| ≤ Real.exp (-lam * (j - 1 - i : ℕ))),
      True :=
  ⟨1, 0, 1, by norm_num, le_rfl, by norm_num,
    fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ => by simp, fun _ => by simp, 0, fun _ hi => by omega, trivial⟩

theorem record_fiber_power_bracket_nonvacuous :
    ∃ (m n A_signed b H X : ℝ) (j : ℕ)
      (_ : 0 < b) (_ : 0 ≤ H) (_ : 0 < X) (_ : 0 < |A_signed|)
      (_ : X ≤ n) (_ : n ≤ 2 * X) (_ : 2 * H + 2 ≤ |m|)
      (_ : |m - n * (A_signed / b ^ j)| ≤ H), True :=
  ⟨2, 2, 1, 1, 0, 1, 0, by norm_num, le_rfl, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem record_fiber_exponent_gap_le_two_nonvacuous :
    ∃ (b L U : ℝ) (j1 j2 : ℕ)
      (_ : 2 ≤ b) (_ : 0 < L) (_ : j1 ≤ j2)
      (_ : L ≤ b ^ j1) (_ : b ^ j2 ≤ U) (_ : U / L < 6), True :=
  ⟨2, 1, 2, 0, 0, le_rfl, by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, trivial⟩

theorem record_fiber_start_interval_width_nonvacuous :
    ∃ (m n1 n2 A_signed b H X : ℝ) (j : ℕ)
      (_ : 0 < b) (_ : 0 ≤ H) (_ : 0 < |A_signed|) (_ : 2 * H + 2 ≤ |m|)
      (_ : b ^ j ≤ 2 * X * |A_signed| / (|m| - H))
      (_ : |m - n1 * (A_signed / b ^ j)| ≤ H)
      (_ : |m - n2 * (A_signed / b ^ j)| ≤ H), True :=
  ⟨2, 2, 2, 1, 1, 0, 1, 0, by norm_num, le_rfl, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, trivial⟩

theorem passage_exponent_gt_one_bounds_minima_nonvacuous :
    ∃ (a K θ : ℝ) (_ : 2 ≤ a) (_ : 0 < K) (_ : 1 < θ)
      (_ : 1 ≤ K * a / (a - 1) ^ θ), True :=
  ⟨2, 1, 2, le_rfl, by norm_num, by norm_num,
    by rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.one_rpow]; norm_num, trivial⟩

theorem binaryEntropy_strictAntiOn_half_one_nonvacuous :
    ∃ (p q : ℝ) (_ : 1 / 2 < p) (_ : p < q) (_ : q < 1), True :=
  ⟨3 / 4, 7 / 8, by norm_num, by norm_num, by norm_num, trivial⟩

theorem halving_buffer_preserves_height_nonvacuous :
    ∃ (T : ℕ → ℕ) (_ : ∀ x : ℕ, x ≤ 2 * T x) (n k q : ℕ)
      (_ : 2 ^ q * n ≤ T^[k] n) (i : ℕ) (_ : i ≤ q), True :=
  ⟨id, fun x => by dsimp; omega, 0, 0, 0, by simp, 0, le_rfl, trivial⟩

theorem sublinear_partner_height_cap_nonvacuous :
    ∃ (T : ℕ → ℕ) (_ : ∀ x : ℕ, T x ≤ 5 * x) (m n : ℕ)
      (_ : m < n) (H : ℕ) (j : ℕ) (_ : j ≤ H), True :=
  ⟨id, fun x => by dsimp; omega, 0, 1, by decide, 0, 0, le_rfl, trivial⟩

theorem sum_fiber_card_eq_card_nonvacuous :
    ∃ (α β : Type) (_ : DecidableEq β) (_A : Finset α) (_f : α → β), True :=
  ⟨ℕ, ℕ, inferInstance, ∅, id, trivial⟩

theorem self_collision_lower_bound_nonvacuous :
    ∃ (α β : Type) (_ : DecidableEq β) (_A : Finset α) (_f : α → β), True :=
  ⟨ℕ, ℕ, inferInstance, ∅, id, trivial⟩

theorem cauchy_schwarz_two_window_bound_nonvacuous :
    ∃ (α β : Type) (_ : DecidableEq β) (_A : Finset α) (_f : α → β), True :=
  ⟨ℕ, ℕ, inferInstance, ∅, id, trivial⟩

theorem cauchy_schwarz_sqrt_floor_nonvacuous :
    ∃ (α β : Type) (_ : DecidableEq β) (A : Finset α) (_f : α → β) (_ : A.Nonempty), True :=
  ⟨ℕ, ℕ, inferInstance, {0}, id, ⟨0, Finset.mem_singleton_self 0⟩, trivial⟩

theorem cauchy_schwarz_exponent_half_floor_nonvacuous :
    ∃ (c σ k S C2 N1 : ℝ) (_ : 0 < c) (_ : 1 ≤ S)
      (_ : c * (2 : ℝ) ^ (σ * k) ≤ N1) (_ : N1 ≤ C2), True :=
  ⟨1, 0, 0, 1, 1, 1, by norm_num, le_rfl, by simp, le_rfl, trivial⟩

theorem holder_trivial_moment_no_improvement_nonvacuous :
    ∃ (s C2 M q : ℝ) (_ : 0 < s) (_ : 0 < C2) (_ : 0 < M) (_ : 2 < q), True :=
  ⟨1, 1, 1, 3, by norm_num, by norm_num, by norm_num, by norm_num, trivial⟩

theorem spineT_ge_two_nonvacuous :
    ∃ (t0 : ℕ) (_ : 2 ≤ t0) (_j : ℕ), True :=
  ⟨2, le_rfl, 0, trivial⟩

theorem spineS_properties_nonvacuous :
    ∃ (t0 : ℕ) (_ : 2 ≤ t0) (_j : ℕ), True :=
  ⟨2, le_rfl, 0, trivial⟩

theorem no_odd_predecessor_mul_105_nonvacuous :
    ∃ (n : ℕ) (_ : n % 2 = 1), True :=
  ⟨1, rfl, trivial⟩

theorem spine_original_maps_contract_nonvacuous :
    ∃ (t0 : ℕ) (_ : 2 ≤ t0) (_j : ℕ), True :=
  ⟨2, le_rfl, 0, trivial⟩

theorem exponent_one_tail_sum_le_six_nonvacuous :
    ∃ (X Y : ℝ) (_ : 0 ≤ X) (_ : 0 < Y) (s : ℕ → ℝ) (_ : Y < s 0)
      (_ : ∀ k : ℕ, (6 / 5 : ℝ) * s k ≤ s (k + 1)) (_N : ℕ), True :=
  ⟨0, 1, le_rfl, by norm_num, fun k => 2 * (2 : ℝ) ^ k, by norm_num,
    fun k => by dsimp only; rw [pow_succ]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) k],
    0, trivial⟩

theorem finite_edit_preserves_high_minima_nonvacuous :
    ∃ (f g : ℕ → ℕ) (D : ℕ) (_ : ∀ x : ℕ, D < x → f x = g x)
      (_n Y : ℕ) (_ : D ≤ Y), True :=
  ⟨id, id, 0, fun _ _ => rfl, 0, 0, le_rfl, trivial⟩

theorem peak_obstruction_ratio_ne_three_twentyfifths_nonvacuous :
    ∃ (s a : ℕ) (_ : 1 ≤ s) (_ : a < 4 ^ s), True :=
  ⟨1, 0, le_rfl, by decide, trivial⟩

theorem decimal_reverse_path_mass_exact_nonvacuous :
    ∃ (n : ℕ) (_ : Fin (n + 1) → Fin 5), True :=
  ⟨0, fun _ => 0, trivial⟩

theorem cap24_reserve_inequality_forces_zero_135_139_nonvacuous :
    ∃ (s : ℝ) (_ : (135 : ℝ) / 139 ≤ s) (m : Fin 25 → ℝ)
      (_ : ∀ h : Fin 25, 0 ≤ m h)
      (_ : ∀ h : Fin 25,
        m h ≤ ∑' k : ℕ,
          (3 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (-s * ((cap24FirstV h + k : ℕ) : ℝ)) *
            m (cap24NextH h (cap24FirstV h + k)))
      (_ : Fin 25), True :=
  ⟨1, by norm_num, fun _ => 0, fun _ => le_rfl, fun _ => by simp, 0, trivial⟩

theorem cyclic_nonneg_prefix_rotation_nonvacuous :
    ∃ (n : ℕ) (_ : 0 < n) (u : Fin n → ℝ) (_ : 0 ≤ ∑ i : Fin n, u i), True :=
  ⟨1, Nat.one_pos, fun _ => 0, by simp, trivial⟩

theorem prob_dist_max_cell_ge_inv_nonvacuous :
    ∃ (p : ℕ) (w : Fin (2 ^ p) → ℝ) (_ : ∑ i : Fin (2 ^ p), w i = 1), True :=
  ⟨0, fun _ => 1, by simp, trivial⟩

theorem dyadic_fejer_dirichlet_majorant_nonvacuous :
    ∃ (_ : ℕ) (_ : ℝ), True :=
  ⟨0, 0, trivial⟩

theorem fejer_overlap_domination_nonvacuous :
    ∃ (m : ℕ) (_ : 0 < m) (C : ℝ) (f W W' : Fin m → ℝ)
      (_ : ∀ x : Fin m, 0 ≤ f x)
      (_ : ∀ h : Fin m, W' h ≤ C * W h)
      (_ : ∀ ξ : Fin m, (finDFT m W ξ).im = 0)
      (_ : ∀ ξ : Fin m, (finDFT m W' ξ).im = 0)
      (_ : ∀ ξ : Fin m, ‖finDFT m W ξ‖ ≤ (finDFT m W' ξ).re), True :=
  ⟨1, Nat.one_pos, 1, fun _ => 0, fun _ => 0, fun _ => 0,
    fun _ => le_rfl, fun _ => by norm_num,
    fun _ => by simp [finDFT], fun _ => by simp [finDFT],
    fun _ => by simp [finDFT], trivial⟩

theorem dyadic_fejer_coefficients_nonvacuous :
    ∃ (_ : ℕ), True :=
  ⟨0, trivial⟩

theorem rational_shift_fejer_majorant_nonvacuous :
    ∃ (_ : ℕ) (_ : ℤ) (D : ℕ) (_ : ℕ) (_ : 0 < D) (R : ℝ) (_ : 0 ≤ R), True :=
  ⟨0, 0, 1, 0, Nat.one_pos, 0, le_rfl, trivial⟩

theorem rational_shift_overlap_domination_nonvacuous :
    ∃ (k : ℕ) (_ : ℤ) (D : ℕ) (_ : ℕ) (_ : 0 < D) (R : ℝ) (_ : 0 ≤ R)
      (f : Fin (2 ^ k) → ℝ) (_ : ∀ x : Fin (2 ^ k), 0 ≤ f x), True :=
  ⟨0, 0, 1, 0, Nat.one_pos, 0, le_rfl, fun _ => 0, fun _ => le_rfl, trivial⟩

theorem classical_prefactor_absorbed_beyond_2_pow_40_nonvacuous :
    ∃ (k : ℝ) (_ : (2 : ℝ) ^ (40 : ℕ) ≤ k), True :=
  ⟨2 ^ (40 : ℕ), le_rfl, trivial⟩

theorem scale_tower_geometric_sums_nonvacuous :
    ∃ (α D B : ℝ) (_ : 1 < α) (_ : 0 < D) (_ : 0 < B) (L : ℕ → ℝ)
      (_ : ∀ i : ℕ, α ^ ((i : ℝ) - 1) * B ≤ L i), True :=
  ⟨2, 1, 1, by norm_num, by norm_num, by norm_num,
    fun i => (2 : ℝ) ^ ((i : ℝ) - 1) * 1, fun _ => le_rfl, trivial⟩

theorem oscillation_step_from_defect_identity_nonvacuous :
    ∃ (Wz Wz' Wy Wy' W2y W2y' Ry Ry' R2y R2y' ω Δ : ℝ)
      (_ : 3 * Wz = 2 * Wy - W2y + 2 * Ry - R2y)
      (_ : 3 * Wz' = 2 * Wy' - W2y' + 2 * Ry' - R2y')
      (_ : |Wy - Wy'| ≤ ω) (_ : |W2y - W2y'| ≤ ω)
      (_ : |Ry - Ry'| ≤ Δ) (_ : |R2y - R2y'| ≤ Δ), True :=
  ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, by norm_num, by norm_num,
    by simp, by simp, by simp, by simp, trivial⟩

theorem unrestricted_oscillation_gap_nonvacuous :
    ∃ (k : ℕ) (s : ℝ) (ω : ℕ → ℝ) (R : Fin (2 * 3 ^ k) → ℝ)
      (_ : ∑ x, R x = 0) (_ : ∀ x, -(24 * (1 - s)) ≤ R x) (_ : ω 0 = 1)
      (_ : ω k = 0)
      (_ : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∃ x y, ω (j - 1) ≤ ω j + (R x - R y)),
      True := by
  refine ⟨1, 0, fun j => if j = 0 then 1 else 0,
    fun x => if (x : ℕ) = 0 then 1 else if (x : ℕ) = 1 then -1 else 0,
    ?_, ?_, by simp, by simp, ?_, trivial⟩
  · simp [Fin.sum_univ_succ]
  · intro x
    norm_num
    split_ifs <;> norm_num
  · intro j hj1 hjk
    have hj : j = 1 := by omega
    subst hj
    refine ⟨⟨0, by norm_num⟩, ⟨1, by norm_num⟩, ?_⟩
    norm_num

theorem least_T3_exception_shape_nonvacuous :
    ∃ (a : ℕ) (_ : 1 ≤ a)
      (_ : ∀ n : ℕ, 1 ≤ n → n < a → ∃ j : ℕ, T3^[j] n = 1), True :=
  ⟨1, le_rfl, fun _ h1 h2 => absurd h2 (by omega), trivial⟩

theorem inverse_stem_first_entry_bound_nonvacuous :
    ∃ (M a : ℕ) (_ : 1 ≤ a) (_ : a ≤ M) (_ : a % 2 = 1) (_ : a % 3 ≠ 0),
      True :=
  ⟨1, 1, le_rfl, le_rfl, rfl, by decide, trivial⟩

theorem spine_dyadic_preimage_count_nonvacuous :
    ∃ (t0 : ℕ) (_ : 2 ≤ t0) (_X : ℕ), True :=
  ⟨2, le_rfl, 0, trivial⟩

theorem decimal_odd_successor_le_seven_halves_nonvacuous :
    ∃ (r : ℕ) (_ : r % 2 = 1), True :=
  ⟨1, rfl, trivial⟩

theorem sparse_spine_diagonal_jump_nonvacuous :
    ∃ (t0 : ℕ) (_ : 2 ≤ t0) (_j : ℕ) (F : ℕ → ℕ)
      (_ : ∀ i : ℕ, F (spineS t0 i) = spineS t0 (i + 1)), True := by
  refine ⟨2, le_rfl, 0, fun n => 1680 * (3 * ((n - 1365) / 1680) / 2) + 1365,
    fun i => ?_, trivial⟩
  show 1680 * (3 * ((spineS 2 i - 1365) / 1680) / 2) + 1365 = spineS 2 (i + 1)
  have h : (spineS 2 i - 1365) / 1680 = spineT 2 i := by
    unfold spineS
    omega
  rw [h]
  rfl

theorem sparse_spine_edit_orbit_agreement_nonvacuous :
    ∃ (t0 : ℕ) (_ : 2 ≤ t0) (G F : ℕ → ℕ)
      (_ : ∀ m : ℕ, m % 2 = 0 → G m = m / 2)
      (_ : ∀ m : ℕ, m % 2 = 1 → ¬ (105 ∣ G m))
      (_ : ∀ m : ℕ, (∀ j : ℕ, m ≠ spineS t0 j) → F m = G m), True :=
  ⟨2, le_rfl, T3, T3,
    fun m hm => by unfold T3; simp [hm],
    fun m hm => (no_odd_predecessor_mul_105 m hm).2.1,
    fun _ _ => rfl, trivial⟩

theorem comparison_map_escaping_tail_le_six_nonvacuous :
    ∃ (t0 : ℕ) (_ : 2 ≤ t0) (_X Y : ℕ) (_ : 1 ≤ Y), True :=
  ⟨2, le_rfl, 1, 1, le_rfl, trivial⟩

theorem cap24_shared_lift_projection_forces_zero_135_139_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k) (s : ℝ) (_ : (135 : ℝ) / 139 ≤ s)
      (W : Fin 25 → Fin (3 ^ k) → ℝ)
      (_ : ∀ (h : Fin 25) (r : Fin (3 ^ k)), 0 ≤ W h r)
      (_ : ∀ (h : Fin 25) (x : Fin (3 * 3 ^ k)), x.val % 3 ≠ 0 →
        W h ⟨x.val % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ ≤
          ∑' j : ℕ,
            let v := cap24FirstV h + j
            if cap24LiftEligible k v x then
              (3 : ℝ) ^ s * (2 : ℝ) ^ (-s * (v : ℝ)) *
                W (cap24NextH h v) (cap24LiftChild k v x)
            else 0), True :=
  ⟨1, le_rfl, 1, by norm_num, fun _ _ => 0, fun _ _ => le_rfl, fun _ _ _ => by simp, trivial⟩

private theorem firstLanding_constZero_of_nonneg {x m : ℤ} (hx : 0 ≤ x) (hcase : m = 0 ∨ x < m) :
    firstLanding (fun _ => 0) x m = some 0 := by
  have hex : ∃ j : ℕ, |(fun _ : ℤ => (0 : ℤ))^[j] m| ≤ x := ⟨1, by simp [hx]⟩
  unfold firstLanding
  rw [dite_eq_left hex]
  congr 1
  have hiter : ∀ j : ℕ, (m = 0 ∨ 1 ≤ j) → (fun _ : ℤ => (0 : ℤ))^[j] m = 0 := by
    intro j hj
    cases j with
    | zero =>
      rcases hj with rfl | h
      · rfl
      · omega
    | succ j' => exact Function.iterate_succ_apply' (fun _ : ℤ => (0 : ℤ)) j' m
  have hfind_zero_spec : ∀ {p : ℕ → Prop} {dp : DecidablePred p} (h : ∃ n, p n),
      @Nat.find p dp h = 0 → p 0 := fun {p} {dp} h hz => hz ▸ @Nat.find_spec p dp h
  apply hiter
  rcases hcase with rfl | hlt
  · exact Or.inl rfl
  · right
    refine Nat.pos_of_ne_zero fun h0 => ?_
    have hsp : |(fun _ : ℤ => (0 : ℤ))^[0] m| ≤ x := hfind_zero_spec _ h0
    simp only [Function.iterate_zero_apply] at hsp
    have : m ≤ |m| := le_abs_self m
    omega

private theorem sum_div_aux {α : Type*} (s : Finset α) (f : α → ℝ) (c : ℝ) :
    (∑ x ∈ s, f x / c) = (∑ x ∈ s, f x) / c := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, add_div]

private theorem sum_harmonicShellWeight_eq_one {X' : ℕ} (hX' : 1 ≤ X') :
    ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), harmonicShellWeight X' n = 1 := by
  have hX'_pos : (0 : ℝ) < (X' : ℝ) := by exact_mod_cast hX'
  have hZ_pos : 0 < ∑ m ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), (1 / (m : ℝ)) := by
    refine Finset.sum_pos (fun m hm => ?_) ⟨(X' : ℤ), Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
    have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hX'_pos (by exact_mod_cast (Finset.mem_Ico.mp hm).1)
    exact one_div_pos.mpr hm_pos
  unfold harmonicShellWeight
  rw [sum_div_aux, div_self hZ_pos.ne']

theorem conditional_scale_tower_transfer_nonvacuous :
    ∃ (T : ℤ → ℤ) (Y : ℤ) (_ : 1 ≤ Y)
      (α D C_step C_TV C_late C_H C_fin C_base c_late δ η : ℝ)
      (_ : 1 < α) (_ : 0 < D) (_ : 0 < C_step)
      (_ : 0 ≤ C_TV) (_ : 0 ≤ C_late) (_ : 1 ≤ C_H)
      (_ : 0 ≤ C_fin) (_ : 0 ≤ C_base)
      (_ : 0 < c_late) (_ : 0 < δ) (_ : 0 < η)
      (_ : δ ≤ η * D)
      (_ : (Y : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α))
      (suppS : ℝ → Finset ℤ) (wS : ℝ → ℤ → ℝ)
      (_ : ∀ (z : ℝ) (n : ℤ), 0 ≤ wS z n)
      (_ : ∀ v : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) ≤ v →
        ∀ E : Set (Option ℤ),
          pushforwardProb T ⌊v⌋ (suppS (v ^ (α ^ (2 : ℕ)))) (wS (v ^ (α ^ (2 : ℕ)))) E ≤
            pushforwardProb T ⌊v⌋ (suppS (v ^ α)) (wS (v ^ α)) E + C_TV * (Real.log v) ^ (-D))
      (_ : ∀ X' : ℕ, Real.exp ((Y : ℝ) ^ η) < (X' : ℝ) →
        ∀ E : Set (Option ℤ),
          let x : ℝ := (X' : ℝ) ^ (1 / α)
          pushforwardProb T ⌊x⌋ (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) (harmonicShellWeight X') E ≤
            C_H * pushforwardProb T ⌊x⌋ (suppS (x ^ α)) (wS (x ^ α)) E + C_TV * (Real.log x) ^ (-D))
      (_ : ∀ v : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) ≤ v →
        ∑ n ∈ suppS (v ^ (α ^ (2 : ℕ))),
          @ite ℝ (staysAbove T ⌊v⌋ ⌈C_step * Real.log v⌉₊ n) (Classical.propDecidable _)
            (wS (v ^ (α ^ (2 : ℕ))) n) 0 ≤ C_late * v ^ (-c_late))
      (_ : ∀ X' : ℕ, Real.exp ((Y : ℝ) ^ η) < (X' : ℝ) →
        let x : ℝ := (X' : ℝ) ^ (1 / α)
        ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
          @ite ℝ (staysAbove T ⌊x⌋ ⌈C_step * Real.log x⌉₊ n) (Classical.propDecidable _)
            (harmonicShellWeight X' n) 0 ≤ C_late * x ^ (-c_late))
      (_ : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ Real.exp ((Y : ℝ) ^ η) →
        (((@Finset.filter ℤ (staysAbove T Y ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊) (Classical.decPred _)
            (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
          C_base * (X' : ℝ) * (Y : ℝ) ^ (-δ))
      (_ : ∀ u : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) < u → u ≤ Real.exp ((Y : ℝ) ^ η) →
        ∑ n ∈ suppS (u ^ α),
          @ite ℝ (staysAbove T Y ⌈C_fin * Real.log (2 * u)⌉₊ n) (Classical.propDecidable _)
            (wS (u ^ α) n) 0 ≤ C_base * (Y : ℝ) ^ (-δ)),
      True := by
  have h1e : (1 : ℝ) ≤ (Real.exp ((1 : ℝ) ^ (1 : ℝ))) ^ (1 / (2 : ℝ)) := by
    rw [Real.one_rpow]
    exact Real.one_le_rpow (Real.one_le_exp (by norm_num)) (by norm_num)
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  refine ⟨fun _ => 0, 1, le_rfl, 2, 1, 2, 0, 0, 1, 2, 0, 1, 1, 1,
    by norm_num, by norm_num, by norm_num, le_rfl, le_rfl, le_rfl,
    by norm_num, le_rfl, by norm_num, by norm_num, by norm_num,
    by norm_num, by simpa using h1e,
    fun _ => {0}, fun _ _ => 1, fun _ _ => by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro v _ E; simp [pushforwardProb]
  · intro X' hX' E
    dsimp only
    have hX'_gt2 : (2 : ℝ) < (X' : ℝ) := lt_of_le_of_lt (by simpa using h2e) hX'
    have hX'1 : 1 ≤ X' := by
      have : (1 : ℝ) < (X' : ℝ) := by linarith
      have : 1 < X' := by exact_mod_cast this
      omega
    have hx_pos : (0 : ℝ) < (X' : ℝ) ^ (1 / (2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have hx_lt : (X' : ℝ) ^ (1 / (2 : ℝ)) < (X' : ℝ) := by
      have hsq : ((X' : ℝ) ^ (1 / (2 : ℝ))) ^ (2 : ℕ) < (X' : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast ((X' : ℝ) ^ (1 / (2 : ℝ))) 2, ← Real.rpow_mul (by linarith),
          show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq
    have hfl_nn : (0 : ℤ) ≤ ⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋ := Int.floor_nonneg.mpr hx_pos.le
    have hfl_lt : ⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋ < (X' : ℤ) := by
      have : (⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋ : ℝ) < (X' : ℝ) := (Int.floor_le _).trans_lt hx_lt
      exact_mod_cast this
    unfold pushforwardProb
    rw [Finset.sum_singleton, firstLanding_constZero_of_nonneg hfl_nn (Or.inl rfl), one_mul, zero_mul, add_zero]
    have hcongr : ∀ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
        @ite ℝ (firstLanding (fun _ => 0) ⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋ n ∈ E) (Classical.propDecidable _)
          (harmonicShellWeight X' n) 0 =
        @ite ℝ (some (0 : ℤ) ∈ E) (Classical.propDecidable _) (harmonicShellWeight X' n) 0 := by
      intro n hn
      have hlt : ⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋ < n := lt_of_lt_of_le hfl_lt (Finset.mem_Ico.mp hn).1
      rw [firstLanding_constZero_of_nonneg hfl_nn (Or.inr hlt)]
    rw [Finset.sum_congr rfl hcongr]
    by_cases hE : some (0 : ℤ) ∈ E
    · simp only [hE, ↓reduceIte, sum_harmonicShellWeight_eq_one hX'1, le_rfl]
    · simp [hE]
  · intro v hv
    have hv1 : (1 : ℝ) ≤ v := le_trans (by simpa using h1e) hv
    have hfl_nn : (0 : ℤ) ≤ ⌊v⌋ := Int.floor_nonneg.mpr (by linarith)
    have hnot : ¬ staysAbove (fun _ => 0) ⌊v⌋ ⌈2 * Real.log v⌉₊ 0 := by
      intro h; have := h 0 (Nat.zero_le _); simp at this; omega
    simp [hnot]
  · intro X' hX'
    dsimp only
    have hX'_gt : Real.exp 1 < (X' : ℝ) := by simpa using hX'
    have hlog_gt : (1 : ℝ) < 2 * Real.log ((X' : ℝ) ^ (1 / (2 : ℝ))) := by
      rw [Real.log_rpow (lt_trans (Real.exp_pos 1) hX'_gt)]
      have h1 : (1 : ℝ) < Real.log (X' : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos 1) hX'_gt
        rwa [Real.log_exp] at this
      linarith
    have hceil1 : 1 ≤ ⌈2 * Real.log ((X' : ℝ) ^ (1 / (2 : ℝ)))⌉₊ := by
      have : (1 : ℝ) < (⌈2 * Real.log ((X' : ℝ) ^ (1 / (2 : ℝ)))⌉₊ : ℝ) :=
        lt_of_lt_of_le hlog_gt (Nat.le_ceil _)
      have : 1 < ⌈2 * Real.log ((X' : ℝ) ^ (1 / (2 : ℝ)))⌉₊ := by exact_mod_cast this
      omega
    have hfl_nn : (0 : ℤ) ≤ ⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋ :=
      Int.floor_nonneg.mpr (Real.rpow_pos_of_pos (lt_trans (Real.exp_pos 1) hX'_gt) _).le
    have hzero : ∀ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
        @ite ℝ (staysAbove (fun _ => 0) ⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋
          ⌈2 * Real.log ((X' : ℝ) ^ (1 / (2 : ℝ)))⌉₊ n) (Classical.propDecidable _)
          (harmonicShellWeight X' n) 0 = 0 := by
      intro n _
      have hnot : ¬ staysAbove (fun _ => 0) ⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋
          ⌈2 * Real.log ((X' : ℝ) ^ (1 / (2 : ℝ)))⌉₊ n := by
        intro h; have := h 1 hceil1; simp only [Function.iterate_one, abs_zero] at this; omega
      exact if_neg hnot
    rw [Finset.sum_eq_zero hzero]; simp
  · intro X' hX' _
    have hX'_ge1 : (1 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'
    have hlog2 : (1 : ℝ) < 2 * Real.log (2 * (X' : ℝ)) := by
      have h1 : Real.log 2 ≤ Real.log (2 * (X' : ℝ)) :=
        Real.log_le_log (by norm_num) (by linarith)
      linarith [Real.log_two_gt_d9]
    have hceil1 : 1 ≤ ⌈2 * Real.log (2 * (X' : ℝ))⌉₊ := by
      have : (1 : ℝ) < (⌈2 * Real.log (2 * (X' : ℝ))⌉₊ : ℝ) := lt_of_lt_of_le hlog2 (Nat.le_ceil _)
      have : 1 < ⌈2 * Real.log (2 * (X' : ℝ))⌉₊ := by exact_mod_cast this
      omega
    have hempty : @Finset.filter ℤ (staysAbove (fun _ => 0) 1 ⌈2 * Real.log (2 * (X' : ℝ))⌉₊)
        (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) = ∅ := by
      classical
      rw [Finset.eq_empty_iff_forall_notMem]
      intro n hn
      have h := (Finset.mem_filter.mp hn).2 1 hceil1
      simp only [Function.iterate_one, abs_zero] at h
      omega
    rw [hempty]; simp
  · intro u _ _
    have hnot : ¬ staysAbove (fun _ => 0) 1 ⌈2 * Real.log (2 * u)⌉₊ 0 := by
      intro h; have := h 0 (Nat.zero_le _); simp at this
    simp [hnot]

theorem two_window_conditional_shell_transfer_nonvacuous :
    ∃ (T : ℤ → ℤ) (Y : ℤ) (_ : 1 ≤ Y)
      (ε β g' h r η α D C_step C_TV C_late C_H F0 C1 C_w c_late : ℝ)
      (_ : 0 < ε) (_ : 1 + β ≤ ε⁻¹) (_ : 0 < g') (_ : 0 < h)
      (_ : 0 ≤ r) (_ : 0 < η) (_ : 1 < α) (_ : 0 < D) (_ : 0 < C_step)
      (_ : 0 ≤ C_TV) (_ : 0 ≤ C_late) (_ : 1 ≤ C_H)
      (_ : 0 ≤ F0) (_ : 0 ≤ C1) (_ : 0 ≤ C_w) (_ : 0 < c_late)
      (_ : h + r * η ≤ g') (_ : h ≤ η * D)
      (_ : (Y : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α))
      (k0 : ℕ) (A12 : ℕ → Finset ℤ)
      (_ : ∀ ℓ : ℕ, A12 ℓ ⊆ Finset.Ico ((2 ^ ℓ : ℕ) : ℤ) (2 * ((2 ^ ℓ : ℕ) : ℤ)))
      (_ : ∀ ℓ : ℕ, k0 ≤ ℓ → ((A12 ℓ).card : ℝ) ≤ C1 * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ)))
      (IsRec : ℤ → ℕ → Prop) (Lmax : ℕ → ℕ)
      (_ : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (α ^ (2 : ℕ)) →
        ∀ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), IsRec n 0)
      (_ : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (α ^ (2 : ℕ)) →
        ∀ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), ∀ j : ℕ,
          IsRec n j → (Y : ℝ) < (|T^[j] n| : ℝ) → (∀ ℓ < Lmax X', T^[j] n ∉ A12 ℓ) →
          (j : ℝ) ≤ ε⁻¹ * Real.logb 2 (4 * (X' : ℝ) / (|T^[j] n| : ℝ)) ∧
          ∃ j' : ℕ, j < j' ∧ IsRec n j' ∧
            (j' : ℝ) ≤ (j : ℝ) + (1 + β) * Real.logb 2 (|T^[j] n| : ℝ))
      (_ : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (α ^ (2 : ℕ)) →
        ∀ ℓ < Lmax X', ∀ m ∈ A12 ℓ,
          (((@Finset.filter ℤ (fun n => ∃ j : ℕ, IsRec n j ∧ T^[j] n = m) (Classical.decPred _)
              (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
            F0 * (1 + Real.log (X' : ℝ)) ^ r * (X' : ℝ) / (2 : ℝ) ^ ℓ)
      (suppS : ℝ → Finset ℤ) (wS : ℝ → ℤ → ℝ)
      (_ : ∀ (z : ℝ) (n : ℤ), 0 ≤ wS z n)
      (_ : ∀ u : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) < u → u ≤ Real.exp ((Y : ℝ) ^ η) →
        ∀ n ∈ suppS (u ^ α), u ^ α ≤ (n : ℝ) ∧ (n : ℝ) ≤ u ^ (α ^ (2 : ℕ)))
      (_ : ∀ u : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) < u → u ≤ Real.exp ((Y : ℝ) ^ η) →
        ∀ n ∈ suppS (u ^ α), wS (u ^ α) n ≤ C_w / ((n : ℝ) * Real.log u))
      (_ : ∀ v : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) ≤ v →
        ∀ E : Set (Option ℤ),
          pushforwardProb T ⌊v⌋ (suppS (v ^ (α ^ (2 : ℕ)))) (wS (v ^ (α ^ (2 : ℕ)))) E ≤
            pushforwardProb T ⌊v⌋ (suppS (v ^ α)) (wS (v ^ α)) E + C_TV * (Real.log v) ^ (-D))
      (_ : ∀ X' : ℕ, Real.exp ((Y : ℝ) ^ η) < (X' : ℝ) →
        ∀ E : Set (Option ℤ),
          let x : ℝ := (X' : ℝ) ^ (1 / α)
          pushforwardProb T ⌊x⌋ (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) (harmonicShellWeight X') E ≤
            C_H * pushforwardProb T ⌊x⌋ (suppS (x ^ α)) (wS (x ^ α)) E + C_TV * (Real.log x) ^ (-D))
      (_ : ∀ v : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) ≤ v →
        ∑ n ∈ suppS (v ^ (α ^ (2 : ℕ))),
          @ite ℝ (staysAbove T ⌊v⌋ ⌈C_step * Real.log v⌉₊ n) (Classical.propDecidable _)
            (wS (v ^ (α ^ (2 : ℕ))) n) 0 ≤ C_late * v ^ (-c_late))
      (_ : ∀ X' : ℕ, Real.exp ((Y : ℝ) ^ η) < (X' : ℝ) →
        let x : ℝ := (X' : ℝ) ^ (1 / α)
        ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
          @ite ℝ (staysAbove T ⌊x⌋ ⌈C_step * Real.log x⌉₊ n) (Classical.propDecidable _)
            (harmonicShellWeight X' n) 0 ≤ C_late * x ^ (-c_late)),
      True := by
  have h1e : (1 : ℝ) ≤ (Real.exp ((1 : ℝ) ^ (1 : ℝ))) ^ (1 / (2 : ℝ)) := by
    rw [Real.one_rpow]
    exact Real.one_le_rpow (Real.one_le_exp (by norm_num)) (by norm_num)
  have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have he_lt3 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  refine ⟨fun _ => 0, 1, le_rfl, 1, 0, 1, 1, 0, 1, 2, 1, 2, 0, 0, 1, 0, 0, 100, 1,
    by norm_num, by norm_num, by norm_num, by norm_num, le_rfl, by norm_num, by norm_num,
    by norm_num, by norm_num, le_rfl, le_rfl, le_rfl, le_rfl, le_rfl, by norm_num, by norm_num,
    by norm_num, by norm_num, by simpa using h1e,
    0, fun _ => ∅, fun _ => Finset.empty_subset _, fun _ _ => by simp,
    fun _ _ => True, fun _ => 0, fun _ _ _ _ _ => trivial, ?_, fun _ _ _ _ _ m hm => by simp at hm,
    fun z => {⌈z⌉}, fun _ _ => 1, fun _ _ => by norm_num, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro X' hX' _ n hn j _ hgt _
    cases j with
    | zero =>
      simp only [Function.iterate_zero_apply, Nat.cast_zero, inv_one, one_mul, zero_add, add_zero] at hgt ⊢
      have hn_lo : (X' : ℤ) ≤ n := (Finset.mem_Ico.mp hn).1
      have hn_hi : n < 2 * (X' : ℤ) := (Finset.mem_Ico.mp hn).2
      have habs : |(n : ℝ)| = (n : ℝ) := abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ n))
      rw [habs] at hgt ⊢
      have hn_ge2 : (2 : ℤ) ≤ n := by
        have : (1 : ℤ) < n := by exact_mod_cast hgt
        omega
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) < n)
      have h4X_ge : (1 : ℝ) ≤ 4 * (X' : ℝ) / (n : ℝ) := by
        rw [one_le_div hn_pos]
        have : (n : ℝ) < 2 * (X' : ℝ) := by exact_mod_cast hn_hi
        have : (1 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'
        linarith
      refine ⟨Real.logb_nonneg (by norm_num) h4X_ge, 1, by decide, trivial, ?_⟩
      have h2_le : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge2
      have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) h2_le
      rw [Real.logb_self_eq_one (by norm_num)] at hlog
      simpa using hlog
    | succ j =>
      simp only [Function.iterate_succ_apply', abs_zero, Int.cast_zero] at hgt
      norm_num at hgt
  · intro u hu_gt _ n hn
    rw [Finset.mem_singleton] at hn; subst hn
    have hu2_gt_e : Real.exp 1 < u ^ (2 : ℝ) := by
      have hgt : (Real.exp 1) ^ (1 / (2 : ℝ)) < u := by simpa using hu_gt
      have h := Real.rpow_lt_rpow (Real.rpow_pos_of_pos (Real.exp_pos 1) _).le hgt (by norm_num : (0 : ℝ) < 2)
      rwa [← Real.rpow_mul (Real.exp_pos 1).le, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, Real.rpow_one] at h
    have hu2_gt2 : (2 : ℝ) < u ^ (2 : ℝ) := lt_of_le_of_lt h2e hu2_gt_e
    have h4 : u ^ ((2 : ℝ) ^ (2 : ℕ)) = (u ^ (2 : ℝ)) ^ (2 : ℕ) := by
      rw [show ((2 : ℝ) ^ (2 : ℕ)) = 2 * 2 by norm_num, Real.rpow_mul (by linarith [Real.rpow_pos_of_pos (Real.exp_pos 1) (1 / (2 : ℝ)), hu_gt]),
        show ((2 : ℝ)) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    refine ⟨Int.le_ceil _, ?_⟩
    have hlt : (⌈u ^ (2 : ℝ)⌉ : ℝ) < u ^ (2 : ℝ) + 1 := Int.ceil_lt_add_one _
    have hsq_gt : u ^ (2 : ℝ) + 1 < u ^ (2 : ℝ) * u ^ (2 : ℝ) := by
      have : (2 : ℝ) * u ^ (2 : ℝ) < u ^ (2 : ℝ) * u ^ (2 : ℝ) :=
        mul_lt_mul_of_pos_right hu2_gt2 (by linarith)
      linarith
    rw [h4, sq]; linarith
  · intro u hu_gt hu_le n hn
    rw [Finset.mem_singleton] at hn; subst hn
    have hu_le_e : u ≤ Real.exp 1 := by simpa using hu_le
    have hu_gt1 : (1 : ℝ) < u := lt_of_le_of_lt (by simpa using h1e) hu_gt
    have hlogu_pos : 0 < Real.log u := Real.log_pos hu_gt1
    have hlogu_le1 : Real.log u ≤ 1 := by
      have := Real.log_le_log (by linarith) hu_le_e
      rwa [Real.log_exp] at this
    have hu2_le9 : u ^ (2 : ℝ) < 9 := by
      have h1 : u < 3 := lt_of_le_of_lt hu_le_e he_lt3
      have h2 : u ^ (2 : ℝ) = u ^ (2 : ℕ) := by norm_cast
      rw [h2]; nlinarith
    have hceil_pos : (0 : ℝ) < (⌈u ^ (2 : ℝ)⌉ : ℝ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) (Int.le_ceil _)
    have hceil_lt10 : (⌈u ^ (2 : ℝ)⌉ : ℝ) < 10 := (Int.ceil_lt_add_one _).trans (by linarith)
    rw [le_div_iff₀ (mul_pos hceil_pos hlogu_pos)]
    nlinarith
  · intro v hv E
    have hv_gt1 : (1 : ℝ) < v := lt_of_lt_of_le (by
      have hsq : (1 : ℝ) ^ (2 : ℕ) < ((Real.exp 1) ^ (1 / (2 : ℝ))) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast ((Real.exp 1) ^ (1 / (2 : ℝ))) 2,
          ← Real.rpow_mul (Real.exp_pos 1).le,
          show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]; linarith
      exact lt_of_pow_lt_pow_left₀ 2 (Real.rpow_pos_of_pos (Real.exp_pos 1) _).le hsq) (by simpa using hv)
    have hfl_nn : (0 : ℤ) ≤ ⌊v⌋ := Int.floor_nonneg.mpr (by linarith)
    have hlt2 : ⌊v⌋ < ⌈v ^ (2 : ℝ)⌉ := by
      have hv2 : v < v ^ (2 : ℝ) := by
        have h2 : v ^ (2 : ℝ) = v ^ (2 : ℕ) := by norm_cast
        rw [h2]; nlinarith
      have : (⌊v⌋ : ℝ) < (⌈v ^ (2 : ℝ)⌉ : ℝ) := (Int.floor_le v).trans_lt (hv2.trans_le (Int.le_ceil _))
      exact_mod_cast this
    have hlt4 : ⌊v⌋ < ⌈v ^ ((2 : ℝ) ^ (2 : ℕ))⌉ := by
      have hv4 : v < v ^ ((2 : ℝ) ^ (2 : ℕ)) := by
        have h4 : v ^ ((2 : ℝ) ^ (2 : ℕ)) = v ^ (4 : ℕ) := by
          rw [show ((2 : ℝ) ^ (2 : ℕ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have h4s : v ^ (4 : ℕ) = (v * v) * (v * v) := by ring
        have hv2 : 1 < v * v := by nlinarith
        rw [h4, h4s]; nlinarith
      have : (⌊v⌋ : ℝ) < (⌈v ^ ((2 : ℝ) ^ (2 : ℕ))⌉ : ℝ) := (Int.floor_le v).trans_lt (hv4.trans_le (Int.le_ceil _))
      exact_mod_cast this
    unfold pushforwardProb
    rw [Finset.sum_singleton, Finset.sum_singleton,
      firstLanding_constZero_of_nonneg hfl_nn (Or.inr hlt4),
      firstLanding_constZero_of_nonneg hfl_nn (Or.inr hlt2)]
    simp
  · intro X' hX' E
    dsimp only
    have hX'_gt2 : (2 : ℝ) < (X' : ℝ) := lt_of_le_of_lt (by simpa using h2e) hX'
    have hX'1 : 1 ≤ X' := by
      have : (1 : ℝ) < (X' : ℝ) := by linarith
      have : 1 < X' := by exact_mod_cast this
      omega
    have hx_pos : (0 : ℝ) < (X' : ℝ) ^ (1 / (2 : ℝ)) := Real.rpow_pos_of_pos (by linarith) _
    have hx_lt : (X' : ℝ) ^ (1 / (2 : ℝ)) < (X' : ℝ) := by
      have hsq : ((X' : ℝ) ^ (1 / (2 : ℝ))) ^ (2 : ℕ) < (X' : ℝ) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast ((X' : ℝ) ^ (1 / (2 : ℝ))) 2, ← Real.rpow_mul (by linarith),
          show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        nlinarith
      exact lt_of_pow_lt_pow_left₀ 2 (by linarith) hsq
    have hfl_nn : (0 : ℤ) ≤ ⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋ := Int.floor_nonneg.mpr hx_pos.le
    have hfl_lt : ⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋ < (X' : ℤ) := by
      have : (⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋ : ℝ) < (X' : ℝ) := (Int.floor_le _).trans_lt hx_lt
      exact_mod_cast this
    have hx2_eq : ((X' : ℝ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ) = (X' : ℝ) := by
      rw [← Real.rpow_mul (by linarith), show (1 / (2 : ℝ)) * 2 = 1 by norm_num, Real.rpow_one]
    have hfl_lt_ceil : ⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋ < ⌈((X' : ℝ) ^ (1 / (2 : ℝ))) ^ (2 : ℝ)⌉ := by
      rw [hx2_eq]; exact lt_of_lt_of_le hfl_lt (by exact_mod_cast Int.le_ceil (X' : ℝ))
    unfold pushforwardProb
    rw [Finset.sum_singleton, firstLanding_constZero_of_nonneg hfl_nn (Or.inr hfl_lt_ceil),
      one_mul, zero_mul, add_zero]
    have hcongr : ∀ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
        @ite ℝ (firstLanding (fun _ => 0) ⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋ n ∈ E) (Classical.propDecidable _)
          (harmonicShellWeight X' n) 0 =
        @ite ℝ (some (0 : ℤ) ∈ E) (Classical.propDecidable _) (harmonicShellWeight X' n) 0 := by
      intro n hn
      have hlt : ⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋ < n := lt_of_lt_of_le hfl_lt (Finset.mem_Ico.mp hn).1
      rw [firstLanding_constZero_of_nonneg hfl_nn (Or.inr hlt)]
    rw [Finset.sum_congr rfl hcongr]
    by_cases hE : some (0 : ℤ) ∈ E
    · simp only [hE, ↓reduceIte, sum_harmonicShellWeight_eq_one hX'1, le_rfl]
    · simp [hE]
  · intro v hv
    have hv_ge : (Real.exp 1) ^ (1 / (2 : ℝ)) ≤ v := by simpa using hv
    have hv_pos : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos (Real.exp_pos 1) _) hv_ge
    have hlogv_ge : (1 / 2 : ℝ) ≤ Real.log v := by
      have h := Real.log_le_log (Real.rpow_pos_of_pos (Real.exp_pos 1) _) hv_ge
      rw [Real.log_rpow (Real.exp_pos 1), Real.log_exp] at h; linarith
    have hceil1 : 1 ≤ ⌈2 * Real.log v⌉₊ := by
      have : (1 : ℝ) ≤ (⌈2 * Real.log v⌉₊ : ℝ) :=
        le_trans (by linarith) (Nat.le_ceil (2 * Real.log v))
      exact_mod_cast this
    have hfl_nn : (0 : ℤ) ≤ ⌊v⌋ := Int.floor_nonneg.mpr hv_pos.le
    have hnot : ¬ staysAbove (fun _ => 0) ⌊v⌋ ⌈2 * Real.log v⌉₊ ⌈v ^ ((2 : ℝ) ^ (2 : ℕ))⌉ := by
      intro h; have := h 1 hceil1; simp only [Function.iterate_one, abs_zero] at this; omega
    rw [Finset.sum_singleton, if_neg hnot]; simp
  · intro X' hX'
    dsimp only
    have hX'_gt : Real.exp 1 < (X' : ℝ) := by simpa using hX'
    have hlog_gt : (1 : ℝ) < 2 * Real.log ((X' : ℝ) ^ (1 / (2 : ℝ))) := by
      rw [Real.log_rpow (lt_trans (Real.exp_pos 1) hX'_gt)]
      have h1 : (1 : ℝ) < Real.log (X' : ℝ) := by
        have := Real.log_lt_log (Real.exp_pos 1) hX'_gt
        rwa [Real.log_exp] at this
      linarith
    have hceil1 : 1 ≤ ⌈2 * Real.log ((X' : ℝ) ^ (1 / (2 : ℝ)))⌉₊ := by
      have : (1 : ℝ) < (⌈2 * Real.log ((X' : ℝ) ^ (1 / (2 : ℝ)))⌉₊ : ℝ) :=
        lt_of_lt_of_le hlog_gt (Nat.le_ceil _)
      have : 1 < ⌈2 * Real.log ((X' : ℝ) ^ (1 / (2 : ℝ)))⌉₊ := by exact_mod_cast this
      omega
    have hfl_nn : (0 : ℤ) ≤ ⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋ :=
      Int.floor_nonneg.mpr (Real.rpow_pos_of_pos (lt_trans (Real.exp_pos 1) hX'_gt) _).le
    have hzero : ∀ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
        @ite ℝ (staysAbove (fun _ => 0) ⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋
          ⌈2 * Real.log ((X' : ℝ) ^ (1 / (2 : ℝ)))⌉₊ n) (Classical.propDecidable _)
          (harmonicShellWeight X' n) 0 = 0 := by
      intro n _
      have hnot : ¬ staysAbove (fun _ => 0) ⌊(X' : ℝ) ^ (1 / (2 : ℝ))⌋
          ⌈2 * Real.log ((X' : ℝ) ^ (1 / (2 : ℝ)))⌉₊ n := by
        intro h; have := h 1 hceil1; simp only [Function.iterate_one, abs_zero] at this; omega
      exact if_neg hnot
    rw [Finset.sum_eq_zero hzero]; simp

private theorem two_eligible_vals_mod9 (x : ℕ) (hx3 : x % 3 ≠ 0) :
    ∃ v1 v2 : ℕ, 2 ≤ v1 ∧ v1 ≤ 7 ∧ 2 ≤ v2 ∧ v2 ≤ 7 ∧ v1 ≠ v2 ∧
      ((2 ^ v1 * x) % 3 = 1 ∧ ((2 ^ v1 * x - 1) / 3) % 3 ≠ 0) ∧
      ((2 ^ v2 * x) % 3 = 1 ∧ ((2 ^ v2 * x - 1) / 3) % 3 ≠ 0) := by
  have hcases : x % 9 = 1 ∨ x % 9 = 2 ∨ x % 9 = 4 ∨ x % 9 = 5 ∨ x % 9 = 7 ∨ x % 9 = 8 := by omega
  rcases hcases with h | h | h | h | h | h
  · exact ⟨2, 4, by decide, by decide, by decide, by decide, by decide,
      ⟨by norm_num; omega, by norm_num; omega⟩, ⟨by norm_num; omega, by norm_num; omega⟩⟩
  · exact ⟨3, 7, by decide, by decide, by decide, by decide, by decide,
      ⟨by norm_num; omega, by norm_num; omega⟩, ⟨by norm_num; omega, by norm_num; omega⟩⟩
  · exact ⟨2, 6, by decide, by decide, by decide, by decide, by decide,
      ⟨by norm_num; omega, by norm_num; omega⟩, ⟨by norm_num; omega, by norm_num; omega⟩⟩
  · exact ⟨3, 5, by decide, by decide, by decide, by decide, by decide,
      ⟨by norm_num; omega, by norm_num; omega⟩, ⟨by norm_num; omega, by norm_num; omega⟩⟩
  · exact ⟨4, 6, by decide, by decide, by decide, by decide, by decide,
      ⟨by norm_num; omega, by norm_num; omega⟩, ⟨by norm_num; omega, by norm_num; omega⟩⟩
  · exact ⟨5, 7, by decide, by decide, by decide, by decide, by decide,
      ⟨by norm_num; omega, by norm_num; omega⟩, ⟨by norm_num; omega, by norm_num; omega⟩⟩

theorem cap24_tree_count_from_row_inequalities_nonvacuous :
    ∃ (k V : ℕ) (_ : 1 ≤ k) (s : ℝ) (_ : 0 < s)
      (W : Fin 25 → Fin (3 ^ k) → ℝ) (w0 S m_star : ℝ)
      (_ : 0 < w0) (_ : 0 < S) (_ : 0 ≤ m_star)
      (_ : ∀ (h : Fin 25) (r : Fin (3 ^ k)), 0 ≤ W h r ∧ W h r ≤ S)
      (_ : ∀ r : Fin (3 ^ k), r.val % 3 ≠ 0 → w0 ≤ W (0 : Fin 25) r)
      (_ : ∀ (h : Fin 25) (x : ℕ), x % 2 = 1 → x % 3 ≠ 0 →
        W h ⟨x % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ + m_star ≤
          ∑ v ∈ Finset.Icc (cap24FirstV h) V,
            if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then
              ((2 : ℝ) ^ v / 3) ^ (-s) *
                W (cap24NextH h v)
                  ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩
            else 0),
      True := by
  refine ⟨1, 10, le_rfl, (1 / 8 : ℝ), by norm_num, fun _ _ => 1, 1, 1, 0,
    by norm_num, by norm_num, le_rfl, fun _ _ => ⟨by norm_num, le_rfl⟩,
    fun _ _ => le_rfl, ?_, trivial⟩
  intro h x _ hx3
  obtain ⟨v1, v2, hv1_lo, hv1_hi, hv2_lo, hv2_hi, hne, he1, he2⟩ := two_eligible_vals_mod9 x hx3
  have hfirst_le : cap24FirstV h ≤ 2 := by unfold cap24FirstV; have := h.isLt; omega
  have hterm_ge : ∀ v : ℕ, v ≤ 7 → (1 / 2 : ℝ) ≤ ((2 : ℝ) ^ v / 3) ^ (-(1 / 8 : ℝ)) := by
    intro v hv
    have hle : (2 : ℝ) ^ v / 3 ≤ (2 : ℝ) ^ (8 : ℕ) := by
      have : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ (7 : ℕ) := pow_le_pow_right₀ (by norm_num) hv
      norm_num at this ⊢; linarith
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num : -(1 / 8 : ℝ) ≤ 0)
    have h2 : ((2 : ℝ) ^ (8 : ℕ)) ^ (-(1 / 8 : ℝ)) = 1 / 2 := by
      rw [← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num),
        show ((8 : ℕ) : ℝ) * (-(1 / 8 : ℝ)) = -1 by norm_num,
        Real.rpow_neg (by norm_num), Real.rpow_one, one_div]
    linarith
  have hsub : ({v1, v2} : Finset ℕ) ⊆ Finset.Icc (cap24FirstV h) 10 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun v : ℕ =>
      if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then
        ((2 : ℝ) ^ v / 3) ^ (-(1 / 8 : ℝ)) * (1 : ℝ)
      else 0)
    hsub (fun v _ _ => by
      split_ifs
      · exact mul_nonneg (Real.rpow_pos_of_pos (by positivity) _).le (by norm_num)
      · exact le_rfl)
  rw [Finset.sum_pair hne, ite_eq_left he1, ite_eq_left he2, mul_one, mul_one] at hsum_le
  simp only [mul_one] at hsum_le ⊢
  linarith [hterm_ge v1 hv1_hi, hterm_ge v2 hv2_hi]

theorem unrestricted_operator_ceiling_nonvacuous :
    ∃ (k : ℕ) (_ : 1 ≤ k) (s : ℝ) (_ : 0 < s)
      (W : Fin (3 ^ k) → ℝ)
      (_ : ∀ r : Fin (3 ^ k), r.val % 3 ≠ 0 → 0 < W r)
      (_ : ∀ r : Fin (3 ^ k), r.val % 3 = 0 → W r = 0)
      (_ : ∀ x : Fin (3 * 3 ^ k), x.val % 3 ≠ 0 →
        W ⟨x.val % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ ≤
          unrestrictedOp k s W x),
      True := by
  refine ⟨1, le_rfl, (1 / 8 : ℝ), by norm_num, fun r => if r.val % 3 = 0 then 0 else 1,
    fun r hr => by simp [hr], fun r hr => by simp [hr], ?_, trivial⟩
  intro x hx3
  have hmod3 : (x.val % 3 ^ 1) % 3 = x.val % 3 := by simp
  have hW_lhs : (if (x.val % 3 ^ 1) % 3 = 0 then (0 : ℝ) else 1) = 1 := by
    rw [hmod3, if_neg hx3]
  change (if (x.val % 3 ^ 1) % 3 = 0 then (0 : ℝ) else 1) ≤ _
  rw [hW_lhs]
  unfold unrestrictedOp
  let f : ℕ → ℝ := fun j =>
    let v := j + 1
    if (2 ^ v * x.val) % 3 = 1 then
      ((3 : ℝ) / (2 : ℝ) ^ v) ^ (1 / 8 : ℝ) *
        (if (((2 ^ v * x.val - 1) / 3) % 3 ^ 1) % 3 = 0 then 0 else 1)
    else 0
  have hf_nn : ∀ j, 0 ≤ f j := fun j => by
    dsimp only [f]; split_ifs <;> positivity
  have h2ms_lt : (2 : ℝ) ^ (-(1 / 8 : ℝ)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hf_sum : Summable f := by
    refine Summable.of_nonneg_of_le hf_nn (fun j => ?_)
      ((summable_geometric_of_lt_one (Real.rpow_pos_of_pos (by norm_num) _).le h2ms_lt).mul_left
        ((3 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (-(1 / 8 : ℝ))))
    dsimp only [f]; split_ifs
    · rw [mul_zero]; positivity
    · have hpow : ((3 : ℝ) / (2 : ℝ) ^ (j + 1)) ^ (1 / 8 : ℝ) =
          (3 : ℝ) ^ (1 / 8 : ℝ) * (2 : ℝ) ^ (-(1 / 8 : ℝ)) * ((2 : ℝ) ^ (-(1 / 8 : ℝ))) ^ j := by
        rw [Real.div_rpow (by norm_num) (pow_nonneg (by norm_num) _), div_eq_mul_inv,
          ← Real.rpow_neg (pow_nonneg (by norm_num) _), ← Real.rpow_natCast (2 : ℝ) (j + 1),
          ← Real.rpow_mul (by norm_num), ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 8 : ℝ))) j,
          ← Real.rpow_mul (by norm_num), mul_assoc, ← Real.rpow_add (by norm_num)]
        congr 2; push_cast; ring
      rw [mul_one, hpow]
    · positivity
  obtain ⟨v1, v2, hv1_lo, hv1_hi, hv2_lo, hv2_hi, hne, he1, he2⟩ := two_eligible_vals_mod9 x.val hx3
  have hterm_ge : ∀ v : ℕ, 2 ≤ v → v ≤ 7 →
      ((2 ^ v * x.val) % 3 = 1 ∧ ((2 ^ v * x.val - 1) / 3) % 3 ≠ 0) →
      (1 / 2 : ℝ) ≤ f (v - 1) := by
    intro v hv2 hv7 he
    dsimp only [f]
    have hv_eq : v - 1 + 1 = v := by omega
    rw [hv_eq, if_pos he.1]
    have hmod_c : (((2 ^ v * x.val - 1) / 3) % 3 ^ 1) % 3 = ((2 ^ v * x.val - 1) / 3) % 3 := by simp
    rw [hmod_c, if_neg he.2, mul_one]
    have hge : (1 : ℝ) / (2 : ℝ) ^ (8 : ℕ) ≤ (3 : ℝ) / (2 : ℝ) ^ v := by
      have : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ (7 : ℕ) := pow_le_pow_right₀ (by norm_num) hv7
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      norm_num at this ⊢; linarith
    have h1 := Real.rpow_le_rpow (by positivity) hge (by norm_num : (0 : ℝ) ≤ 1 / 8)
    have h2 : ((1 : ℝ) / (2 : ℝ) ^ (8 : ℕ)) ^ (1 / 8 : ℝ) = 1 / 2 := by
      rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ) 8,
        ← Real.rpow_mul (by norm_num), show ((8 : ℕ) : ℝ) * (1 / 8 : ℝ) = 1 by norm_num,
        Real.rpow_one, one_div]
    linarith
  have hne' : v1 - 1 ≠ v2 - 1 := by omega
  have hle := hf_sum.sum_le_tsum ({v1 - 1, v2 - 1} : Finset ℕ) (fun j _ => hf_nn j)
  rw [Finset.sum_pair hne'] at hle
  change 1 ≤ ∑' j, f j
  linarith [hterm_ge v1 hv1_lo hv1_hi he1, hterm_ge v2 hv2_lo hv2_hi he2]

theorem decimal_escape_first_moment_ge_93_80_nonvacuous :
    ∃ (n0 : ℕ) (_ : 1 ≤ n0), True :=
  ⟨1, le_rfl, trivial⟩

theorem decimal_tilted_flow_to_words_and_deadline_wall_nonvacuous :
    ∃ (f0 f1 : Fin 5 → ℝ)
      (_ : ∀ s : Fin 5, 0 < f0 s ∧ 0 < f1 s)
      (_ : ∑ s : Fin 5, (f0 s + f1 s) = 1)
      (_ : ∀ u : Fin 5,
        f0 u + f1 u = ∑ s : Fin 5, ((if decEvenChart s = u then f0 s else 0) +
          (if decOddChart s = u then f1 s else 0)))
      (_ : ∑ s : Fin 5,
        (f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2)) = 0),
      True := by
  have hl15 : (1 : ℝ) < Real.logb 2 (15 / 4) := by
    have h := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) (by norm_num : (2 : ℝ) ^ (1 : ℝ) < 15 / 4)
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  have hl35 : (1 : ℝ) < Real.logb 2 (35 / 16) := by
    have h := Real.logb_lt_logb (b := 2) (by norm_num) (by norm_num) (by norm_num : (2 : ℝ) ^ (1 : ℝ) < 35 / 16)
    rwa [Real.logb_rpow (by norm_num) (by norm_num)] at h
  have hl98 : (0 : ℝ) < Real.logb 2 (9 / 8) := Real.logb_pos (by norm_num) (by norm_num)
  let x0 : ℝ := 10 * Real.logb 2 (15 / 4) + Real.logb 2 (35 / 16) + Real.logb 2 (9 / 8) - 5
  have hx0 : 0 < x0 := by dsimp only [x0]; linarith
  let Z : ℝ := x0 + 32
  have hZ : 0 < Z := by dsimp only [Z]; linarith
  let f0 : Fin 5 → ℝ := fun s => match s.val with
    | 0 => x0 / Z | 1 => 2 / Z | 2 => 1 / Z | 3 => 3 / Z | _ => 2 / Z
  let f1 : Fin 5 → ℝ := fun s => match s.val with
    | 0 => 11 / Z | 1 => 1 / Z | 2 => 1 / Z | 3 => 10 / Z | _ => 1 / Z
  have hf0_v : f0 0 = x0 / Z ∧ f0 1 = 2 / Z ∧ f0 2 = 1 / Z ∧ f0 3 = 3 / Z ∧ f0 4 = 2 / Z :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hf1_v : f1 0 = 11 / Z ∧ f1 1 = 1 / Z ∧ f1 2 = 1 / Z ∧ f1 3 = 10 / Z ∧ f1 4 = 1 / Z :=
    ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨f0, f1, ?_, ?_, ?_, ?_, trivial⟩
  · intro s
    match s with
    | ⟨0, _⟩ => exact ⟨by change 0 < x0 / Z; positivity, by change 0 < 11 / Z; positivity⟩
    | ⟨1, _⟩ => exact ⟨by change 0 < 2 / Z; positivity, by change 0 < 1 / Z; positivity⟩
    | ⟨2, _⟩ => exact ⟨by change 0 < 1 / Z; positivity, by change 0 < 1 / Z; positivity⟩
    | ⟨3, _⟩ => exact ⟨by change 0 < 3 / Z; positivity, by change 0 < 10 / Z; positivity⟩
    | ⟨4, _⟩ => exact ⟨by change 0 < 2 / Z; positivity, by change 0 < 1 / Z; positivity⟩
  · rw [Fin.sum_univ_five]; simp only [hf0_v, hf1_v]; dsimp only [Z]; field_simp [hZ.ne']; ring
  · intro u
    rw [Fin.sum_univ_five]
    have hev : decEvenChart 0 = 0 ∧ decEvenChart 1 = 3 ∧ decEvenChart 2 = 1 ∧
        decEvenChart 3 = 4 ∧ decEvenChart 4 = 2 := by decide
    have hodd : decOddChart 0 = 3 ∧ decOddChart 1 = 1 ∧ decOddChart 2 = 0 ∧
        decOddChart 3 = 0 ∧ decOddChart 4 = 1 := by decide
    fin_cases u <;> simp [hev, hodd, hf0_v, hf1_v] <;> ring
  · rw [Fin.sum_univ_five]
    have hd_vals : (decDigit 0 : ℝ) / 2 = 5 / 2 ∧ (decDigit 1 : ℝ) / 2 = 1 / 2 ∧
        (decDigit 2 : ℝ) / 2 = 7 / 2 ∧ (decDigit 3 : ℝ) / 2 = 3 / 2 ∧
        (decDigit 4 : ℝ) / 2 = 9 / 2 := by unfold decDigit; norm_num
    simp only [hf0_v, hf1_v, hd_vals]
    have hl12 : Real.logb 2 (1 / 2) = -1 := by
      rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg (by norm_num), Real.rpow_one, one_div],
        Real.logb_rpow (by norm_num) (by norm_num)]
    have h15 : Real.logb 2 (5 / 2) + Real.logb 2 (3 / 2) = Real.logb 2 (15 / 4) := by
      rw [← Real.logb_mul (by norm_num) (by norm_num)]; norm_num
    have h35 : Real.logb 2 (5 / 2) + Real.logb 2 (7 / 2) - 2 = Real.logb 2 (35 / 16) := by
      rw [← Real.logb_mul (by norm_num) (by norm_num)]
      have : Real.logb 2 (35 / 16) = Real.logb 2 ((5 / 2 * (7 / 2)) / 2 ^ (2 : ℕ)) := by norm_num
      rw [this, Real.logb_div (by norm_num) (by norm_num), Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)]; norm_num
    have h98 : Real.logb 2 (9 / 2) - 2 = Real.logb 2 (9 / 8) := by
      have h : Real.logb 2 (9 / 8) = Real.logb 2 ((9 / 2) / 2 ^ (2 : ℕ)) := by norm_num
      have h2 : Real.logb 2 ((9 / 2) / 2 ^ (2 : ℕ)) = Real.logb 2 (9 / 2) - 2 := by
        rw [Real.logb_div (by norm_num) (by norm_num), Real.logb_pow,
          Real.logb_self_eq_one (by norm_num)]
        push_cast; ring
      linarith
    dsimp only [x0]
    rw [hl12, ← h15, ← h35, ← h98]
    field_simp [hZ.ne']
    ring

theorem passage_exponent_gt_one_finite_attractor_nonvacuous :
    ∃ (T : ℕ → ℕ) (_ : ∀ n : ℕ, 1 ≤ n → 1 ≤ T n) (K θ : ℝ) (_ : 0 < K) (_ : 1 < θ)
      (_ : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y →
        (((@Finset.filter ℕ (fun n => Y < orbitMin T n) (Classical.decPred _)
            (Finset.Icc 1 X)).card : ℕ) : ℝ) ≤ K * (X : ℝ) * (Y : ℝ) ^ (-θ)),
      True := by
  refine ⟨fun _ => 1, fun _ _ => le_rfl, 1, 2, by norm_num, by norm_num, ?_, trivial⟩
  intro X Y _ hY
  have hempty : @Finset.filter ℕ (fun n => Y < orbitMin (fun _ => 1) n) (Classical.decPred _)
      (Finset.Icc 1 X) = ∅ := by
    classical
    rw [Finset.eq_empty_iff_forall_notMem]
    intro n hn
    simp only [Finset.mem_filter] at hn
    have hgt : Y < orbitMin (fun _ => 1) n := hn.2
    have hle : orbitMin (fun _ => 1) n ≤ 1 := by
      unfold orbitMin
      have hex : ∃ m : ℕ, ∃ k : ℕ, (fun _ : ℕ => 1)^[k] n = m := ⟨1, 1, rfl⟩
      exact @Nat.find_min' (fun m : ℕ => ∃ k : ℕ, (fun _ : ℕ => 1)^[k] n = m)
        (Classical.decPred _) hex 1 ⟨1, rfl⟩
    omega
  rw [hempty, Finset.card_empty, Nat.cast_zero]
  positivity

theorem holder_fiber_moment_barrier_and_counterexample_nonvacuous :
    ∃ (α β : Type) (_ : DecidableEq β) (A : Finset α) (f : α → β) (s M q : ℝ)
      (_ : 0 < s) (_ : 0 < M) (_ : 2 < q)
      (_ : ∀ z ∈ A.image f, ((fiberOf A f z).card : ℝ) ≤ M),
      True := by
  refine ⟨ℕ, ℕ, inferInstance, {0}, id, 1, 1, 3, by norm_num, by norm_num, by norm_num, ?_, trivial⟩
  intro z hz
  simp only [Finset.image_singleton, id_eq, Finset.mem_singleton] at hz
  subst hz
  have h1 : (fiberOf ({0} : Finset ℕ) id 0).card ≤ ({0} : Finset ℕ).card :=
    Finset.card_filter_le _ _
  have h2 : (fiberOf ({0} : Finset ℕ) id 0).card ≤ 1 := by simpa using h1
  exact_mod_cast h2

theorem two_window_A12_concrete_record_step_nonvacuous :
    ∃ (T : ℤ → ℤ) (D : ℕ → ℤ → ℝ)
      (_ : ∀ t m, 0 < D t m) (_ : ∀ m, D 0 m = 1)
      (_ : ∀ j i n, D (j + i) n = D j n * D i (T^[j] n))
      (ε β : ℝ) (_ : 0 < ε) (_ : 0 ≤ β) (n : ℤ) (j k : ℕ)
      (_ : ∀ t < j,
        Real.logb 2 (D j n) - (1 - ε) * (j : ℝ) < Real.logb 2 (D t n) - (1 - ε) * (t : ℝ)),
      True :=
  ⟨fun _ => 0, fun _ _ => 1, fun _ _ => by norm_num, fun _ => rfl, fun _ _ _ => by norm_num,
    1, 0, by norm_num, le_rfl, 0, 0, 0, fun t ht => by omega, trivial⟩

theorem classical_reserve_first_entry_and_dyadic_moment_iff_nonvacuous :
    ∃ (k V : ℕ) (_ : 1 ≤ k) (_ : V ≤ 42) (s : ℝ) (_ : 0 < s)
      (W : Fin 25 → Fin (3 ^ k) → ℝ) (w0 S m_star : ℝ)
      (_ : 0 < w0) (_ : 0 < S) (_ : 0 < m_star) (_ : m_star ≤ S)
      (_ : ∀ (h : Fin 25) (r : Fin (3 ^ k)), 0 ≤ W h r ∧ W h r ≤ S)
      (_ : ∀ r : Fin (3 ^ k), r.val % 3 ≠ 0 → w0 ≤ W (0 : Fin 25) r)
      (_ : ∀ (h : Fin 25) (x : ℕ), x % 2 = 1 → x % 3 ≠ 0 →
        W h ⟨x % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ + m_star ≤
          ∑ v ∈ Finset.Icc (cap24FirstV h) V,
            if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then
              ((2 : ℝ) ^ v / 3) ^ (-s) *
                W (cap24NextH h v)
                  ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩
            else 0),
      True := by
  refine ⟨1, 10, le_rfl, by decide, (1 / 16 : ℝ), by norm_num, fun _ _ => 1, 1, 1, (1 / 4 : ℝ),
    by norm_num, by norm_num, by norm_num, by norm_num, fun _ _ => ⟨by norm_num, le_rfl⟩,
    fun _ _ => le_rfl, ?_, trivial⟩
  intro h x _ hx3
  obtain ⟨v1, v2, hv1_lo, hv1_hi, hv2_lo, hv2_hi, hne, he1, he2⟩ := two_eligible_vals_mod9 x hx3
  have hfirst_le : cap24FirstV h ≤ 2 := by unfold cap24FirstV; have := h.isLt; omega
  have hterm_ge : ∀ v : ℕ, v ≤ 7 → (7 / 10 : ℝ) ≤ ((2 : ℝ) ^ v / 3) ^ (-(1 / 16 : ℝ)) := by
    intro v hv
    have hle : (2 : ℝ) ^ v / 3 ≤ (2 : ℝ) ^ (8 : ℕ) := by
      have : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ (7 : ℕ) := pow_le_pow_right₀ (by norm_num) hv
      norm_num at this ⊢; linarith
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hle (by norm_num : -(1 / 16 : ℝ) ≤ 0)
    have h2 : (7 / 10 : ℝ) ≤ ((2 : ℝ) ^ (8 : ℕ)) ^ (-(1 / 16 : ℝ)) := by
      have hsq : (7 / 10 : ℝ) ^ (2 : ℕ) ≤ (((2 : ℝ) ^ (8 : ℕ)) ^ (-(1 / 16 : ℝ))) ^ (2 : ℕ) := by
        rw [← Real.rpow_natCast (((2 : ℝ) ^ (8 : ℕ)) ^ (-(1 / 16 : ℝ))) 2,
          ← Real.rpow_mul (pow_nonneg (by norm_num) 8),
          ← Real.rpow_natCast (2 : ℝ) 8, ← Real.rpow_mul (by norm_num),
          show ((8 : ℕ) : ℝ) * (-(1 / 16 : ℝ) * ((2 : ℕ) : ℝ)) = -1 by norm_num,
          Real.rpow_neg (by norm_num), Real.rpow_one]
        norm_num
      exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity) hsq
    exact h2.trans h1
  have hsub : ({v1, v2} : Finset ℕ) ⊆ Finset.Icc (cap24FirstV h) 10 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl <;> exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun v : ℕ =>
      if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then
        ((2 : ℝ) ^ v / 3) ^ (-(1 / 16 : ℝ)) * (1 : ℝ)
      else 0)
    hsub (fun v _ _ => by
      split_ifs
      · exact mul_nonneg (Real.rpow_pos_of_pos (by positivity) _).le (by norm_num)
      · exact le_rfl)
  rw [Finset.sum_pair hne, ite_eq_left he1, ite_eq_left he2, mul_one, mul_one] at hsum_le
  simp only [mul_one] at hsum_le ⊢
  linarith [hterm_ge v1 hv1_hi, hterm_ge v2 hv2_hi]

private def decTreeNode (m0 : ℕ) : List Bool → ℕ
  | [] => m0
  | false :: w => 2 * decTreeNode m0 w - 1
  | true :: w => 32 * decTreeNode m0 w - 1

private theorem decTreeNode_props {m0 : ℕ} (hm1 : 1 ≤ m0) (hm2 : m0 % 2 = 1) (hm5 : m0 % 5 = 1)
    (w : List Bool) :
    m0 ≤ decTreeNode m0 w ∧ decTreeNode m0 w % 2 = 1 ∧ decTreeNode m0 w % 5 = 1 ∧
      decTreeNode m0 w ≤ 32 ^ w.length * m0 := by
  induction w with
  | nil => simp [decTreeNode, hm2, hm5]
  | cons b w ih =>
    obtain ⟨hge, h2, h5, hle⟩ := ih
    cases b with
    | false =>
      simp only [decTreeNode, List.length_cons, pow_succ']
      refine ⟨by omega, by omega, by omega, ?_⟩
      calc 2 * decTreeNode m0 w - 1 ≤ 2 * decTreeNode m0 w := Nat.sub_le _ 1
        _ ≤ 32 * (32 ^ w.length * m0) := by nlinarith
        _ = 32 * 32 ^ w.length * m0 := by ring
    | true =>
      simp only [decTreeNode, List.length_cons, pow_succ']
      refine ⟨by omega, by omega, by omega, ?_⟩
      calc 32 * decTreeNode m0 w - 1 ≤ 32 * decTreeNode m0 w := Nat.sub_le _ 1
        _ ≤ 32 * (32 ^ w.length * m0) := Nat.mul_le_mul_left 32 hle
        _ = 32 * 32 ^ w.length * m0 := by ring

private theorem decTreeNode_reaches {m0 : ℕ} (hm1 : 1 ≤ m0) (hm2 : m0 % 2 = 1) (hm5 : m0 % 5 = 1)
    (w : List Bool) :
    ∃ t : ℕ, T10^[t] (decTreeNode m0 w) = m0 ∧ ∀ i < t, m0 ≤ T10^[i] (decTreeNode m0 w) := by
  induction w with
  | nil => exact ⟨0, rfl, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | cons b w ih =>
    obtain ⟨t, ht_eq, ht_ge⟩ := ih
    obtain ⟨hge, h2, h5, _⟩ := decTreeNode_props hm1 hm2 hm5 w
    have hu1 : 1 ≤ decTreeNode m0 w := by omega
    cases b with
    | false =>
      have hstep : T10 (2 * decTreeNode m0 w - 1) = decTreeNode m0 w := by
        unfold T10
        have ho : (2 * decTreeNode m0 w - 1) % 2 ≠ 0 := by omega
        have hd : (2 * decTreeNode m0 w - 1) % 10 = 1 := by omega
        rw [ite_eq_right ho, hd]; omega
      refine ⟨t + 1, ?_, ?_⟩
      · simp only [decTreeNode, Function.iterate_succ_apply, hstep, ht_eq]
      · intro i hi
        cases i with
        | zero => simp only [decTreeNode, Function.iterate_zero_apply]; omega
        | succ i => simp only [decTreeNode, Function.iterate_succ_apply, hstep]; exact ht_ge i (by omega)
    | true =>
      have h1 : T10 (32 * decTreeNode m0 w - 1) = 16 * decTreeNode m0 w := by
        unfold T10
        have ho : (32 * decTreeNode m0 w - 1) % 2 ≠ 0 := by omega
        have hd : (32 * decTreeNode m0 w - 1) % 10 = 1 := by omega
        rw [ite_eq_right ho, hd]; omega
      have h2s : T10 (16 * decTreeNode m0 w) = 8 * decTreeNode m0 w := by unfold T10; rw [ite_eq_left (by omega)]; omega
      have h3s : T10 (8 * decTreeNode m0 w) = 4 * decTreeNode m0 w := by unfold T10; rw [ite_eq_left (by omega)]; omega
      have h4s : T10 (4 * decTreeNode m0 w) = 2 * decTreeNode m0 w := by unfold T10; rw [ite_eq_left (by omega)]; omega
      have h5s : T10 (2 * decTreeNode m0 w) = decTreeNode m0 w := by unfold T10; rw [ite_eq_left (by omega)]; omega
      have h5iter : T10^[5] (32 * decTreeNode m0 w - 1) = decTreeNode m0 w := by
        simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, h1, h2s, h3s, h4s, h5s]
      refine ⟨t + 5, ?_, ?_⟩
      · simp only [decTreeNode, Function.iterate_add_apply, h5iter, ht_eq]
      · intro i hi
        match i with
        | 0 => simp only [decTreeNode, Function.iterate_zero_apply]; omega
        | 1 => simp only [decTreeNode, Function.iterate_one, h1]; omega
        | 2 => simp only [decTreeNode, Function.iterate_succ_apply, Function.iterate_zero_apply, h1, h2s]; omega
        | 3 => simp only [decTreeNode, Function.iterate_succ_apply, Function.iterate_zero_apply, h1, h2s, h3s]; omega
        | 4 => simp only [decTreeNode, Function.iterate_succ_apply, Function.iterate_zero_apply, h1, h2s, h3s, h4s]; omega
        | i + 5 =>
          simp only [decTreeNode, Function.iterate_add_apply, h5iter]
          exact ht_ge i (by omega)

private theorem decTreeNode_inj {m0 : ℕ} (hm1 : 1 ≤ m0) (hm2 : m0 % 2 = 1) (hm5 : m0 % 5 = 1)
    {w1 w2 : List Bool} (hlen : w1.length = w2.length)
    (heq : decTreeNode m0 w1 = decTreeNode m0 w2) : w1 = w2 := by
  induction w1 generalizing w2 with
  | nil =>
    cases w2 with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b1 w1 ih =>
    cases w2 with
    | nil => simp at hlen
    | cons b2 w2 =>
      have hlen' : w1.length = w2.length := by simpa using hlen
      have hp1 := decTreeNode_props hm1 hm2 hm5 w1
      have hp2 := decTreeNode_props hm1 hm2 hm5 w2
      cases b1 <;> cases b2 <;> simp only [decTreeNode] at heq
      · exact congrArg (false :: ·) (ih hlen' (by omega))
      · omega
      · omega
      · exact congrArg (true :: ·) (ih hlen' (by omega))

theorem decimal_reserve_finite_attractor_iff_nonvacuous :
    ∃ (s c0 : ℝ) (_ : 0 < s) (_ : 0 < c0)
      (_ : ∀ (M a : ℕ) (X : ℝ), 8 ≤ M → 1 ≤ a → a ≤ M → a % 2 = 1 → a % 5 ≠ 0 →
        (288 * (M : ℝ)) ≤ X →
        ∃ T : Finset ℕ,
          (∀ n ∈ T, 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧
            ∃ t : ℕ, T10^[t] n = a ∧ ∀ i < t, a ≤ T10^[i] n) ∧
          c0 * (X / (M : ℝ)) ^ s ≤ (T.card : ℝ)),
      True := by
  refine ⟨(1 / 5 : ℝ), (1 / 4 : ℝ), by norm_num, by norm_num, ?_, trivial⟩
  intro M a X hM ha1 haM ha2 ha5 hX
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  have hX_pos : (0 : ℝ) < X := by linarith
  have hex_r : ∃ r : ℕ, r ≤ 3 ∧ (2 ^ r * a) % 5 = 1 := by
    have hc : a % 5 = 1 ∨ a % 5 = 2 ∨ a % 5 = 3 ∨ a % 5 = 4 := by omega
    rcases hc with h | h | h | h
    · exact ⟨0, by decide, by omega⟩
    · exact ⟨3, by decide, by omega⟩
    · exact ⟨1, by decide, by omega⟩
    · exact ⟨2, by decide, by omega⟩
  obtain ⟨r, hr3, hr5⟩ := hex_r
  let a0 : ℕ := 2 ^ r * a
  let m0 : ℕ := 2 * a0 - 1
  have ha0_ge : a ≤ a0 := Nat.le_mul_of_pos_left a (Nat.one_le_pow r 2 (by decide))
  have hm0_1 : 1 ≤ m0 := by dsimp only [m0, a0]; omega
  have hm0_2 : m0 % 2 = 1 := by dsimp only [m0, a0]; omega
  have hm0_5 : m0 % 5 = 1 := by dsimp only [m0, a0]; omega
  have hm0_le : m0 ≤ 16 * M := by
    have hpow : 2 ^ r ≤ 8 := by
      have : 2 ^ r ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hr3
      omega
    have ha0_le : a0 ≤ 8 * M := Nat.mul_le_mul hpow haM
    dsimp only [m0]; omega
  have hm0_reach : ∃ tm : ℕ, T10^[tm] m0 = a ∧ ∀ i < tm, a ≤ T10^[i] m0 := by
    have hstep0 : T10 m0 = a0 := by
      unfold T10
      have ho : m0 % 2 ≠ 0 := by omega
      have hd : m0 % 10 = 1 := by omega
      rw [ite_eq_right ho, hd]; dsimp only [m0]; omega
    have hhalve : ∀ (e : ℕ) (k : ℕ), k ≤ e → T10^[k] (2 ^ e * a) = 2 ^ (e - k) * a := by
      intro e k hke
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih (by omega)]
        have hsplit : 2 ^ (e - k) = 2 * 2 ^ (e - (k + 1)) := by
          conv_lhs => rw [show e - k = (e - (k + 1)) + 1 by omega, pow_succ']
        unfold T10
        rw [hsplit, mul_assoc, ite_eq_left (by omega)]
        exact Nat.mul_div_cancel_left _ (by decide)
    refine ⟨r + 1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply, hstep0]; simpa using hhalve r r le_rfl
    · intro i hi
      cases i with
      | zero => simp only [Function.iterate_zero_apply]; dsimp only [m0]; omega
      | succ i =>
        rw [Function.iterate_succ_apply, hstep0, hhalve r i (by omega)]
        exact Nat.le_mul_of_pos_left a (Nat.one_le_pow _ 2 (by decide))
  let qX : ℕ := ⌊X / (16 * (M : ℝ))⌋₊
  have hqX_ge1 : 1 ≤ qX := by
    have h1 : (1 : ℝ) ≤ X / (16 * (M : ℝ)) := by
      rw [one_le_div (by positivity)]; linarith
    exact Nat.le_floor (by simpa using h1)
  let d : ℕ := Nat.log 32 qX
  let f : (Fin d → Bool) → ℕ := fun v => decTreeNode m0 (List.ofFn v)
  let T : Finset ℕ := Finset.univ.image f
  have hf_inj : Function.Injective f := by
    intro v1 v2 heq
    have hlst : List.ofFn v1 = List.ofFn v2 :=
      decTreeNode_inj hm0_1 hm0_2 hm0_5 (by simp) heq
    exact List.ofFn_injective hlst
  have hT_card : T.card = 2 ^ d := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin]
  refine ⟨T, ?_, ?_⟩
  · intro n hn
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hge, h2, _, hle⟩ := decTreeNode_props hm0_1 hm0_2 hm0_5 (List.ofFn v)
    rw [List.length_ofFn] at hle
    have h32d_le : 32 ^ d ≤ qX := Nat.pow_log_le_self 32 (by omega)
    have hn_le_X : (f v : ℝ) ≤ X := by
      have hnat : f v ≤ qX * (16 * M) := le_trans hle (Nat.mul_le_mul h32d_le hm0_le)
      have hreal : (f v : ℝ) ≤ (qX : ℝ) * (16 * (M : ℝ)) := by exact_mod_cast hnat
      have hfl : (qX : ℝ) ≤ X / (16 * (M : ℝ)) := Nat.floor_le (by positivity)
      calc (f v : ℝ) ≤ (qX : ℝ) * (16 * (M : ℝ)) := hreal
        _ ≤ (X / (16 * (M : ℝ))) * (16 * (M : ℝ)) := mul_le_mul_of_nonneg_right hfl (by positivity)
        _ = X := div_mul_cancel₀ X (by positivity)
    obtain ⟨t1, ht1_eq, ht1_ge⟩ := decTreeNode_reaches hm0_1 hm0_2 hm0_5 (List.ofFn v)
    obtain ⟨tm, htm_eq, htm_ge⟩ := hm0_reach
    refine ⟨le_trans hm0_1 hge, hn_le_X, h2, tm + t1, ?_, ?_⟩
    · rw [Function.iterate_add_apply, ht1_eq, htm_eq]
    · intro i hi
      by_cases hit : i < t1
      · exact le_trans (by dsimp only [m0]; omega) (ht1_ge i hit)
      · have hsub : i = (i - t1) + t1 := by omega
        rw [hsub, Function.iterate_add_apply, ht1_eq]
        exact htm_ge (i - t1) (by omega)
  · rw [hT_card, Nat.cast_pow, Nat.cast_ofNat]
    have hqX_lt : X / (16 * (M : ℝ)) < (32 : ℝ) ^ (d + 1) := by
      have h1 : X / (16 * (M : ℝ)) < (qX : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : qX + 1 ≤ 32 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) qX
      exact lt_of_lt_of_le h1 (by exact_mod_cast h2)
    have hpow5 : ((1 / 4 : ℝ) * (X / (M : ℝ)) ^ (1 / 5 : ℝ)) ^ (5 : ℕ) ≤ ((2 : ℝ) ^ d) ^ (5 : ℕ) := by
      rw [mul_pow, ← Real.rpow_natCast ((X / (M : ℝ)) ^ (1 / 5 : ℝ)) 5,
        ← Real.rpow_mul (by positivity), show (1 / 5 : ℝ) * ((5 : ℕ) : ℝ) = 1 by norm_num,
        Real.rpow_one, ← pow_mul, mul_comm d 5, pow_mul, show (2 : ℝ) ^ (5 : ℕ) = 32 by norm_num]
      have h32_eq : (32 : ℝ) ^ (d + 1) = 32 * (32 : ℝ) ^ d := by rw [pow_succ']
      rw [h32_eq] at hqX_lt
      have h1 : X / (M : ℝ) < 512 * (32 : ℝ) ^ d := by
        have := mul_lt_mul_of_pos_left hqX_lt (by norm_num : (0 : ℝ) < 16)
        have hlhs : 16 * (X / (16 * (M : ℝ))) = X / (M : ℝ) := by field_simp [hM_pos.ne']
        linarith
      have h1024 : (1 / 4 : ℝ) ^ (5 : ℕ) = 1 / 1024 := by norm_num
      rw [h1024]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 32) d]
    exact le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) (by positivity) hpow5

private def halfZ (x : ℤ) : ℤ := x / 2

private theorem halfZ_iter_abs_le (n : ℤ) (j : ℕ) :
    |halfZ^[j] n| * ((2 ^ j : ℕ) : ℤ) ≤ |n| + ((2 ^ j : ℕ) : ℤ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    set y := halfZ^[j] n
    have hstep : |halfZ y| * 2 ≤ |y| + 1 := by
      unfold halfZ
      rcases abs_cases y with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases abs_cases (y / 2) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
        · rw [h1, h3]; omega
    have hpow_pos : (0 : ℤ) ≤ ((2 ^ j : ℕ) : ℤ) := by positivity
    have hmul : (|halfZ y| * 2) * ((2 ^ j : ℕ) : ℤ) ≤
        (|y| + 1) * ((2 ^ j : ℕ) : ℤ) :=
      mul_le_mul_of_nonneg_right hstep hpow_pos
    have hp : ((2 ^ (j + 1) : ℕ) : ℤ) = 2 * ((2 ^ j : ℕ) : ℤ) := by
      rw [pow_succ']; push_cast; ring
    calc |halfZ y| * ((2 ^ (j + 1) : ℕ) : ℤ)
        = (|halfZ y| * 2) * ((2 ^ j : ℕ) : ℤ) := by rw [hp]; ring
      _ ≤ (|y| + 1) * ((2 ^ j : ℕ) : ℤ) := hmul
      _ = |y| * ((2 ^ j : ℕ) : ℤ) + ((2 ^ j : ℕ) : ℤ) := by ring
      _ ≤ |n| + ((2 ^ j : ℕ) : ℤ) + ((2 ^ j : ℕ) : ℤ) := by linarith
      _ = |n| + ((2 ^ (j + 1) : ℕ) : ℤ) := by rw [hp]; ring

private theorem firstLanding_halfZ_step {x m : ℤ} (hxm : x < |m|) :
    firstLanding halfZ x m = firstLanding halfZ x (halfZ m) := by
  unfold firstLanding
  split_ifs with h1 h2 h2
  · congr 1
    set j1 := @Nat.find (fun j : ℕ => |halfZ^[j] m| ≤ x) (Classical.decPred _) h1
    set j2 := @Nat.find (fun j : ℕ => |halfZ^[j] (halfZ m)| ≤ x) (Classical.decPred _) h2
    have hj1_pos : 0 < j1 := by
      by_contra h0
      have hjeq : j1 = 0 := by omega
      have hsp := @Nat.find_spec (fun j : ℕ => |halfZ^[j] m| ≤ x) (Classical.decPred _) h1
      change |halfZ^[j1] m| ≤ x at hsp
      rw [hjeq, Function.iterate_zero_apply] at hsp
      omega
    have hj1_le : j1 ≤ j2 + 1 := by
      apply @Nat.find_min' (fun j : ℕ => |halfZ^[j] m| ≤ x) (Classical.decPred _) h1
      rw [Function.iterate_succ_apply]
      exact @Nat.find_spec (fun j : ℕ => |halfZ^[j] (halfZ m)| ≤ x) (Classical.decPred _) h2
    have hj2_le : j2 ≤ j1 - 1 := by
      apply @Nat.find_min' (fun j : ℕ => |halfZ^[j] (halfZ m)| ≤ x) (Classical.decPred _) h2
      have hsp := @Nat.find_spec (fun j : ℕ => |halfZ^[j] m| ≤ x) (Classical.decPred _) h1
      change |halfZ^[j1] m| ≤ x at hsp
      rwa [show j1 = (j1 - 1) + 1 by omega, Function.iterate_succ_apply] at hsp
    have hjeq : j1 = j2 + 1 := by omega
    rw [hjeq, Function.iterate_succ_apply]
  · exfalso
    obtain ⟨j, hj⟩ := h1
    cases j with
    | zero => simp only [Function.iterate_zero_apply] at hj; omega
    | succ k => rw [Function.iterate_succ_apply] at hj; exact h2 ⟨k, hj⟩
  · exfalso
    obtain ⟨k, hk⟩ := h2
    exact h1 ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
  · rfl

private def dyadShell (k : ℕ) : Finset ℤ :=
  Finset.Ico ((2 ^ k : ℕ) : ℤ) ((2 ^ (k + 1) : ℕ) : ℤ) ∪
    Finset.Ico (-((2 ^ (k + 1) : ℕ) : ℤ)) (-((2 ^ k : ℕ) : ℤ))

private theorem dyadShell_disjoint {k1 k2 : ℕ} (hne : k1 ≠ k2) :
    Disjoint (dyadShell k1) (dyadShell k2) := by
  rw [Finset.disjoint_left]
  intro n h1 h2
  have hlt_or : k1 < k2 ∨ k2 < k1 := by omega
  have hmem_bd : ∀ k m, m ∈ dyadShell k →
      (((2 ^ k : ℕ) : ℤ) ≤ m ∧ m < ((2 ^ (k + 1) : ℕ) : ℤ)) ∨
      (-((2 ^ (k + 1) : ℕ) : ℤ) ≤ m ∧ m < -((2 ^ k : ℕ) : ℤ)) := fun k m hm => by
    rcases Finset.mem_union.mp hm with hp | hn
    · exact Or.inl (Finset.mem_Ico.mp hp)
    · exact Or.inr (Finset.mem_Ico.mp hn)
  have h1' := hmem_bd k1 n h1
  have h2' := hmem_bd k2 n h2
  rcases hlt_or with hlt | hlt
  · have hp : (2 ^ (k1 + 1) : ℕ) ≤ 2 ^ k2 := Nat.pow_le_pow_right (by decide) hlt
    have hpz : ((2 ^ (k1 + 1) : ℕ) : ℤ) ≤ ((2 ^ k2 : ℕ) : ℤ) := by exact_mod_cast hp
    have hp1 : (0 : ℤ) < ((2 ^ k1 : ℕ) : ℤ) := by positivity
    rcases h1' with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2' with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · have hp : (2 ^ (k2 + 1) : ℕ) ≤ 2 ^ k1 := Nat.pow_le_pow_right (by decide) hlt
    have hpz : ((2 ^ (k2 + 1) : ℕ) : ℤ) ≤ ((2 ^ k1 : ℕ) : ℤ) := by exact_mod_cast hp
    have hp2 : (0 : ℤ) < ((2 ^ k2 : ℕ) : ℤ) := by positivity
    rcases h1' with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases h2' with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private theorem dyadShell_abs_bounds {k : ℕ} {n : ℤ} (hn : n ∈ dyadShell k) :
    ((2 ^ k : ℕ) : ℤ) ≤ |n| ∧ |n| ≤ ((2 ^ (k + 1) : ℕ) : ℤ) := by
  rcases Finset.mem_union.mp hn with hp | hng
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hp
    have h0 : (0 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ) := by positivity
    rw [abs_of_nonneg (by omega)]; omega
  · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hng
    have h0 : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by positivity
    rw [abs_of_neg (by omega)]; omega

private noncomputable def dyadUniformProb (x : ℤ) (k : ℕ) (E : Set (Option ℤ)) : ℝ :=
  (1 / (2 * ((2 ^ k : ℕ) : ℝ))) *
    ∑ n ∈ dyadShell k, @ite ℝ (firstLanding halfZ x n ∈ E) (Classical.propDecidable _) 1 0

private theorem dyadUniformProb_succ {x : ℤ} {k : ℕ} (hxk : x < ((2 ^ (k + 1) : ℕ) : ℤ))
    (E : Set (Option ℤ)) :
    dyadUniformProb x (k + 1) E = dyadUniformProb x k E := by
  unfold dyadUniformProb
  have hpart : dyadShell (k + 1) =
      (dyadShell k).image (fun n => 2 * n) ∪ (dyadShell k).image (fun n => 2 * n + 1) := by
    ext m
    simp only [dyadShell, Finset.mem_union, Finset.mem_Ico, Finset.mem_image]
    have hp0 : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by positivity
    have hp1 : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by rw [pow_succ']; push_cast; ring
    have hp2 : ((2 ^ (k + 2) : ℕ) : ℤ) = 2 * ((2 ^ (k + 1) : ℕ) : ℤ) := by rw [pow_succ']; push_cast; ring
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · by_cases hev : m % 2 = 0
        · left; exact ⟨m / 2, Or.inl ⟨by omega, by omega⟩, by omega⟩
        · right; exact ⟨m / 2, Or.inl ⟨by omega, by omega⟩, by omega⟩
      · by_cases hev : m % 2 = 0
        · left; exact ⟨m / 2, Or.inr ⟨by omega, by omega⟩, by omega⟩
        · right; exact ⟨m / 2, Or.inr ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨n, hn, rfl⟩ | ⟨n, hn, rfl⟩) <;> omega
  have hdisj : Disjoint ((dyadShell k).image (fun n => 2 * n))
      ((dyadShell k).image (fun n => 2 * n + 1)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
    omega
  have hinj0 : Function.Injective (fun n : ℤ => 2 * n) := fun a b h => by dsimp only at h; omega
  have hinj1 : Function.Injective (fun n : ℤ => 2 * n + 1) := fun a b h => by dsimp only at h; omega
  rw [hpart, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hinj0 h),
    Finset.sum_image (fun _ _ _ _ h => hinj1 h)]
  have hcongr0 : ∀ n ∈ dyadShell k,
      @ite ℝ (firstLanding halfZ x (2 * n) ∈ E) (Classical.propDecidable _) 1 0 =
      @ite ℝ (firstLanding halfZ x n ∈ E) (Classical.propDecidable _) 1 0 := fun n hn => by
    have hmem : 2 * n ∈ dyadShell (k + 1) := by
      rw [hpart]; exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hn)
    have hxm : x < |2 * n| := lt_of_lt_of_le hxk (dyadShell_abs_bounds hmem).1
    rw [firstLanding_halfZ_step hxm, show halfZ (2 * n) = n by unfold halfZ; omega]
  have hcongr1 : ∀ n ∈ dyadShell k,
      @ite ℝ (firstLanding halfZ x (2 * n + 1) ∈ E) (Classical.propDecidable _) 1 0 =
      @ite ℝ (firstLanding halfZ x n ∈ E) (Classical.propDecidable _) 1 0 := fun n hn => by
    have hmem : 2 * n + 1 ∈ dyadShell (k + 1) := by
      rw [hpart]; exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hn)
    have hxm : x < |2 * n + 1| := lt_of_lt_of_le hxk (dyadShell_abs_bounds hmem).1
    rw [firstLanding_halfZ_step hxm, show halfZ (2 * n + 1) = n by unfold halfZ; omega]
  rw [Finset.sum_congr rfl hcongr0, Finset.sum_congr rfl hcongr1]
  have hp : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
  rw [hp]; ring

private theorem dyadUniformProb_eq_of_ge {x : ℤ} {K k : ℕ}
    (hxK : x < ((2 ^ K : ℕ) : ℤ)) (hKk : K ≤ k) (E : Set (Option ℤ)) :
    dyadUniformProb x k E = dyadUniformProb x K E := by
  induction k, hKk using Nat.le_induction with
  | base => rfl
  | succ m hm ih =>
    have hxm : x < ((2 ^ (m + 1) : ℕ) : ℤ) := by
      have hp : 2 ^ K ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le hxK (by exact_mod_cast hp)
    rw [dyadUniformProb_succ hxm E, ih]

private theorem halfZ_exp_spec :
    Real.exp ((1 : ℝ) * (1 / 4 : ℝ)) * (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  have hpow4 : (Real.exp (1 / 4 : ℝ) * (1 / 2 : ℝ)) ^ (4 : ℕ) ≤
      ((2 : ℝ) ^ (-(1 / 4 : ℝ))) ^ (4 : ℕ) := by
    rw [mul_pow, ← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * (1 / 4 : ℝ) = 1 by norm_num,
      ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 4 : ℝ))) 4, ← Real.rpow_mul (by norm_num),
      show -(1 / 4 : ℝ) * ((4 : ℕ) : ℝ) = -1 by norm_num, Real.rpow_neg_one]
    have he := Real.exp_one_lt_d9
    norm_num; linarith
  simpa only [one_mul] using le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by positivity) hpow4

theorem thm1a_end_to_end_finite_scale_bound_nonvacuous :
    ∃ (T : ℤ → ℤ) (b L : ℕ) (_ : 2 ≤ b) (hL : 1 ≤ L) (_ : b ∣ L)
      (a c : ℤ → ℤ) (_ : ∀ x : ℤ, a x ≠ 0) (_ : ∀ x : ℤ, Nat.gcd (a x).natAbs b = 1)
      (_ : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y)
      (_ : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y)
      (_ : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x)
      (C : ℝ) (_ : 0 ≤ C) (_ : ∀ x : ℤ, |(c x : ℝ)| ≤ C)
      (r : ℕ) (P : Fin r → ℕ) (_ : ∀ s : Fin r, 2 ≤ P s) (Amax : ℕ) (_ : 2 ≤ Amax)
      (_ : ∀ x : ℤ, (a x).natAbs ≤ Amax)
      (_ : ∀ x : ℤ, ∃ e : Fin r → ℕ, (a x).natAbs = ∏ s : Fin r, (P s) ^ (e s))
      (lam t σ R vmin vmax : ℝ) (_ : 0 < lam) (_ : lam < Real.log (b : ℝ))
      (_ : 0 < t) (_ : 0 < σ) (_ : 0 < R) (_ : 0 < vmin) (_ : vmin ≤ vmax)
      (v : Fin L → ℝ) (_ : ∀ q : Fin L, vmin ≤ v q ∧ v q ≤ vmax)
      (_ : ∀ q : Fin L, ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
        ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
          v ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
            Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩ ≤ R * v q)
      (_ : Real.exp (t * lam) * R ≤ (b : ℝ) ^ (-σ)),
      True := by
  refine ⟨halfZ, 2, 2, le_rfl, by decide, dvd_rfl, fun _ => 1, fun x => -(x % 2),
    fun _ => one_ne_zero, fun _ => by simp, fun _ _ _ => rfl,
    fun x y hxy => by dsimp only; omega, fun x => by dsimp only; unfold halfZ; omega,
    1, zero_le_one, ?_, 0, Fin.elim0, fun s => Fin.elim0 s, 2, le_rfl,
    fun _ => by norm_num, fun _ => ⟨Fin.elim0, by simp⟩,
    1 / 4, 1, 1 / 4, 1 / 2, 1, 1, by norm_num,
    by linarith [Real.log_two_gt_d9], by norm_num, by norm_num, by norm_num,
    by norm_num, le_rfl, fun _ => 1, fun _ => ⟨le_rfl, le_rfl⟩, ?_, halfZ_exp_spec, trivial⟩
  · intro x
    have h0 : 0 ≤ x % 2 := Int.emod_nonneg x (by decide)
    have h2 : x % 2 < 2 := Int.emod_lt_of_pos x (by decide)
    rw [abs_le]
    exact ⟨by exact_mod_cast (by omega : (-1 : ℤ) ≤ -(x % 2)),
      by exact_mod_cast (by omega : -(x % 2) ≤ 1)⟩
  · intro q; simp

theorem thm1b_complete_conditional_transport_nonvacuous :
    ∃ (T : ℤ → ℤ) (b L : ℕ) (_ : 2 ≤ b) (hL : 1 ≤ L) (_ : b ∣ L)
      (a c : ℤ → ℤ) (_ : ∀ x : ℤ, a x ≠ 0) (_ : ∀ x : ℤ, Nat.gcd (a x).natAbs b = 1)
      (_ : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y)
      (_ : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y)
      (_ : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x)
      (C : ℝ) (_ : 0 ≤ C) (_ : ∀ x : ℤ, |(c x : ℝ)| ≤ C)
      (r : ℕ) (P : Fin r → ℕ) (_ : ∀ s : Fin r, 2 ≤ P s) (Amax : ℕ) (_ : 2 ≤ Amax)
      (_ : ∀ x : ℤ, (a x).natAbs ≤ Amax)
      (_ : ∀ x : ℤ, ∃ e : Fin r → ℕ, (a x).natAbs = ∏ s : Fin r, (P s) ^ (e s))
      (lam t σ R vmin vmax : ℝ) (_ : 0 < lam) (_ : lam < Real.log (b : ℝ))
      (_ : 0 < t) (_ : 0 < σ) (_ : 0 < R) (_ : 0 < vmin) (_ : vmin ≤ vmax)
      (v : Fin L → ℝ) (_ : ∀ q : Fin L, vmin ≤ v q ∧ v q ≤ vmax)
      (_ : ∀ q : Fin L, ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
        ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
          v ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
            Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩ ≤ R * v q)
      (_ : Real.exp (t * lam) * R ≤ (b : ℝ) ^ (-σ))
      (α D C_step C_TV C_late C_H C_w c_late δ η : ℝ)
      (_ : 1 < α) (_ : 0 < D) (_ : 0 < C_step) (_ : 0 ≤ C_TV) (_ : 0 ≤ C_late)
      (_ : 1 ≤ C_H) (_ : 0 ≤ C_w) (_ : 0 < c_late) (_ : 0 < δ) (_ : 0 < η)
      (_ : δ + (r : ℝ) * η ≤ σ) (_ : δ ≤ η * D)
      (suppS : ℝ → Finset ℤ) (wS : ℝ → ℤ → ℝ) (_ : ∀ (z : ℝ) (n : ℤ), 0 ≤ wS z n)
      (_ : ∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), u ^ α ≤ (|n| : ℝ) ∧ (|n| : ℝ) ≤ u ^ (α ^ (2 : ℕ)))
      (_ : ∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), wS (u ^ α) n ≤ C_w / ((|n| : ℝ) * Real.log u))
      (_ : ∀ v : ℝ, 2 ≤ v → ∀ E : Set (Option ℤ),
        pushforwardProb T ⌊v⌋ (suppS (v ^ (α ^ (2 : ℕ)))) (wS (v ^ (α ^ (2 : ℕ)))) E ≤
          pushforwardProb T ⌊v⌋ (suppS (v ^ α)) (wS (v ^ α)) E + C_TV * (Real.log v) ^ (-D))
      (_ : ∀ X' : ℕ, 2 ≤ X' → ∀ E : Set (Option ℤ),
        let x : ℝ := (X' : ℝ) ^ (1 / α)
        let Shell : Finset ℤ := Finset.Ico (X' : ℤ) (2 * (X' : ℤ)) ∪ Finset.Ioc (-(2 * (X' : ℤ))) (-(X' : ℤ))
        let wH : ℤ → ℝ := fun n => (1 / (|n| : ℝ)) / (∑ m ∈ Shell, (1 / (|m| : ℝ)))
        pushforwardProb T ⌊x⌋ Shell wH E ≤
          C_H * pushforwardProb T ⌊x⌋ (suppS (x ^ α)) (wS (x ^ α)) E + C_TV * (Real.log x) ^ (-D))
      (_ : ∀ v : ℝ, 2 ≤ v → ∑ n ∈ suppS (v ^ (α ^ (2 : ℕ))),
        @ite ℝ (staysAbove T ⌊v⌋ ⌈C_step * Real.log v⌉₊ n) (Classical.propDecidable _)
          (wS (v ^ (α ^ (2 : ℕ))) n) 0 ≤ C_late * v ^ (-c_late))
      (_ : ∀ X' : ℕ, 2 ≤ X' →
        let x : ℝ := (X' : ℝ) ^ (1 / α)
        let Shell : Finset ℤ := Finset.Ico (X' : ℤ) (2 * (X' : ℤ)) ∪ Finset.Ioc (-(2 * (X' : ℤ))) (-(X' : ℤ))
        let wH : ℤ → ℝ := fun n => (1 / (|n| : ℝ)) / (∑ m ∈ Shell, (1 / (|m| : ℝ)))
        ∑ n ∈ Shell, @ite ℝ (staysAbove T ⌊x⌋ ⌈C_step * Real.log x⌉₊ n) (Classical.propDecidable _)
          (wH n) 0 ≤ C_late * x ^ (-c_late)),
      True := by
  let klo : ℝ → ℕ := fun z => Nat.log 2 ⌈z⌉₊ + 1
  let khi : ℝ → ℕ := fun z => Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ - 1
  let suppS : ℝ → Finset ℤ := fun z =>
    if 64 ≤ z then (Finset.Icc (klo z) (khi z)).biUnion dyadShell else ∅
  let wS : ℝ → ℤ → ℝ := fun z n =>
    if 64 ≤ z then
      ∑ k ∈ Finset.Icc (klo z) (khi z),
        if n ∈ dyadShell k then
          (1 / ((Finset.Icc (klo z) (khi z)).card : ℝ)) / (2 * ((2 ^ k : ℕ) : ℝ))
        else 0
    else 0
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_range : ∀ z : ℝ, 64 ≤ z →
      klo z ≤ khi z ∧
      Real.log z / (4 * Real.log 2) ≤ ((Finset.Icc (klo z) (khi z)).card : ℝ) ∧
      (∀ k ∈ Finset.Icc (klo z) (khi z), z ≤ ((2 ^ k : ℕ) : ℝ) ∧ ((2 ^ (k + 1) : ℕ) : ℝ) ≤ z ^ (2 : ℕ)) := by
    intro z hz64
    have hz_pos : 0 < z := by linarith
    have hceil_ge : 64 ≤ ⌈z⌉₊ := by
      rw [← Nat.ceil_natCast (R := ℝ) 64]; exact Nat.ceil_mono (by exact_mod_cast hz64)
    have hceil_lt : (⌈z⌉₊ : ℝ) < z + 1 := Nat.ceil_lt_add_one hz_pos.le
    have hfl_ge : 4096 ≤ ⌊z ^ (2 : ℕ)⌋₊ := Nat.le_floor (by norm_num; nlinarith)
    have h2_klo_gt : z < ((2 ^ (klo z) : ℕ) : ℝ) := by
      have h1 : ⌈z⌉₊ < 2 ^ (klo z) := Nat.lt_pow_succ_log_self (by decide) ⌈z⌉₊
      exact (Nat.le_ceil z).trans_lt (by exact_mod_cast h1)
    have h2_klo_le : ((2 ^ (klo z) : ℕ) : ℝ) ≤ 2 * (z + 1) := by
      have h1 : 2 ^ (Nat.log 2 ⌈z⌉₊) ≤ ⌈z⌉₊ := Nat.pow_log_le_self 2 (by omega)
      have h2 : ((2 ^ (klo z) : ℕ) : ℝ) = 2 * ((2 ^ (Nat.log 2 ⌈z⌉₊) : ℕ) : ℝ) := by
        dsimp only [klo]; rw [pow_succ']; push_cast; ring
      have h3 : ((2 ^ (Nat.log 2 ⌈z⌉₊) : ℕ) : ℝ) ≤ (⌈z⌉₊ : ℝ) := by exact_mod_cast h1
      linarith
    have hlog_fl_ge : 12 ≤ Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ := by
      have h1 : Nat.log 2 (2 ^ 12) ≤ Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ := Nat.log_mono_right (by omega)
      rwa [Nat.log_pow (by decide)] at h1
    have h2_khi1_le : ((2 ^ (khi z + 1) : ℕ) : ℝ) ≤ z ^ (2 : ℕ) := by
      have heq : khi z + 1 = Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ := by dsimp only [khi]; omega
      rw [heq]
      have h1 : 2 ^ (Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊) ≤ ⌊z ^ (2 : ℕ)⌋₊ := Nat.pow_log_le_self 2 (by omega)
      exact (by exact_mod_cast h1 : ((2 ^ (Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊) : ℕ) : ℝ) ≤ (⌊z ^ (2 : ℕ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have h2_khi1_gt : z ^ (2 : ℕ) / 4 < ((2 ^ (khi z + 1) : ℕ) : ℝ) := by
      have heq : khi z + 2 = Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ + 1 := by dsimp only [khi]; omega
      have h1 : z ^ (2 : ℕ) < (⌊z ^ (2 : ℕ)⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : ⌊z ^ (2 : ℕ)⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ + 1) :=
        Nat.lt_pow_succ_log_self (by decide) _
      have h3 : z ^ (2 : ℕ) < ((2 ^ (khi z + 2) : ℕ) : ℝ) := by
        rw [heq]; exact h1.trans_le (by exact_mod_cast h2)
      have h4 : ((2 ^ (khi z + 2) : ℕ) : ℝ) = 2 * ((2 ^ (khi z + 1) : ℕ) : ℝ) := by
        rw [show khi z + 2 = (khi z + 1) + 1 by omega, pow_succ']; push_cast; ring
      linarith
    have hratio : ((2 ^ (klo z) : ℕ) : ℝ) * (z / 16) < ((2 ^ (khi z + 1) : ℕ) : ℝ) := by
      have : 2 * (z + 1) * (z / 16) ≤ z ^ (2 : ℕ) / 4 := by nlinarith
      have : ((2 ^ (klo z) : ℕ) : ℝ) * (z / 16) ≤ 2 * (z + 1) * (z / 16) :=
        mul_le_mul_of_nonneg_right h2_klo_le (by positivity)
      linarith
    have hle : klo z ≤ khi z := by
      by_contra hlt; push Not at hlt
      have hpow : 2 ^ (khi z + 1) ≤ 2 ^ (klo z) := Nat.pow_le_pow_right (by decide) hlt
      have hpow_r : ((2 ^ (khi z + 1) : ℕ) : ℝ) ≤ ((2 ^ (klo z) : ℕ) : ℝ) := by exact_mod_cast hpow
      have hz16 : (1 : ℝ) ≤ z / 16 := by linarith
      nlinarith [show (0 : ℝ) < ((2 ^ (klo z) : ℕ) : ℝ) by positivity]
    have hcard_ge : Real.log z / (4 * Real.log 2) ≤ ((Finset.Icc (klo z) (khi z)).card : ℝ) := by
      rw [Nat.card_Icc]
      have hcast : ((khi z + 1 - klo z : ℕ) : ℝ) = ((khi z + 1 : ℕ) : ℝ) - (klo z : ℝ) :=
        Nat.cast_sub (by omega)
      rw [hcast]
      have hlog_r := Real.log_lt_log (by positivity) hratio
      rw [Real.log_mul (by positivity) (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
        Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_div hz_pos.ne' (by norm_num)] at hlog_r
      have hln16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      have hlnz_ge : 6 * Real.log 2 ≤ Real.log z := by
        have := Real.log_le_log (by norm_num) hz64
        rwa [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at this
      have hstep : Real.log z / 4 ≤ Real.log z - Real.log 16 := by rw [hln16]; linarith
      have hdiv : Real.log z / (4 * Real.log 2) ≤ (Real.log z - Real.log 16) / Real.log 2 := by
        rw [div_le_div_iff₀ (by positivity) hln2_pos]; nlinarith [hstep, hln2_pos]
      have hsub : (Real.log z - Real.log 16) / Real.log 2 < ((khi z + 1 : ℕ) : ℝ) - (klo z : ℝ) := by
        rw [div_lt_iff₀ hln2_pos]; linarith
      linarith
    refine ⟨hle, hcard_ge, fun k hk => ?_⟩
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    refine ⟨h2_klo_gt.le.trans (by exact_mod_cast Nat.pow_le_pow_right (by decide) h1),
      (by exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h2) :
        ((2 ^ (k + 1) : ℕ) : ℝ) ≤ ((2 ^ (khi z + 1) : ℕ) : ℝ)).trans h2_khi1_le⟩
  have hpush_eq : ∀ (x : ℤ) (z : ℝ) (K : ℕ) (E : Set (Option ℤ)),
      64 ≤ z → x < ((2 ^ K : ℕ) : ℤ) → K ≤ klo z →
      pushforwardProb halfZ x (suppS z) (wS z) E = dyadUniformProb x K E := by
    intro x z K E hz64 hxK hKk
    obtain ⟨hle, _, _⟩ := hk_range z hz64
    unfold pushforwardProb
    dsimp only [suppS, wS]
    rw [if_pos hz64, Finset.sum_biUnion (fun a _ b _ hab => dyadShell_disjoint hab)]
    have hcard_pos : (0 : ℝ) < ((Finset.Icc (klo z) (khi z)).card : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : 0 < khi z + 1 - klo z)
    have hper_k : ∀ k ∈ Finset.Icc (klo z) (khi z),
        ∑ n ∈ dyadShell k,
          @ite ℝ (firstLanding halfZ x n ∈ E) (Classical.propDecidable _)
            (if 64 ≤ z then ∑ k' ∈ Finset.Icc (klo z) (khi z),
              if n ∈ dyadShell k' then (1 / ((Finset.Icc (klo z) (khi z)).card : ℝ)) / (2 * ((2 ^ k' : ℕ) : ℝ)) else 0
            else 0) 0 =
        (1 / ((Finset.Icc (klo z) (khi z)).card : ℝ)) * dyadUniformProb x K E := by
      intro k hk
      have hcongr : ∀ n ∈ dyadShell k,
          @ite ℝ (firstLanding halfZ x n ∈ E) (Classical.propDecidable _)
            (if 64 ≤ z then ∑ k' ∈ Finset.Icc (klo z) (khi z),
              if n ∈ dyadShell k' then (1 / ((Finset.Icc (klo z) (khi z)).card : ℝ)) / (2 * ((2 ^ k' : ℕ) : ℝ)) else 0
            else 0) 0 =
          (1 / ((Finset.Icc (klo z) (khi z)).card : ℝ)) * (1 / (2 * ((2 ^ k : ℕ) : ℝ))) *
            @ite ℝ (firstLanding halfZ x n ∈ E) (Classical.propDecidable _) 1 0 := by
        intro n hn
        rw [if_pos hz64, Finset.sum_eq_single k
          (fun k' _ hk' => if_neg fun hmem => Finset.disjoint_left.mp (dyadShell_disjoint hk') hmem hn)
          (fun hnot => absurd hk hnot), if_pos hn]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, mul_assoc]
      congr 1
      exact dyadUniformProb_eq_of_ge hxK (le_trans hKk (Finset.mem_Icc.mp hk).1) E
    rw [Finset.sum_congr rfl hper_k, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_one_div_cancel hcard_pos.ne', one_mul]
  refine ⟨halfZ, 2, 2, le_rfl, by decide, dvd_rfl, fun _ => 1, fun x => -(x % 2),
    fun _ => one_ne_zero, fun _ => by simp, fun _ _ _ => rfl,
    fun x y hxy => by dsimp only; omega, fun x => by dsimp only; unfold halfZ; omega,
    1, zero_le_one, ?_, 0, Fin.elim0, fun s => Fin.elim0 s, 2, le_rfl,
    fun _ => by norm_num, fun _ => ⟨Fin.elim0, by simp⟩,
    1 / 4, 1, 1 / 4, 1 / 2, 1, 1, by norm_num,
    by linarith [Real.log_two_gt_d9], by norm_num, by norm_num, by norm_num,
    by norm_num, le_rfl, fun _ => 1, fun _ => ⟨le_rfl, le_rfl⟩, ?_, halfZ_exp_spec,
    2, 1, 16, 10, 1, 32, 10, 1, 1 / 4, 1 / 4,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    suppS, wS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro x
    have h0 : 0 ≤ x % 2 := Int.emod_nonneg x (by decide)
    have h2 : x % 2 < 2 := Int.emod_lt_of_pos x (by decide)
    rw [abs_le]
    exact ⟨by exact_mod_cast (by omega : (-1 : ℤ) ≤ -(x % 2)),
      by exact_mod_cast (by omega : -(x % 2) ≤ 1)⟩
  · intro q; simp
  · intro z n; dsimp only [wS]
    split_ifs
    · refine Finset.sum_nonneg fun k _ => ?_; split_ifs <;> positivity
    · exact le_rfl
  · intro u hu n hn
    dsimp only [suppS] at hn
    split_ifs at hn with h64
    · obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨_, _, hkb⟩ := hk_range (u ^ (2 : ℝ)) h64
      obtain ⟨hk_lo, hk_hi⟩ := hkb k hk
      obtain ⟨habs_lo, habs_hi⟩ := dyadShell_abs_bounds hnk
      have hu4 : (u ^ (2 : ℝ)) ^ (2 : ℕ) = u ^ ((2 : ℝ) ^ (2 : ℕ)) := by
        rw [← Real.rpow_natCast (u ^ (2 : ℝ)) 2, ← Real.rpow_mul (by linarith)]; congr 1; norm_num
      exact ⟨hk_lo.trans (by exact_mod_cast habs_lo),
        (by exact_mod_cast habs_hi : (|n| : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ)).trans (hk_hi.trans_eq hu4)⟩
    · simp at hn
  · intro u hu n hn
    dsimp only [suppS] at hn
    split_ifs at hn with h64
    · obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨_, hcard_ge, hkb⟩ := hk_range (u ^ (2 : ℝ)) h64
      have hu_pos : 0 < u := by linarith
      have hlogu_pos : 0 < Real.log u := Real.log_pos hu
      have hlog_u2 : Real.log (u ^ (2 : ℝ)) = 2 * Real.log u := Real.log_rpow hu_pos 2
      have hcard_ge2 : Real.log u / (2 * Real.log 2) ≤ ((Finset.Icc (klo (u ^ (2 : ℝ))) (khi (u ^ (2 : ℝ)))).card : ℝ) := by
        have heq : 2 * Real.log u / (4 * Real.log 2) = Real.log u / (2 * Real.log 2) := by ring
        rwa [hlog_u2, heq] at hcard_ge
      have hcard_pos : (0 : ℝ) < ((Finset.Icc (klo (u ^ (2 : ℝ))) (khi (u ^ (2 : ℝ)))).card : ℝ) :=
        lt_of_lt_of_le (by positivity) hcard_ge2
      dsimp only [wS]; rw [if_pos h64]
      rw [Finset.sum_eq_single k
        (fun k' _ hk' => if_neg fun hmem => Finset.disjoint_left.mp (dyadShell_disjoint hk') hmem hnk)
        (fun hnot => absurd hk hnot), if_pos hnk]
      obtain ⟨habs_lo, habs_hi⟩ := dyadShell_abs_bounds hnk
      have habs_pos : (0 : ℝ) < (|n| : ℝ) :=
        lt_of_lt_of_le (by positivity : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ)) (by exact_mod_cast habs_lo)
      have h2k_ge : (|n| : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
        have : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
        linarith [(by exact_mod_cast habs_hi : (|n| : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ))]
      have h1 : (1 / ((Finset.Icc (klo (u ^ (2 : ℝ))) (khi (u ^ (2 : ℝ)))).card : ℝ)) ≤
          2 * Real.log 2 / Real.log u := by
        rw [div_le_div_iff₀ hcard_pos hlogu_pos]
        have := mul_le_mul_of_nonneg_left hcard_ge2 (by positivity : 0 ≤ 2 * Real.log 2)
        have hl : 2 * Real.log 2 * (Real.log u / (2 * Real.log 2)) = Real.log u := by
          field_simp [hln2_pos.ne']
        linarith
      have h2 : 1 / (2 * ((2 ^ k : ℕ) : ℝ)) ≤ 1 / (|n| : ℝ) :=
        one_div_le_one_div_of_le habs_pos h2k_ge
      have h2ln2 : 2 * Real.log 2 ≤ 10 := by linarith [Real.log_two_lt_d9]
      calc (1 / ((Finset.Icc (klo (u ^ (2 : ℝ))) (khi (u ^ (2 : ℝ)))).card : ℝ)) / (2 * ((2 ^ k : ℕ) : ℝ))
          = (1 / ((Finset.Icc (klo (u ^ (2 : ℝ))) (khi (u ^ (2 : ℝ)))).card : ℝ)) * (1 / (2 * ((2 ^ k : ℕ) : ℝ))) := by ring
        _ ≤ (2 * Real.log 2 / Real.log u) * (1 / (|n| : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (2 * Real.log 2) / ((|n| : ℝ) * Real.log u) := by ring
        _ ≤ 10 / ((|n| : ℝ) * Real.log u) := div_le_div_of_nonneg_right h2ln2 (by positivity)
    · simp at hn
  · intro v hv E
    have hv_pos : 0 < v := by linarith
    have hlogv_pos : 0 < Real.log v := Real.log_pos (by linarith)
    by_cases hv8 : 8 ≤ v
    · have hv2_64 : 64 ≤ v ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
      have hv4_64 : 64 ≤ v ^ ((2 : ℝ) ^ (2 : ℕ)) := by
        rw [show (2 : ℝ) ^ (2 : ℕ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have : (8 : ℝ) ^ (4 : ℕ) ≤ v ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hv8 4
        norm_num at this; linarith
      let K : ℕ := Nat.log 2 ⌈v ^ (2 : ℝ)⌉₊ + 1
      have hK_gt : ⌊v⌋ < ((2 ^ K : ℕ) : ℤ) := by
        have h1 : ⌈v ^ (2 : ℝ)⌉₊ < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) _
        have hv_lt : v < v ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          calc v = v * 1 := (mul_one v).symm
            _ < v * v := mul_lt_mul_of_pos_left (by linarith) hv_pos
        have h2 : (⌊v⌋ : ℝ) < ((2 ^ K : ℕ) : ℝ) :=
          (Int.floor_le v).trans_lt (hv_lt.trans ((Nat.le_ceil _).trans_lt (by exact_mod_cast h1)))
        exact_mod_cast h2
      have hK_le4 : K ≤ klo (v ^ ((2 : ℝ) ^ (2 : ℕ))) := by
        dsimp only [K, klo]
        apply Nat.succ_le_succ; apply Nat.log_mono_right; apply Nat.ceil_mono
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [hpush_eq ⌊v⌋ (v ^ ((2 : ℝ) ^ (2 : ℕ))) K E hv4_64 hK_gt hK_le4,
        hpush_eq ⌊v⌋ (v ^ (2 : ℝ)) K E hv2_64 hK_gt le_rfl]
      linarith [show (0 : ℝ) ≤ 10 * (Real.log v) ^ (-(1 : ℝ)) by positivity]
    · push Not at hv8
      have h1_le : (1 : ℝ) ≤ 10 * (Real.log v) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div hlogv_pos]
        have hlog8 : Real.log v < 3 * Real.log 2 := by
          have := Real.log_lt_log hv_pos hv8
          rwa [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow] at this
        linarith [Real.log_two_lt_d9]
      have hle1 : pushforwardProb halfZ ⌊v⌋ (suppS (v ^ ((2 : ℝ) ^ (2 : ℕ))))
          (wS (v ^ ((2 : ℝ) ^ (2 : ℕ)))) E ≤ 1 := by
        unfold pushforwardProb
        dsimp only [suppS, wS]
        split_ifs with h64
        · have hle_all : ∑ n ∈ (Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).biUnion dyadShell,
              @ite ℝ (firstLanding halfZ ⌊v⌋ n ∈ E) (Classical.propDecidable _)
                (∑ k ∈ Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ)))),
                  if n ∈ dyadShell k then (1 / ((Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).card : ℝ)) / (2 * ((2 ^ k : ℕ) : ℝ)) else 0) 0 ≤
              ∑ n ∈ (Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).biUnion dyadShell,
                (∑ k ∈ Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ)))),
                  if n ∈ dyadShell k then (1 / ((Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).card : ℝ)) / (2 * ((2 ^ k : ℕ) : ℝ)) else 0) := by
            refine Finset.sum_le_sum fun n _ => ?_
            split_ifs
            · exact le_rfl
            · refine Finset.sum_nonneg fun k _ => ?_; split_ifs <;> positivity
          have heq1 : ∑ n ∈ (Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).biUnion dyadShell,
              (∑ k ∈ Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ)))),
                if n ∈ dyadShell k then (1 / ((Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).card : ℝ)) / (2 * ((2 ^ k : ℕ) : ℝ)) else 0) = 1 := by
            rw [Finset.sum_biUnion (fun a _ b _ hab => dyadShell_disjoint hab)]
            obtain ⟨hle, _, _⟩ := hk_range (v ^ ((2 : ℝ) ^ (2 : ℕ))) h64
            have hcard_pos : (0 : ℝ) < ((Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).card : ℝ) := by
              rw [Nat.card_Icc]; exact_mod_cast (by omega : 0 < khi (v ^ ((2 : ℝ) ^ (2 : ℕ))) + 1 - klo (v ^ ((2 : ℝ) ^ (2 : ℕ))))
            have hper : ∀ k ∈ Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ)))),
                ∑ n ∈ dyadShell k,
                  (∑ k' ∈ Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ)))),
                    if n ∈ dyadShell k' then (1 / ((Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).card : ℝ)) / (2 * ((2 ^ k' : ℕ) : ℝ)) else 0) =
                1 / ((Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).card : ℝ) := by
              intro k hk
              have hcongr : ∀ n ∈ dyadShell k,
                  (∑ k' ∈ Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ)))),
                    if n ∈ dyadShell k' then (1 / ((Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).card : ℝ)) / (2 * ((2 ^ k' : ℕ) : ℝ)) else 0) =
                  (1 / ((Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).card : ℝ)) / (2 * ((2 ^ k : ℕ) : ℝ)) := fun n hn => by
                rw [Finset.sum_eq_single k
                  (fun k' _ hk' => if_neg fun hmem => Finset.disjoint_left.mp (dyadShell_disjoint hk') hmem hn)
                  (fun hnot => absurd hk hnot), if_pos hn]
              rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
              have hcard_sh : ((dyadShell k).card : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by
                have hdj : Disjoint (Finset.Ico ((2 ^ k : ℕ) : ℤ) ((2 ^ (k + 1) : ℕ) : ℤ))
                    (Finset.Ico (-((2 ^ (k + 1) : ℕ) : ℤ)) (-((2 ^ k : ℕ) : ℤ))) := by
                  rw [Finset.disjoint_left]; intro m h1 h2
                  simp only [Finset.mem_Ico] at h1 h2
                  have hpos : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by positivity
                  omega
                rw [dyadShell, Finset.card_union_of_disjoint hdj, Int.card_Ico, Int.card_Ico]
                have hp : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by rw [pow_succ']; push_cast; ring
                have h1 : (((2 ^ (k + 1) : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ)).toNat = 2 ^ k := by
                  rw [hp, show 2 * ((2 ^ k : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) by ring, Int.toNat_natCast]
                have h2 : (-((2 ^ k : ℕ) : ℤ) - -((2 ^ (k + 1) : ℕ) : ℤ)).toNat = 2 ^ k := by
                  rw [hp, show -((2 ^ k : ℕ) : ℤ) - -(2 * ((2 ^ k : ℕ) : ℤ)) = ((2 ^ k : ℕ) : ℤ) by ring, Int.toNat_natCast]
                rw [h1, h2]; push_cast; ring
              rw [hcard_sh, mul_div_cancel₀ _ (by positivity)]
            rw [Finset.sum_congr rfl hper, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne']
          linarith
        · simp
      have hnn : 0 ≤ pushforwardProb halfZ ⌊v⌋ (suppS (v ^ (2 : ℝ))) (wS (v ^ (2 : ℝ))) E := by
        unfold pushforwardProb
        refine Finset.sum_nonneg fun n _ => ?_
        split_ifs
        · dsimp only [wS]; split_ifs
          · refine Finset.sum_nonneg fun k _ => ?_; split_ifs <;> positivity
          · exact le_rfl
        · exact le_rfl
      linarith
  · intro X' hX' E
    dsimp only
    set x : ℝ := (X' : ℝ) ^ (1 / (2 : ℝ))
    set Shell : Finset ℤ := Finset.Ico (X' : ℤ) (2 * (X' : ℤ)) ∪ Finset.Ioc (-(2 * (X' : ℤ))) (-(X' : ℤ))
    set wH : ℤ → ℝ := fun n => (1 / (|n| : ℝ)) / (∑ m ∈ Shell, (1 / (|m| : ℝ)))
    have hX'_pos : (0 : ℝ) < (X' : ℝ) := by exact_mod_cast (by omega : 0 < X')
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hX'_pos _
    have hx2_eq : x ^ (2 : ℝ) = (X' : ℝ) := by
      dsimp only [x]; rw [← Real.rpow_mul hX'_pos.le, show (1 / (2 : ℝ)) * 2 = 1 by norm_num, Real.rpow_one]
    have hlogx : Real.log x = Real.log (X' : ℝ) / 2 := by
      dsimp only [x]; rw [Real.log_rpow hX'_pos]; ring
    have hlogx_pos : 0 < Real.log x := by
      rw [hlogx]; exact div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < X'))) (by norm_num)
    have hsum_wH_pos : 0 < ∑ m ∈ Shell, (1 / (|m| : ℝ)) := by
      have hX'mem : (X' : ℤ) ∈ Shell :=
        Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      have hnn : ∀ m ∈ Shell, 0 ≤ (1 / (|m| : ℝ)) := fun m _ => by positivity
      have h1 := Finset.single_le_sum hnn hX'mem
      have hpos : (0 : ℝ) < 1 / (|(X' : ℤ)| : ℝ) := by
        have habs : (|(X' : ℤ)| : ℝ) = (X' : ℝ) := by
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) X')]
        rw [habs]; positivity
      linarith
    have hpush_le1 : pushforwardProb halfZ ⌊x⌋ Shell wH E ≤ 1 := by
      unfold pushforwardProb
      calc ∑ n ∈ Shell, @ite ℝ (firstLanding halfZ ⌊x⌋ n ∈ E) (Classical.propDecidable _) (wH n) 0
          ≤ ∑ n ∈ Shell, wH n := Finset.sum_le_sum fun n _ => by
            split_ifs
            · exact le_rfl
            · exact div_nonneg (by positivity) hsum_wH_pos.le
        _ = (∑ n ∈ Shell, (1 / (|n| : ℝ))) / (∑ m ∈ Shell, (1 / (|m| : ℝ))) := by
            simp only [wH, div_eq_mul_inv, ← Finset.sum_mul]
        _ = 1 := div_self hsum_wH_pos.ne'
    by_cases hX'64 : 64 ≤ X'
    · have hX'64_r : (64 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'64
      have hsum_ge1 : (1 : ℝ) ≤ ∑ m ∈ Shell, (1 / (|m| : ℝ)) := by
        have hdj : Disjoint (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))
            (Finset.Ioc (-(2 * (X' : ℤ))) (-(X' : ℤ))) := by
          rw [Finset.disjoint_left]; intro m h1 h2
          simp only [Finset.mem_Ico, Finset.mem_Ioc] at h1 h2; omega
        have hterm : ∀ m ∈ Shell, 1 / (2 * (X' : ℝ)) ≤ 1 / (|m| : ℝ) := fun m hm => by
          have hbd : (1 : ℝ) ≤ (|m| : ℝ) ∧ (|m| : ℝ) ≤ 2 * (X' : ℝ) := by
            rcases Finset.mem_union.mp hm with hp | hng
            · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hp
              have hm_nn : (0 : ℤ) ≤ m := by omega
              have hm1 : (1 : ℤ) ≤ m := by omega
              rw [abs_of_nonneg (by exact_mod_cast hm_nn)]
              exact ⟨by exact_mod_cast hm1, by exact_mod_cast h2.le⟩
            · obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hng
              have hm_neg : m < 0 := by omega
              have hm1 : (1 : ℤ) ≤ -m := by omega
              have hm2 : -m ≤ 2 * (X' : ℤ) := by omega
              rw [abs_of_neg (by exact_mod_cast hm_neg)]
              exact ⟨by exact_mod_cast hm1, by exact_mod_cast hm2⟩
          exact one_div_le_one_div_of_le (by linarith) hbd.2
        have hcard : (Shell.card : ℝ) = 2 * (X' : ℝ) := by
          dsimp only [Shell]; rw [Finset.card_union_of_disjoint hdj, Int.card_Ico, Int.card_Ioc]
          have h1 : (2 * (X' : ℤ) - (X' : ℤ)).toNat = X' := by omega
          have h2 : (-(X' : ℤ) - -(2 * (X' : ℤ))).toNat = X' := by omega
          rw [h1, h2]; push_cast; ring
        calc (1 : ℝ) = (2 * (X' : ℝ)) * (1 / (2 * (X' : ℝ))) := by field_simp [hX'_pos.ne']
          _ = ∑ _m ∈ Shell, (1 / (2 * (X' : ℝ))) := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
          _ ≤ ∑ m ∈ Shell, (1 / (|m| : ℝ)) := Finset.sum_le_sum hterm
      let k0 : ℕ := Nat.log 2 X'
      have hk0_ge6 : 6 ≤ k0 := by
        have h1 : Nat.log 2 (2 ^ 6) ≤ Nat.log 2 X' := Nat.log_mono_right (by omega)
        rwa [Nat.log_pow (by decide)] at h1
      have h2k0_le : 2 ^ k0 ≤ X' := Nat.pow_log_le_self 2 (by omega)
      have hX'_lt : X' < 2 ^ (k0 + 1) := Nat.lt_pow_succ_log_self (by decide) X'
      have hsub : Shell ⊆ dyadShell (k0 - 1) ∪ dyadShell k0 ∪ dyadShell (k0 + 1) := by
        intro n hn
        have hp0 : 2 ^ k0 = 2 * 2 ^ (k0 - 1) := by
          conv_lhs => rw [show k0 = (k0 - 1) + 1 by omega, pow_succ']
        have hp1 : 2 ^ (k0 + 1) = 2 * 2 ^ k0 := by rw [pow_succ']
        have hp2 : 2 ^ (k0 + 2) = 2 * 2 ^ (k0 + 1) := by rw [pow_succ']
        rcases Finset.mem_union.mp hn with hpos | hneg
        · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hpos
          by_cases hlt : n < ((2 ^ (k0 + 1) : ℕ) : ℤ)
          · apply Finset.mem_union_left; apply Finset.mem_union_right
            exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
          · apply Finset.mem_union_right
            exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        · obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hneg
          by_cases hlt : n < -((2 ^ (k0 + 1) : ℕ) : ℤ)
          · apply Finset.mem_union_right
            exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
          · by_cases hlt2 : n < -((2 ^ k0 : ℕ) : ℤ)
            · apply Finset.mem_union_left; apply Finset.mem_union_right
              exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, hlt2⟩)
            · apply Finset.mem_union_left; apply Finset.mem_union_left
              exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hx_lt_k : ⌊x⌋ < ((2 ^ (k0 - 1) : ℕ) : ℤ) := by
        have hsq : x ^ (2 : ℕ) < (((2 ^ (k0 - 1) : ℕ) : ℝ)) ^ (2 : ℕ) := by
          have hxsq : x ^ (2 : ℕ) = (X' : ℝ) := by
            rw [← Real.rpow_natCast x 2]; exact_mod_cast hx2_eq
          rw [hxsq]
          have hpow : 2 ^ (k0 + 1) ≤ (2 ^ (k0 - 1)) ^ 2 := by
            rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
          exact (by exact_mod_cast hX'_lt : (X' : ℝ) < ((2 ^ (k0 + 1) : ℕ) : ℝ)).trans_le
            (by exact_mod_cast hpow)
        have hlt : x < ((2 ^ (k0 - 1) : ℕ) : ℝ) := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
        exact_mod_cast (Int.floor_le x).trans_lt hlt
      have hwH_le : ∀ n ∈ Shell, wH n ≤ 2 / ((2 ^ k0 : ℕ) : ℝ) := fun n hn => by
        have habs_ge : ((2 ^ k0 : ℕ) : ℝ) ≤ (|n| : ℝ) := by
          have hX'le : (X' : ℤ) ≤ |n| := by
            rcases Finset.mem_union.mp hn with hp | hng
            · obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hp; rw [abs_of_nonneg (by omega)]; exact h1
            · obtain ⟨_, h2⟩ := Finset.mem_Ioc.mp hng; rw [abs_of_neg (by omega)]; omega
          calc ((2 ^ k0 : ℕ) : ℝ) ≤ (X' : ℝ) := by exact_mod_cast h2k0_le
            _ ≤ (|n| : ℝ) := by exact_mod_cast hX'le
        have h1 : 1 / (|n| : ℝ) ≤ 1 / ((2 ^ k0 : ℕ) : ℝ) :=
          one_div_le_one_div_of_le (by positivity) habs_ge
        have h2 : wH n ≤ 1 / (|n| : ℝ) := div_le_self (by positivity) hsum_ge1
        have h2eq : (2 : ℝ) / ((2 ^ k0 : ℕ) : ℝ) = 2 * (1 / ((2 ^ k0 : ℕ) : ℝ)) := by ring
        linarith [show (0 : ℝ) ≤ 1 / ((2 ^ k0 : ℕ) : ℝ) by positivity]
      have hterm_le : pushforwardProb halfZ ⌊x⌋ Shell wH E ≤
          (2 / ((2 ^ k0 : ℕ) : ℝ)) * (∑ n ∈ dyadShell (k0 - 1), @ite ℝ (firstLanding halfZ ⌊x⌋ n ∈ E) (Classical.propDecidable _) 1 0 +
            ∑ n ∈ dyadShell k0, @ite ℝ (firstLanding halfZ ⌊x⌋ n ∈ E) (Classical.propDecidable _) 1 0 +
            ∑ n ∈ dyadShell (k0 + 1), @ite ℝ (firstLanding halfZ ⌊x⌋ n ∈ E) (Classical.propDecidable _) 1 0) := by
        unfold pushforwardProb
        have h1 : ∑ n ∈ Shell, @ite ℝ (firstLanding halfZ ⌊x⌋ n ∈ E) (Classical.propDecidable _) (wH n) 0 ≤
            ∑ n ∈ Shell, (2 / ((2 ^ k0 : ℕ) : ℝ)) *
              @ite ℝ (firstLanding halfZ ⌊x⌋ n ∈ E) (Classical.propDecidable _) 1 0 :=
          Finset.sum_le_sum fun n hn => by
            split_ifs
            · rw [mul_one]; exact hwH_le n hn
            · rw [mul_zero]
        rw [← Finset.mul_sum] at h1
        have h2 : ∑ n ∈ Shell, @ite ℝ (firstLanding halfZ ⌊x⌋ n ∈ E) (Classical.propDecidable _) 1 0 ≤
            ∑ n ∈ dyadShell (k0 - 1) ∪ dyadShell k0 ∪ dyadShell (k0 + 1),
              @ite ℝ (firstLanding halfZ ⌊x⌋ n ∈ E) (Classical.propDecidable _) 1 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> norm_num)
        have hdj1 : Disjoint (dyadShell (k0 - 1)) (dyadShell k0) := dyadShell_disjoint (by omega)
        have hdj2 : Disjoint (dyadShell (k0 - 1) ∪ dyadShell k0) (dyadShell (k0 + 1)) :=
          Finset.disjoint_union_left.mpr ⟨dyadShell_disjoint (by omega), dyadShell_disjoint (by omega)⟩
        rw [Finset.sum_union hdj2, Finset.sum_union hdj1] at h2
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      have hrel : (2 / ((2 ^ k0 : ℕ) : ℝ)) * (∑ n ∈ dyadShell (k0 - 1), @ite ℝ (firstLanding halfZ ⌊x⌋ n ∈ E) (Classical.propDecidable _) 1 0 +
            ∑ n ∈ dyadShell k0, @ite ℝ (firstLanding halfZ ⌊x⌋ n ∈ E) (Classical.propDecidable _) 1 0 +
            ∑ n ∈ dyadShell (k0 + 1), @ite ℝ (firstLanding halfZ ⌊x⌋ n ∈ E) (Classical.propDecidable _) 1 0) =
          2 * dyadUniformProb ⌊x⌋ (k0 - 1) E + 4 * dyadUniformProb ⌊x⌋ k0 E + 8 * dyadUniformProb ⌊x⌋ (k0 + 1) E := by
        unfold dyadUniformProb
        have hp0 : ((2 ^ k0 : ℕ) : ℝ) = 2 * ((2 ^ (k0 - 1) : ℕ) : ℝ) := by
          conv_lhs => rw [show k0 = (k0 - 1) + 1 by omega, pow_succ']
          push_cast; ring
        have hp1 : ((2 ^ (k0 + 1) : ℕ) : ℝ) = 2 * ((2 ^ k0 : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
        have hpos0 : (0 : ℝ) < ((2 ^ (k0 - 1) : ℕ) : ℝ) := by positivity
        rw [hp1, hp0]; field_simp [hpos0.ne']; ring
      have heq0 := dyadUniformProb_eq_of_ge hx_lt_k (by omega : k0 - 1 ≤ k0) E
      have heq1 := dyadUniformProb_eq_of_ge hx_lt_k (by omega : k0 - 1 ≤ k0 + 1) E
      have hk0_le_klo : k0 - 1 ≤ klo (x ^ (2 : ℝ)) := by
        rw [hx2_eq]; dsimp only [klo, k0]
        have : Nat.log 2 X' ≤ Nat.log 2 ⌈(X' : ℝ)⌉₊ := by rw [Nat.ceil_natCast]
        omega
      have hsupp_eq := hpush_eq ⌊x⌋ (x ^ (2 : ℝ)) (k0 - 1) E (hx2_eq.symm ▸ hX'64_r) hx_lt_k hk0_le_klo
      have hU_nn : 0 ≤ dyadUniformProb ⌊x⌋ (k0 - 1) E := by
        unfold dyadUniformProb
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      rw [hrel, heq0, heq1] at hterm_le
      rw [hsupp_eq]
      linarith [show (0 : ℝ) ≤ 10 * (Real.log x) ^ (-(1 : ℝ)) by positivity]
    · push Not at hX'64
      have hlogx_lt : Real.log x < 3 * Real.log 2 := by
        rw [hlogx]
        have h1 : Real.log (X' : ℝ) < 6 * Real.log 2 := by
          have := Real.log_lt_log hX'_pos (by exact_mod_cast hX'64 : (X' : ℝ) < 64)
          rwa [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow] at this
        linarith
      have h1_le : (1 : ℝ) ≤ 10 * (Real.log x) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div hlogx_pos]
        linarith [Real.log_two_lt_d9]
      have hnn : 0 ≤ pushforwardProb halfZ ⌊x⌋ (suppS (x ^ (2 : ℝ))) (wS (x ^ (2 : ℝ))) E := by
        unfold pushforwardProb
        refine Finset.sum_nonneg fun n _ => ?_
        split_ifs
        · dsimp only [wS]; split_ifs
          · refine Finset.sum_nonneg fun k _ => ?_; split_ifs <;> positivity
          · exact le_rfl
        · exact le_rfl
      linarith
  · intro v hv
    have hv_pos : 0 < v := by linarith
    have hsum0 : ∑ n ∈ suppS (v ^ ((2 : ℝ) ^ (2 : ℕ))),
        @ite ℝ (staysAbove halfZ ⌊v⌋ ⌈16 * Real.log v⌉₊ n) (Classical.propDecidable _)
          (wS (v ^ ((2 : ℝ) ^ (2 : ℕ))) n) 0 = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnot : ¬ staysAbove halfZ ⌊v⌋ ⌈16 * Real.log v⌉₊ n := by
        intro hstay
        set j := ⌈16 * Real.log v⌉₊
        have hgt := hstay j le_rfl
        have habs_le : (|n| : ℝ) ≤ v ^ (8 : ℕ) := by
          dsimp only [suppS] at hn
          split_ifs at hn with h64
          · obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hn
            obtain ⟨_, _, hkb⟩ := hk_range _ h64
            have h1 := (by exact_mod_cast (dyadShell_abs_bounds hnk).2 : (|n| : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ)).trans (hkb k hk).2
            have h2 : (v ^ ((2 : ℝ) ^ (2 : ℕ))) ^ (2 : ℕ) = v ^ (8 : ℕ) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hv_pos.le,
                show ((2 : ℝ) ^ (2 : ℕ)) * ((2 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            rwa [h2] at h1
          · simp at hn
        have h2j_gt : v ^ (8 : ℕ) < ((2 ^ j : ℕ) : ℝ) := by
          have h1 : (8 : ℝ) * Real.log v < (j : ℝ) * Real.log 2 := by
            have h16 : 16 * Real.log v ≤ (j : ℝ) := Nat.le_ceil _
            have hlnv : 0 < Real.log v := Real.log_pos (by linarith)
            nlinarith [Real.log_two_gt_d9]
          have h2 := Real.exp_lt_exp.mpr h1
          rw [show (8 : ℝ) * Real.log v = Real.log (v ^ (8 : ℕ)) by rw [Real.log_pow]; norm_num,
            Real.exp_log (pow_pos hv_pos 8),
            show (j : ℝ) * Real.log 2 = Real.log (((2 ^ j : ℕ) : ℝ)) by
              rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow],
            Real.exp_log (by positivity)] at h2
          exact h2
        have hiter := halfZ_iter_abs_le n j
        have hiter_r : (|halfZ^[j] n| : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ (|n| : ℝ) + ((2 ^ j : ℕ) : ℝ) := by
          exact_mod_cast hiter
        have hfl_ge2 : (2 : ℤ) ≤ ⌊v⌋ := Int.le_floor.mpr (by exact_mod_cast hv)
        have hlt2 : (|halfZ^[j] n| : ℝ) < 2 := by
          have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
          nlinarith
        have hlt2_z : |halfZ^[j] n| < 2 := by exact_mod_cast hlt2
        omega
      exact if_neg hnot
    rw [hsum0]; positivity
  · intro X' hX'
    dsimp only
    set x : ℝ := (X' : ℝ) ^ (1 / (2 : ℝ))
    set Shell : Finset ℤ := Finset.Ico (X' : ℤ) (2 * (X' : ℤ)) ∪ Finset.Ioc (-(2 * (X' : ℤ))) (-(X' : ℤ))
    set wH : ℤ → ℝ := fun n => (1 / (|n| : ℝ)) / (∑ m ∈ Shell, (1 / (|m| : ℝ)))
    have hX'_pos : (0 : ℝ) < (X' : ℝ) := by exact_mod_cast (by omega : 0 < X')
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hX'_pos _
    have hx_sq : x ^ (2 : ℕ) = (X' : ℝ) := by
      dsimp only [x]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hX'_pos.le,
        show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hx_ge1 : (1 : ℝ) ≤ x := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X')) (by norm_num)
    have hsum0 : ∑ n ∈ Shell,
        @ite ℝ (staysAbove halfZ ⌊x⌋ ⌈16 * Real.log x⌉₊ n) (Classical.propDecidable _) (wH n) 0 = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnot : ¬ staysAbove halfZ ⌊x⌋ ⌈16 * Real.log x⌉₊ n := by
        intro hstay
        set j := ⌈16 * Real.log x⌉₊
        have hgt := hstay j le_rfl
        have habs_le : (|n| : ℝ) ≤ 2 * (X' : ℝ) := by
          rcases Finset.mem_union.mp hn with hp | hng
          · obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hp
            have hn_nn : (0 : ℤ) ≤ n := by omega
            rw [abs_of_nonneg (by exact_mod_cast hn_nn)]; exact_mod_cast h2.le
          · obtain ⟨h1, h2⟩ := Finset.mem_Ioc.mp hng
            have hn_neg : n < 0 := by omega
            have hn2 : -n ≤ 2 * (X' : ℤ) := by omega
            rw [abs_of_neg (by exact_mod_cast hn_neg)]; exact_mod_cast hn2
        have h2j_gt : 2 * (X' : ℝ) < ((2 ^ j : ℕ) : ℝ) := by
          have hlogx_ge : Real.log 2 / 2 ≤ Real.log x := by
            dsimp only [x]; rw [Real.log_rpow hX'_pos]
            have := Real.log_le_log (by norm_num) (by exact_mod_cast hX' : (2 : ℝ) ≤ (X' : ℝ))
            linarith
          have hlog2X : Real.log (2 * (X' : ℝ)) = Real.log 2 + 2 * Real.log x := by
            rw [Real.log_mul (by norm_num) hX'_pos.ne', ← hx_sq, Real.log_pow]; push_cast; ring
          have h1 : Real.log (2 * (X' : ℝ)) < (j : ℝ) * Real.log 2 := by
            have h16 : 16 * Real.log x ≤ (j : ℝ) := Nat.le_ceil _
            rw [hlog2X]
            nlinarith [Real.log_two_gt_d9]
          have h2 := Real.exp_lt_exp.mpr h1
          rw [Real.exp_log (by positivity),
            show (j : ℝ) * Real.log 2 = Real.log (((2 ^ j : ℕ) : ℝ)) by
              rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow],
            Real.exp_log (by positivity)] at h2
          exact h2
        have hiter := halfZ_iter_abs_le n j
        have hiter_r : (|halfZ^[j] n| : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ (|n| : ℝ) + ((2 ^ j : ℕ) : ℝ) := by
          exact_mod_cast hiter
        have hfl_ge1 : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx_ge1)
        have hlt2 : (|halfZ^[j] n| : ℝ) < 2 := by
          have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
          nlinarith
        have hlt2_z : |halfZ^[j] n| < 2 := by exact_mod_cast hlt2
        omega
      exact if_neg hnot
    rw [hsum0]; positivity

theorem thm1c_decimal_polylog_trajectory_and_clock_nonvacuous :
    ∃ (lam σ B K C_A : ℝ)
      (_ : 0 < lam)
      (_ : lam < -((4 / 15 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 + (1 / 30 : ℝ) * Real.log 7 - Real.log 2))
      (_ : 0 < σ) (_ : 3 / (2 * σ) < B) (_ : 0 ≤ K) (_ : 0 < C_A)
      (_ : Real.exp ((27 / 250 : ℝ) * lam) * ((barrierRNum : ℝ) / (barrierRDen : ℝ)) ≤ (2 : ℝ) ^ (-σ))
      (_ : ∀ (N_real : ℝ) (k : ℕ), 2 ≤ N_real → 1 ≤ k →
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
          ((5 * 2 ^ k : ℕ) : ℝ) ≤ N_real ^ (-K)),
      True := by
  refine ⟨1 / 1000000, 1 / 1000, 2000, 0, 1, by norm_num, ?_, by norm_num, by norm_num, le_rfl, by norm_num,
    ?_, ?_, trivial⟩
  · have hmu_eq : (4 / 15 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 +
        (1 / 30 : ℝ) * Real.log 7 - Real.log 2 =
        (1 / 30 : ℝ) * Real.log (((3 ^ 8 * 5 ^ 5 * 7 : ℕ) : ℝ) / (2 ^ 30 : ℝ)) := by
      have h1 : (((3 ^ 8 * 5 ^ 5 * 7 : ℕ) : ℝ) / (2 ^ 30 : ℝ)) =
          ((3 : ℝ) ^ (8 : ℕ) * (5 : ℝ) ^ (5 : ℕ) * (7 : ℝ)) / (2 : ℝ) ^ (30 : ℕ) := by push_cast; ring
      rw [h1, Real.log_div (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow]
      push_cast; ring
    have hbd := decimal_stationary_rates_and_log_R_bounds.2.2.2.1
    linarith
  · have hR_pos : (0 : ℝ) < (barrierRNum : ℝ) / (barrierRDen : ℝ) := by
      unfold barrierRNum barrierRDen; norm_num
    have hlogR := decimal_perron_rows_and_scaled_log_R_bounds.2.1
    have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog_lhs : Real.log (Real.exp ((27 / 250 : ℝ) * (1 / 1000000 : ℝ)) *
          ((barrierRNum : ℝ) / (barrierRDen : ℝ))) ≤
        Real.log ((2 : ℝ) ^ (-(1 / 1000 : ℝ))) := by
      rw [Real.log_mul (Real.exp_pos _).ne' hR_pos.ne', Real.log_exp, Real.log_rpow (by norm_num)]
      have hR_log : Real.log ((barrierRNum : ℝ) / (barrierRDen : ℝ)) < -(3 / 580 : ℝ) * Real.log 2 := by
        unfold Real.logb at hlogR
        rw [← neg_div] at hlogR
        have := (lt_div_iff₀ hln2_pos).mp hlogR
        linarith
      linarith [Real.log_two_gt_d9]
    exact (Real.log_le_log_iff (mul_pos (Real.exp_pos _) hR_pos) (by positivity)).mp hlog_lhs
  · intro N_real k _ _
    simp only [neg_zero, Real.rpow_zero]
    have hpos : (0 : ℝ) < ((5 * 2 ^ k : ℕ) : ℝ) := by positivity
    rw [div_le_one hpos]
    exact_mod_cast (Finset.card_filter_le Finset.univ _).trans_eq (Fintype.card_fin _)

theorem thm5a_concrete_T3_T10_two_window_transfer_nonvacuous :
    ∃ (isDec : Bool) (ε β g' h η α D C_step C_TV C_late C_H C1 C_w c_late : ℝ)
      (_ : 0 < ε) (_ : 0 ≤ β) (_ : 1 + β ≤ ε⁻¹) (_ : 0 < g') (_ : 0 < h) (_ : 0 < η)
      (_ : 1 < α) (_ : 0 < D) (_ : 0 < C_step) (_ : 0 ≤ C_TV) (_ : 0 ≤ C_late)
      (_ : 1 ≤ C_H) (_ : 0 ≤ C1) (_ : 0 ≤ C_w) (_ : 0 < c_late)
      (_ : h + (if isDec then (3 : ℝ) else 1) * η ≤ g') (_ : h ≤ η * D)
      (_k0 : ℕ),
      True :=
  ⟨false, 1 / 4, 0, 1 / 2, 1 / 4, 1 / 4, 2, 1, 1, 0, 0, 1, 0, 0, 1,
    by norm_num, le_rfl, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, le_rfl, le_rfl,
    le_rfl, le_rfl, le_rfl, by norm_num, by norm_num, by norm_num, 0, trivial⟩

theorem decimal_tree_count_from_row_inequalities_nonvacuous :
    ∃ (Q : ℕ) (_ : 35 ∣ Q) (hQ_pos : 0 < Q) (s : ℝ) (_ : 0 < s)
      (W : Bool → Fin 9 → Fin Q → ℝ) (w0 S : ℝ) (_ : 0 < w0) (_ : 0 < S)
      (_ : ∀ (ty : Bool) (h : Fin 9) (r : Fin Q), 0 ≤ W ty h r ∧ W ty h r ≤ S)
      (_ : ∀ (r : Fin Q), r.val % 5 = 1 → w0 ≤ W false (0 : Fin 9) r)
      (_ : ∀ (ty : Bool) (h : Fin 9) (x : ℕ), x % 2 = 1 → x % 5 = (if ty then 2 else 1) →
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
            else 0)),
      True := by
  refine ⟨35, dvd_rfl, by decide, 1 / 100, by norm_num, fun _ _ _ => 1, 1, 1, by norm_num, by norm_num,
    fun _ _ _ => ⟨zero_le_one, le_rfl⟩, fun _ _ => le_rfl, ?_, trivial⟩
  intro ty h x _ _
  have hmix_nn : 0 ≤ ∑ k ∈ Finset.range 11, ∑ w ∈ Finset.Icc 1 32,
      let v : ℕ := (if ty then 3 else 4) + 4 * k
      if (2 ^ v * x - 1) % 25 = 0 ∧ (2 ^ w * ((2 ^ v * x - 1) / 5) - 1) % 7 = 0 ∧
          11 ≤ h.val + 2 * (v + w) then
        ((2 : ℝ) ^ (v + w) / 35) ^ (-(1 / 100 : ℝ)) * 1
      else 0 := by
    refine Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun w _ => ?_
    dsimp only; split_ifs <;> positivity
  have hnat_ge : (5 : ℝ) ≤ ∑ k ∈ Finset.range 10,
      let v : ℕ := (if ty then 4 else 1) + 4 * k
      ((2 : ℝ) ^ v) ^ (-(1 / 100 : ℝ)) * 1 := by
    calc (5 : ℝ) = ∑ _k ∈ Finset.range 10, (1 / 2 : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
      _ ≤ ∑ k ∈ Finset.range 10,
            let v : ℕ := (if ty then 4 else 1) + 4 * k
            ((2 : ℝ) ^ v) ^ (-(1 / 100 : ℝ)) * 1 := by
          refine Finset.sum_le_sum fun k hk => ?_
          dsimp only; rw [mul_one]
          have hklt : k < 10 := Finset.mem_range.mp hk
          have hv_le : (if ty then 4 else 1) + 4 * k ≤ 100 := by cases ty <;> simp <;> omega
          have hpow_le : (2 : ℝ) ^ ((if ty then 4 else 1) + 4 * k) ≤ (2 : ℝ) ^ (100 : ℕ) :=
            pow_le_pow_right₀ (by norm_num) hv_le
          have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hpow_le (by norm_num : -(1 / 100 : ℝ) ≤ 0)
          have h2 : ((2 : ℝ) ^ (100 : ℕ)) ^ (-(1 / 100 : ℝ)) = 1 / 2 := by
            rw [← Real.rpow_natCast (2 : ℝ) 100, ← Real.rpow_mul (by norm_num),
              show ((100 : ℕ) : ℝ) * (-(1 / 100 : ℝ)) = -1 by norm_num,
              Real.rpow_neg_one, one_div]
          linarith
  linarith

private theorem halfZ_resolvent_exp_spec :
    Real.exp ((1 : ℝ) * (1 / 8 : ℝ)) * (2 / 3 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 10 : ℝ)) := by
  have hln3 : (1 : ℝ) < Real.log 3 := by
    have h := Real.log_lt_log (Real.exp_pos 1) (Real.exp_one_lt_d9.trans (by norm_num : (2.7182818286 : ℝ) < 3))
    rwa [Real.log_exp] at h
  have hlog_lhs : Real.log (Real.exp ((1 : ℝ) * (1 / 8 : ℝ)) * (2 / 3 : ℝ)) ≤
      Real.log ((2 : ℝ) ^ (-(1 / 10 : ℝ))) := by
    rw [Real.log_mul (Real.exp_pos _).ne' (by norm_num), Real.log_exp,
      Real.log_div (by norm_num) (by norm_num), Real.log_rpow (by norm_num)]
    linarith [Real.log_two_lt_d9]
  exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hlog_lhs

private def posDyadShell (k : ℕ) : Finset ℤ :=
  Finset.Ico ((2 ^ k : ℕ) : ℤ) ((2 ^ (k + 1) : ℕ) : ℤ)

private theorem posDyadShell_disjoint {k1 k2 : ℕ} (hne : k1 ≠ k2) :
    Disjoint (posDyadShell k1) (posDyadShell k2) := by
  rw [Finset.disjoint_left]
  intro n h1 h2
  obtain ⟨a1, b1⟩ := Finset.mem_Ico.mp h1
  obtain ⟨a2, b2⟩ := Finset.mem_Ico.mp h2
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have hp : ((2 ^ (k1 + 1) : ℕ) : ℤ) ≤ ((2 ^ k2 : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) hlt
    omega
  · have hp : ((2 ^ (k2 + 1) : ℕ) : ℤ) ≤ ((2 ^ k1 : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) hlt
    omega

private noncomputable def posDyadUniformProb (x : ℤ) (k : ℕ) (E : Set (Option ℤ)) : ℝ :=
  (1 / ((2 ^ k : ℕ) : ℝ)) *
    ∑ n ∈ posDyadShell k, @ite ℝ (firstLanding halfZ x n ∈ E) (Classical.propDecidable _) 1 0

private theorem posDyadUniformProb_succ {x : ℤ} {k : ℕ} (hxk : x < ((2 ^ (k + 1) : ℕ) : ℤ))
    (E : Set (Option ℤ)) :
    posDyadUniformProb x (k + 1) E = posDyadUniformProb x k E := by
  unfold posDyadUniformProb
  have hpart : posDyadShell (k + 1) =
      (posDyadShell k).image (fun n => 2 * n) ∪ (posDyadShell k).image (fun n => 2 * n + 1) := by
    ext m
    simp only [posDyadShell, Finset.mem_union, Finset.mem_Ico, Finset.mem_image]
    have hp1 : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by rw [pow_succ']; push_cast; ring
    have hp2 : ((2 ^ (k + 2) : ℕ) : ℤ) = 2 * ((2 ^ (k + 1) : ℕ) : ℤ) := by rw [pow_succ']; push_cast; ring
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hev : m % 2 = 0
      · left; exact ⟨m / 2, ⟨by omega, by omega⟩, by omega⟩
      · right; exact ⟨m / 2, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨n, ⟨h1, h2⟩, rfl⟩ | ⟨n, ⟨h1, h2⟩, rfl⟩) <;> omega
  have hdisj : Disjoint ((posDyadShell k).image (fun n => 2 * n))
      ((posDyadShell k).image (fun n => 2 * n + 1)) := by
    rw [Finset.disjoint_left]
    intro m h1 h2
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h2
    omega
  rw [hpart, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h => by omega),
    Finset.sum_image (fun a _ b _ h => by omega)]
  have hev_eq : ∀ n ∈ posDyadShell k, firstLanding halfZ x (2 * n) = firstLanding halfZ x n := by
    intro n hn
    obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hn
    have h0 : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by positivity
    have hp1 : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by rw [pow_succ']; push_cast; ring
    have hxm : x < |2 * n| := by rw [abs_of_nonneg (by omega)]; omega
    rw [firstLanding_halfZ_step hxm]
    congr 1; unfold halfZ; omega
  have hodd_eq : ∀ n ∈ posDyadShell k, firstLanding halfZ x (2 * n + 1) = firstLanding halfZ x n := by
    intro n hn
    obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hn
    have h0 : (0 : ℤ) < ((2 ^ k : ℕ) : ℤ) := by positivity
    have hp1 : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by rw [pow_succ']; push_cast; ring
    have hxm : x < |2 * n + 1| := by rw [abs_of_nonneg (by omega)]; omega
    rw [firstLanding_halfZ_step hxm]
    congr 1; unfold halfZ; omega
  have hs1 : ∑ n ∈ posDyadShell k,
        @ite ℝ (firstLanding halfZ x (2 * n) ∈ E) (Classical.propDecidable _) 1 0 =
      ∑ n ∈ posDyadShell k,
        @ite ℝ (firstLanding halfZ x n ∈ E) (Classical.propDecidable _) 1 0 :=
    Finset.sum_congr rfl fun n hn => by rw [hev_eq n hn]
  have hs2 : ∑ n ∈ posDyadShell k,
        @ite ℝ (firstLanding halfZ x (2 * n + 1) ∈ E) (Classical.propDecidable _) 1 0 =
      ∑ n ∈ posDyadShell k,
        @ite ℝ (firstLanding halfZ x n ∈ E) (Classical.propDecidable _) 1 0 :=
    Finset.sum_congr rfl fun n hn => by rw [hodd_eq n hn]
  rw [hs1, hs2]
  have hp1 : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
  have hpos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  rw [hp1]; field_simp [hpos.ne']; ring

private theorem posDyadUniformProb_eq_of_ge {x : ℤ} {K k : ℕ}
    (hxK : x < ((2 ^ K : ℕ) : ℤ)) (hKk : K ≤ k) (E : Set (Option ℤ)) :
    posDyadUniformProb x k E = posDyadUniformProb x K E := by
  induction k, hKk using Nat.le_induction with
  | base => rfl
  | succ m hKm ih =>
    have hxm : x < ((2 ^ (m + 1) : ℕ) : ℤ) := by
      have hp : 2 ^ K ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      exact lt_of_lt_of_le hxK (by exact_mod_cast hp)
    rw [posDyadUniformProb_succ hxm E, ih]

theorem thm1a_resolvent_finite_scale_bound_nonvacuous :
    ∃ (T : ℤ → ℤ) (b L : ℕ) (_ : 2 ≤ b) (hL : 1 ≤ L) (_ : b ∣ L)
      (a c : ℤ → ℤ) (_ : ∀ x : ℤ, a x ≠ 0) (_ : ∀ x : ℤ, Nat.gcd (a x).natAbs b = 1)
      (_ : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y)
      (_ : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y)
      (_ : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x)
      (C : ℝ) (_ : 0 ≤ C) (_ : ∀ x : ℤ, |(c x : ℝ)| ≤ C)
      (r : ℕ) (P : Fin r → ℕ) (_ : ∀ s : Fin r, 2 ≤ P s) (Amax : ℕ) (_ : 2 ≤ Amax)
      (_ : ∀ x : ℤ, (a x).natAbs ≤ Amax)
      (_ : ∀ x : ℤ, ∃ e : Fin r → ℕ, (a x).natAbs = ∏ s : Fin r, (P s) ^ (e s))
      (lam t σ R : ℝ) (_ : 0 < lam) (_ : lam < Real.log (b : ℝ))
      (_ : 0 < t) (_ : 0 < σ) (_ : 0 < R)
      (_ :
        let M_t : (Fin L → ℝ) → (Fin L → ℝ) := fun w q =>
          ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
            ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
              w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
                Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩
        ∃ j0 : ℕ, 1 ≤ j0 ∧ ∀ q : Fin L, (M_t^[j0] (fun _ => (1 : ℝ))) q < R ^ j0)
      (_ : Real.exp (t * lam) * R ≤ (b : ℝ) ^ (-σ)),
      True := by
  refine ⟨halfZ, 2, 2, le_rfl, by decide, dvd_rfl, fun _ => 1, fun x => -(x % 2),
    fun _ => one_ne_zero, fun _ => by simp, fun _ _ _ => rfl,
    fun x y hxy => by dsimp only; omega, fun x => by dsimp only; unfold halfZ; omega,
    1, zero_le_one, ?_, 0, Fin.elim0, fun s => Fin.elim0 s, 2, le_rfl,
    fun _ => by norm_num, fun _ => ⟨Fin.elim0, by simp⟩,
    1 / 8, 1, 1 / 10, 2 / 3, by norm_num,
    by linarith [Real.log_two_gt_d9], by norm_num, by norm_num, by norm_num,
    ⟨1, le_rfl, fun q => by simp; norm_num⟩, halfZ_resolvent_exp_spec, trivial⟩
  intro x
  have h0 : 0 ≤ x % 2 := Int.emod_nonneg x (by decide)
  have h2 : x % 2 < 2 := Int.emod_lt_of_pos x (by decide)
  rw [abs_le]
  exact ⟨by exact_mod_cast (by omega : (-1 : ℤ) ≤ -(x % 2)),
    by exact_mod_cast (by omega : -(x % 2) ≤ 1)⟩

theorem thm1_complete_transport_nonvacuous :
    ∃ (T : ℤ → ℤ) (b L : ℕ) (_ : 2 ≤ b) (hL : 1 ≤ L) (_ : b ∣ L)
      (a c : ℤ → ℤ) (_ : ∀ x : ℤ, a x ≠ 0) (_ : ∀ x : ℤ, Nat.gcd (a x).natAbs b = 1)
      (_ : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y)
      (_ : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y)
      (_ : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x)
      (C : ℝ) (_ : 0 ≤ C) (_ : ∀ x : ℤ, |(c x : ℝ)| ≤ C)
      (r : ℕ) (P : Fin r → ℕ) (_ : ∀ s : Fin r, 2 ≤ P s) (Amax : ℕ) (_ : 2 ≤ Amax)
      (_ : ∀ x : ℤ, (a x).natAbs ≤ Amax)
      (_ : ∀ x : ℤ, ∃ e : Fin r → ℕ, (a x).natAbs = ∏ s : Fin r, (P s) ^ (e s))
      (lam t σ R : ℝ) (_ : 0 < lam) (_ : lam < Real.log (b : ℝ))
      (_ : 0 < t) (_ : 0 < σ) (_ : 0 < R)
      (_ :
        let M_t : (Fin L → ℝ) → (Fin L → ℝ) := fun w q =>
          ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
            ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
              w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
                Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩
        ∃ j0 : ℕ, 1 ≤ j0 ∧ ∀ q : Fin L, (M_t^[j0] (fun _ => (1 : ℝ))) q < R ^ j0)
      (_ : Real.exp (t * lam) * R ≤ (b : ℝ) ^ (-σ)),
      True :=
  thm1a_resolvent_finite_scale_bound_nonvacuous

theorem thm1b_positive_shell_conditional_transport_nonvacuous :
    ∃ (T : ℤ → ℤ) (b L : ℕ) (_ : 2 ≤ b) (hL : 1 ≤ L) (_ : b ∣ L)
      (a c : ℤ → ℤ) (_ : ∀ x : ℤ, a x ≠ 0) (_ : ∀ x : ℤ, Nat.gcd (a x).natAbs b = 1)
      (_ : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y)
      (_ : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y)
      (_ : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x)
      (C : ℝ) (_ : 0 ≤ C) (_ : ∀ x : ℤ, |(c x : ℝ)| ≤ C)
      (r : ℕ) (P : Fin r → ℕ) (_ : ∀ s : Fin r, 2 ≤ P s) (Amax : ℕ) (_ : 2 ≤ Amax)
      (_ : ∀ x : ℤ, (a x).natAbs ≤ Amax)
      (_ : ∀ x : ℤ, ∃ e : Fin r → ℕ, (a x).natAbs = ∏ s : Fin r, (P s) ^ (e s))
      (lam t σ R : ℝ) (_ : 0 < lam) (_ : lam < Real.log (b : ℝ))
      (_ : 0 < t) (_ : 0 < σ) (_ : 0 < R)
      (_ :
        let M_t : (Fin L → ℝ) → (Fin L → ℝ) := fun w q =>
          ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
            ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
              w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
                Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩
        ∃ j0 : ℕ, 1 ≤ j0 ∧ ∀ q : Fin L, (M_t^[j0] (fun _ => (1 : ℝ))) q < R ^ j0)
      (_ : Real.exp (t * lam) * R ≤ (b : ℝ) ^ (-σ))
      (α D C_step C_TV C_late C_H C_w c_late δ η : ℝ)
      (_ : 1 < α) (_ : 0 < D) (_ : 0 < C_step) (_ : 0 ≤ C_TV) (_ : 0 ≤ C_late)
      (_ : 1 ≤ C_H) (_ : 0 ≤ C_w) (_ : 0 < c_late) (_ : 0 < δ) (_ : 0 < η)
      (_ : δ + (r : ℝ) * η ≤ σ) (_ : δ ≤ η * D)
      (suppS : ℝ → Finset ℤ) (wS : ℝ → ℤ → ℝ) (_ : ∀ (z : ℝ) (n : ℤ), 0 ≤ wS z n)
      (_ : ∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), u ^ α ≤ (n : ℝ) ∧ (n : ℝ) ≤ u ^ (α ^ (2 : ℕ)))
      (_ : ∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), wS (u ^ α) n ≤ C_w / ((n : ℝ) * Real.log u))
      (_ : ∀ v : ℝ, 2 ≤ v → ∀ E : Set (Option ℤ),
        pushforwardProb T ⌊v⌋ (suppS (v ^ (α ^ (2 : ℕ)))) (wS (v ^ (α ^ (2 : ℕ)))) E ≤
          pushforwardProb T ⌊v⌋ (suppS (v ^ α)) (wS (v ^ α)) E + C_TV * (Real.log v) ^ (-D))
      (_ : ∀ X' : ℕ, 2 ≤ X' → ∀ E : Set (Option ℤ),
        let x : ℝ := (X' : ℝ) ^ (1 / α)
        pushforwardProb T ⌊x⌋ (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) (harmonicShellWeight X') E ≤
          C_H * pushforwardProb T ⌊x⌋ (suppS (x ^ α)) (wS (x ^ α)) E + C_TV * (Real.log x) ^ (-D))
      (_ : ∀ v : ℝ, 2 ≤ v → ∑ n ∈ suppS (v ^ (α ^ (2 : ℕ))),
        @ite ℝ (staysAbove T ⌊v⌋ ⌈C_step * Real.log v⌉₊ n) (Classical.propDecidable _)
          (wS (v ^ (α ^ (2 : ℕ))) n) 0 ≤ C_late * v ^ (-c_late))
      (_ : ∀ X' : ℕ, 2 ≤ X' →
        let x : ℝ := (X' : ℝ) ^ (1 / α)
        ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
          @ite ℝ (staysAbove T ⌊x⌋ ⌈C_step * Real.log x⌉₊ n) (Classical.propDecidable _)
            (harmonicShellWeight X' n) 0 ≤ C_late * x ^ (-c_late)),
      True := by
  let klo : ℝ → ℕ := fun z => Nat.log 2 ⌈z⌉₊ + 1
  let khi : ℝ → ℕ := fun z => Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ - 1
  let suppS : ℝ → Finset ℤ := fun z =>
    if 64 ≤ z then (Finset.Icc (klo z) (khi z)).biUnion posDyadShell else ∅
  let wS : ℝ → ℤ → ℝ := fun z n =>
    if 64 ≤ z then
      ∑ k ∈ Finset.Icc (klo z) (khi z),
        if n ∈ posDyadShell k then
          (1 / ((Finset.Icc (klo z) (khi z)).card : ℝ)) / ((2 ^ k : ℕ) : ℝ)
        else 0
    else 0
  have hln2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hk_range : ∀ z : ℝ, 64 ≤ z →
      klo z ≤ khi z ∧
      Real.log z / (4 * Real.log 2) ≤ ((Finset.Icc (klo z) (khi z)).card : ℝ) ∧
      (∀ k ∈ Finset.Icc (klo z) (khi z), z ≤ ((2 ^ k : ℕ) : ℝ) ∧ ((2 ^ (k + 1) : ℕ) : ℝ) ≤ z ^ (2 : ℕ)) := by
    intro z hz64
    have hz_pos : 0 < z := by linarith
    have h2_klo_gt : z < ((2 ^ (klo z) : ℕ) : ℝ) := by
      have h1 : ⌈z⌉₊ < 2 ^ (Nat.log 2 ⌈z⌉₊ + 1) := Nat.lt_pow_succ_log_self (by decide) _
      exact (Nat.le_ceil z).trans_lt (by exact_mod_cast h1)
    have h2_klo_le : ((2 ^ (klo z) : ℕ) : ℝ) ≤ 4 * z := by
      have hceil_pos : 0 < ⌈z⌉₊ := Nat.ceil_pos.mpr hz_pos
      have h1 : 2 ^ Nat.log 2 ⌈z⌉₊ ≤ ⌈z⌉₊ := Nat.pow_log_le_self 2 (by omega)
      have h2 : ((2 ^ (klo z) : ℕ) : ℝ) = 2 * ((2 ^ Nat.log 2 ⌈z⌉₊ : ℕ) : ℝ) := by
        dsimp only [klo]; rw [pow_succ']; push_cast; ring
      have h3 : (⌈z⌉₊ : ℝ) < z + 1 := Nat.ceil_lt_add_one hz_pos.le
      rw [h2]
      have h1r : ((2 ^ Nat.log 2 ⌈z⌉₊ : ℕ) : ℝ) ≤ (⌈z⌉₊ : ℝ) := by exact_mod_cast h1
      linarith
    have hfl_ge : 4096 ≤ ⌊z ^ (2 : ℕ)⌋₊ := by
      have : (4096 : ℝ) ≤ z ^ (2 : ℕ) := by nlinarith
      exact Nat.le_floor this
    have hlog_ge : 1 ≤ Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ := by
      have h1 : Nat.log 2 (2 ^ 1) ≤ Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ := Nat.log_mono_right (by omega)
      rwa [Nat.log_pow (by decide)] at h1
    have h2_khi1_le : ((2 ^ (khi z + 1) : ℕ) : ℝ) ≤ z ^ (2 : ℕ) := by
      have heq : khi z + 1 = Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ := by dsimp only [khi]; omega
      rw [heq]
      have h1 : 2 ^ Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ ≤ ⌊z ^ (2 : ℕ)⌋₊ := Nat.pow_log_le_self 2 (by omega)
      exact (by exact_mod_cast h1 : ((2 ^ Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ : ℕ) : ℝ) ≤ (⌊z ^ (2 : ℕ)⌋₊ : ℝ)).trans
        (Nat.floor_le (by positivity))
    have h2_khi2_gt : z ^ (2 : ℕ) / 4 < ((2 ^ (khi z + 1) : ℕ) : ℝ) := by
      have heq : khi z + 1 = Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ := by dsimp only [khi]; omega
      rw [heq]
      have h1 : ⌊z ^ (2 : ℕ)⌋₊ < 2 ^ (Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ + 1) := Nat.lt_pow_succ_log_self (by decide) _
      have h2 : z ^ (2 : ℕ) - 1 < (⌊z ^ (2 : ℕ)⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one (z ^ (2 : ℕ))]
      have h3 : ((2 ^ (Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ + 1) : ℕ) : ℝ) = 2 * ((2 ^ Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ : ℕ) : ℝ) := by
        rw [pow_succ']; push_cast; ring
      have h1r : (⌊z ^ (2 : ℕ)⌋₊ : ℝ) < 2 * ((2 ^ Nat.log 2 ⌊z ^ (2 : ℕ)⌋₊ : ℕ) : ℝ) := by
        rw [← h3]; exact_mod_cast h1
      nlinarith
    have hratio : (z / 16) * ((2 ^ (klo z) : ℕ) : ℝ) < ((2 ^ (khi z + 1) : ℕ) : ℝ) := by
      have h1 : (z / 16) * ((2 ^ (klo z) : ℕ) : ℝ) ≤ (z / 16) * (4 * z) :=
        mul_le_mul_of_nonneg_left h2_klo_le (by positivity)
      have h2 : (z / 16) * (4 * z) = z ^ (2 : ℕ) / 4 := by ring
      linarith
    have hle : klo z ≤ khi z := by
      have hlt : 2 ^ (klo z) < 2 ^ (khi z + 1) := by
        have h1 : ((2 ^ (klo z) : ℕ) : ℝ) < ((2 ^ (khi z + 1) : ℕ) : ℝ) := by
          have hpos : (0 : ℝ) < ((2 ^ (klo z) : ℕ) : ℝ) := by positivity
          have : 4 * ((2 ^ (klo z) : ℕ) : ℝ) ≤ (z / 16) * ((2 ^ (klo z) : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right (by linarith) hpos.le
          linarith
        exact_mod_cast h1
      have hlt_exp : klo z < khi z + 1 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt
      omega
    have hcard_ge : Real.log z / (4 * Real.log 2) ≤ ((Finset.Icc (klo z) (khi z)).card : ℝ) := by
      rw [Nat.card_Icc]
      have hcast : (((khi z + 1 - klo z : ℕ) : ℝ)) = ((khi z + 1 : ℕ) : ℝ) - (klo z : ℝ) := by
        rw [Nat.cast_sub (by omega)]
      rw [hcast]
      have hlog_r := Real.log_lt_log (by positivity) hratio
      rw [Real.log_mul (by positivity) (by positivity), Nat.cast_pow, Nat.cast_ofNat, Real.log_pow,
        Nat.cast_pow, Nat.cast_ofNat, Real.log_pow, Real.log_div hz_pos.ne' (by norm_num)] at hlog_r
      have hln16 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, Real.log_pow]; push_cast; ring
      have hlnz_ge : 6 * Real.log 2 ≤ Real.log z := by
        have := Real.log_le_log (by norm_num) hz64
        rwa [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at this
      have hstep : Real.log z / 4 ≤ Real.log z - Real.log 16 := by rw [hln16]; linarith
      have hdiv : Real.log z / (4 * Real.log 2) ≤ (Real.log z - Real.log 16) / Real.log 2 := by
        rw [div_le_div_iff₀ (by positivity) hln2_pos]; nlinarith [hstep, hln2_pos]
      have hsub : (Real.log z - Real.log 16) / Real.log 2 < ((khi z + 1 : ℕ) : ℝ) - (klo z : ℝ) := by
        rw [div_lt_iff₀ hln2_pos]; linarith
      linarith
    refine ⟨hle, hcard_ge, fun k hk => ?_⟩
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hk
    refine ⟨h2_klo_gt.le.trans (by exact_mod_cast Nat.pow_le_pow_right (by decide) h1),
      (by exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ h2) :
        ((2 ^ (k + 1) : ℕ) : ℝ) ≤ ((2 ^ (khi z + 1) : ℕ) : ℝ)).trans h2_khi1_le⟩
  have hpush_eq : ∀ (x : ℤ) (z : ℝ) (K : ℕ) (E : Set (Option ℤ)),
      64 ≤ z → x < ((2 ^ K : ℕ) : ℤ) → K ≤ klo z →
      pushforwardProb halfZ x (suppS z) (wS z) E = posDyadUniformProb x K E := by
    intro x z K E hz64 hxK hKk
    obtain ⟨hle, _, _⟩ := hk_range z hz64
    unfold pushforwardProb
    dsimp only [suppS, wS]
    rw [if_pos hz64, Finset.sum_biUnion (fun a _ b _ hab => posDyadShell_disjoint hab)]
    have hcard_pos : (0 : ℝ) < ((Finset.Icc (klo z) (khi z)).card : ℝ) := by
      rw [Nat.card_Icc]; exact_mod_cast (by omega : 0 < khi z + 1 - klo z)
    have hper_k : ∀ k ∈ Finset.Icc (klo z) (khi z),
        ∑ n ∈ posDyadShell k,
          @ite ℝ (firstLanding halfZ x n ∈ E) (Classical.propDecidable _)
            (if 64 ≤ z then ∑ k' ∈ Finset.Icc (klo z) (khi z),
              if n ∈ posDyadShell k' then (1 / ((Finset.Icc (klo z) (khi z)).card : ℝ)) / ((2 ^ k' : ℕ) : ℝ) else 0
            else 0) 0 =
        (1 / ((Finset.Icc (klo z) (khi z)).card : ℝ)) * posDyadUniformProb x K E := by
      intro k hk
      have hcongr : ∀ n ∈ posDyadShell k,
          @ite ℝ (firstLanding halfZ x n ∈ E) (Classical.propDecidable _)
            (if 64 ≤ z then ∑ k' ∈ Finset.Icc (klo z) (khi z),
              if n ∈ posDyadShell k' then (1 / ((Finset.Icc (klo z) (khi z)).card : ℝ)) / ((2 ^ k' : ℕ) : ℝ) else 0
            else 0) 0 =
          (1 / ((Finset.Icc (klo z) (khi z)).card : ℝ)) * (1 / ((2 ^ k : ℕ) : ℝ)) *
            @ite ℝ (firstLanding halfZ x n ∈ E) (Classical.propDecidable _) 1 0 := by
        intro n hn
        rw [if_pos hz64, Finset.sum_eq_single k
          (fun k' _ hk' => if_neg fun hmem => Finset.disjoint_left.mp (posDyadShell_disjoint hk') hmem hn)
          (fun hnot => absurd hk hnot), if_pos hn]
        split_ifs <;> ring
      rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum, mul_assoc]
      congr 1
      exact posDyadUniformProb_eq_of_ge hxK (le_trans hKk (Finset.mem_Icc.mp hk).1) E
    rw [Finset.sum_congr rfl hper_k, Finset.sum_const, nsmul_eq_mul, ← mul_assoc,
      mul_one_div_cancel hcard_pos.ne', one_mul]
  refine ⟨halfZ, 2, 2, le_rfl, by decide, dvd_rfl, fun _ => 1, fun x => -(x % 2),
    fun _ => one_ne_zero, fun _ => by simp, fun _ _ _ => rfl,
    fun x y hxy => by dsimp only; omega, fun x => by dsimp only; unfold halfZ; omega,
    1, zero_le_one, ?_, 0, Fin.elim0, fun s => Fin.elim0 s, 2, le_rfl,
    fun _ => by norm_num, fun _ => ⟨Fin.elim0, by simp⟩,
    1 / 8, 1, 1 / 10, 2 / 3, by norm_num,
    by linarith [Real.log_two_gt_d9], by norm_num, by norm_num, by norm_num,
    ⟨1, le_rfl, fun q => by simp; norm_num⟩, halfZ_resolvent_exp_spec,
    2, 1, 16, 10, 1, 32, 10, 1, 1 / 10, 1 / 10,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num,
    suppS, wS, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · intro x
    have h0 : 0 ≤ x % 2 := Int.emod_nonneg x (by decide)
    have h2 : x % 2 < 2 := Int.emod_lt_of_pos x (by decide)
    rw [abs_le]
    exact ⟨by exact_mod_cast (by omega : (-1 : ℤ) ≤ -(x % 2)),
      by exact_mod_cast (by omega : -(x % 2) ≤ 1)⟩
  · intro z n; dsimp only [wS]
    split_ifs
    · refine Finset.sum_nonneg fun k _ => ?_; split_ifs <;> positivity
    · exact le_rfl
  · intro u hu n hn
    dsimp only [suppS] at hn
    split_ifs at hn with h64
    · obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨_, _, hkb⟩ := hk_range (u ^ (2 : ℝ)) h64
      obtain ⟨hk_lo, hk_hi⟩ := hkb k hk
      obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hnk
      have hu4 : (u ^ (2 : ℝ)) ^ (2 : ℕ) = u ^ ((2 : ℝ) ^ (2 : ℕ)) := by
        rw [← Real.rpow_natCast (u ^ (2 : ℝ)) 2, ← Real.rpow_mul (by linarith)]; congr 1; norm_num
      exact ⟨hk_lo.trans (by exact_mod_cast hn_lo),
        (by exact_mod_cast hn_hi.le : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ)).trans (hk_hi.trans_eq hu4)⟩
    · simp at hn
  · intro u hu n hn
    dsimp only [suppS] at hn
    split_ifs at hn with h64
    · obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hn
      obtain ⟨_, hcard_ge, _⟩ := hk_range (u ^ (2 : ℝ)) h64
      have hu_pos : 0 < u := by linarith
      have hlogu_pos : 0 < Real.log u := Real.log_pos hu
      have hlog_u2 : Real.log (u ^ (2 : ℝ)) = 2 * Real.log u := Real.log_rpow hu_pos 2
      have hcard_ge2 : Real.log u / (2 * Real.log 2) ≤ ((Finset.Icc (klo (u ^ (2 : ℝ))) (khi (u ^ (2 : ℝ)))).card : ℝ) := by
        have heq : 2 * Real.log u / (4 * Real.log 2) = Real.log u / (2 * Real.log 2) := by ring
        rwa [hlog_u2, heq] at hcard_ge
      have hcard_pos : (0 : ℝ) < ((Finset.Icc (klo (u ^ (2 : ℝ))) (khi (u ^ (2 : ℝ)))).card : ℝ) :=
        lt_of_lt_of_le (by positivity) hcard_ge2
      dsimp only [wS]; rw [if_pos h64]
      rw [Finset.sum_eq_single k
        (fun k' _ hk' => if_neg fun hmem => Finset.disjoint_left.mp (posDyadShell_disjoint hk') hmem hnk)
        (fun hnot => absurd hk hnot), if_pos hnk]
      obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hnk
      have hn_pos : (0 : ℝ) < (n : ℝ) :=
        lt_of_lt_of_le (by positivity : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ)) (by exact_mod_cast hn_lo)
      have h2k_ge : (n : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by
        have : ((2 ^ (k + 1) : ℕ) : ℝ) = 2 * ((2 ^ k : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
        linarith [(by exact_mod_cast hn_hi.le : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ))]
      have h1 : (1 / ((Finset.Icc (klo (u ^ (2 : ℝ))) (khi (u ^ (2 : ℝ)))).card : ℝ)) ≤
          2 * Real.log 2 / Real.log u := by
        rw [div_le_div_iff₀ hcard_pos hlogu_pos]
        have := mul_le_mul_of_nonneg_left hcard_ge2 (by positivity : 0 ≤ 2 * Real.log 2)
        have hl : 2 * Real.log 2 * (Real.log u / (2 * Real.log 2)) = Real.log u := by
          field_simp [hln2_pos.ne']
        linarith
      have h2 : 1 / ((2 ^ k : ℕ) : ℝ) ≤ 2 / (n : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hn_pos]; linarith
      have h4ln2 : 4 * Real.log 2 ≤ 10 := by linarith [Real.log_two_lt_d9]
      calc (1 / ((Finset.Icc (klo (u ^ (2 : ℝ))) (khi (u ^ (2 : ℝ)))).card : ℝ)) / ((2 ^ k : ℕ) : ℝ)
          = (1 / ((Finset.Icc (klo (u ^ (2 : ℝ))) (khi (u ^ (2 : ℝ)))).card : ℝ)) * (1 / ((2 ^ k : ℕ) : ℝ)) := by ring
        _ ≤ (2 * Real.log 2 / Real.log u) * (2 / (n : ℝ)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (4 * Real.log 2) / ((n : ℝ) * Real.log u) := by ring
        _ ≤ 10 / ((n : ℝ) * Real.log u) := div_le_div_of_nonneg_right h4ln2 (by positivity)
    · simp at hn
  · intro v hv E
    have hv_pos : 0 < v := by linarith
    have hlogv_pos : 0 < Real.log v := Real.log_pos (by linarith)
    by_cases hv8 : 8 ≤ v
    · have hv2_64 : 64 ≤ v ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; nlinarith
      have hv4_64 : 64 ≤ v ^ ((2 : ℝ) ^ (2 : ℕ)) := by
        rw [show (2 : ℝ) ^ (2 : ℕ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have : (8 : ℝ) ^ (4 : ℕ) ≤ v ^ (4 : ℕ) := pow_le_pow_left₀ (by norm_num) hv8 4
        norm_num at this; linarith
      let K : ℕ := Nat.log 2 ⌈v ^ (2 : ℝ)⌉₊ + 1
      have hK_gt : ⌊v⌋ < ((2 ^ K : ℕ) : ℤ) := by
        have h1 : ⌈v ^ (2 : ℝ)⌉₊ < 2 ^ K := Nat.lt_pow_succ_log_self (by decide) _
        have hv_lt : v < v ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
          calc v = v * 1 := (mul_one v).symm
            _ < v * v := mul_lt_mul_of_pos_left (by linarith) hv_pos
        have h2 : (⌊v⌋ : ℝ) < ((2 ^ K : ℕ) : ℝ) :=
          (Int.floor_le v).trans_lt (hv_lt.trans ((Nat.le_ceil _).trans_lt (by exact_mod_cast h1)))
        exact_mod_cast h2
      have hK_le4 : K ≤ klo (v ^ ((2 : ℝ) ^ (2 : ℕ))) := by
        dsimp only [K, klo]
        apply Nat.succ_le_succ; apply Nat.log_mono_right; apply Nat.ceil_mono
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      rw [hpush_eq ⌊v⌋ (v ^ ((2 : ℝ) ^ (2 : ℕ))) K E hv4_64 hK_gt hK_le4,
        hpush_eq ⌊v⌋ (v ^ (2 : ℝ)) K E hv2_64 hK_gt le_rfl]
      linarith [show (0 : ℝ) ≤ 10 * (Real.log v) ^ (-(1 : ℝ)) by positivity]
    · push Not at hv8
      have h1_le : (1 : ℝ) ≤ 10 * (Real.log v) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div hlogv_pos]
        have hlog8 : Real.log v < 3 * Real.log 2 := by
          have := Real.log_lt_log hv_pos hv8
          rwa [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, Real.log_pow] at this
        linarith [Real.log_two_lt_d9]
      have hle1 : pushforwardProb halfZ ⌊v⌋ (suppS (v ^ ((2 : ℝ) ^ (2 : ℕ))))
          (wS (v ^ ((2 : ℝ) ^ (2 : ℕ)))) E ≤ 1 := by
        unfold pushforwardProb
        dsimp only [suppS, wS]
        split_ifs with h64
        · have hle_all : ∑ n ∈ (Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).biUnion posDyadShell,
              @ite ℝ (firstLanding halfZ ⌊v⌋ n ∈ E) (Classical.propDecidable _)
                (∑ k ∈ Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ)))),
                  if n ∈ posDyadShell k then (1 / ((Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).card : ℝ)) / ((2 ^ k : ℕ) : ℝ) else 0) 0 ≤
              ∑ n ∈ (Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).biUnion posDyadShell,
                (∑ k ∈ Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ)))),
                  if n ∈ posDyadShell k then (1 / ((Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).card : ℝ)) / ((2 ^ k : ℕ) : ℝ) else 0) := by
            refine Finset.sum_le_sum fun n _ => ?_
            split_ifs
            · exact le_rfl
            · refine Finset.sum_nonneg fun k _ => ?_; split_ifs <;> positivity
          have heq1 : ∑ n ∈ (Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).biUnion posDyadShell,
              (∑ k ∈ Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ)))),
                if n ∈ posDyadShell k then (1 / ((Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).card : ℝ)) / ((2 ^ k : ℕ) : ℝ) else 0) = 1 := by
            rw [Finset.sum_biUnion (fun a _ b _ hab => posDyadShell_disjoint hab)]
            obtain ⟨hle, _, _⟩ := hk_range (v ^ ((2 : ℝ) ^ (2 : ℕ))) h64
            have hcard_pos : (0 : ℝ) < ((Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).card : ℝ) := by
              rw [Nat.card_Icc]; exact_mod_cast (by omega : 0 < khi (v ^ ((2 : ℝ) ^ (2 : ℕ))) + 1 - klo (v ^ ((2 : ℝ) ^ (2 : ℕ))))
            have hper : ∀ k ∈ Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ)))),
                ∑ n ∈ posDyadShell k,
                  (∑ k' ∈ Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ)))),
                    if n ∈ posDyadShell k' then (1 / ((Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).card : ℝ)) / ((2 ^ k' : ℕ) : ℝ) else 0) =
                1 / ((Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).card : ℝ) := by
              intro k hk
              have hcongr : ∀ n ∈ posDyadShell k,
                  (∑ k' ∈ Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ)))),
                    if n ∈ posDyadShell k' then (1 / ((Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).card : ℝ)) / ((2 ^ k' : ℕ) : ℝ) else 0) =
                  (1 / ((Finset.Icc (klo (v ^ ((2 : ℝ) ^ (2 : ℕ)))) (khi (v ^ ((2 : ℝ) ^ (2 : ℕ))))).card : ℝ)) / ((2 ^ k : ℕ) : ℝ) := fun n hn => by
                rw [Finset.sum_eq_single k
                  (fun k' _ hk' => if_neg fun hmem => Finset.disjoint_left.mp (posDyadShell_disjoint hk') hmem hn)
                  (fun hnot => absurd hk hnot), if_pos hn]
              rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
              have hsc : ((posDyadShell k).card : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
                dsimp only [posDyadShell]; rw [Int.card_Ico]
                have h2 : ((2 ^ (k + 1) : ℕ) : ℤ) - ((2 ^ k : ℕ) : ℤ) = ((2 ^ k : ℕ) : ℤ) := by
                  rw [pow_succ']; push_cast; ring
                rw [h2, Int.toNat_natCast]
              have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
              rw [hsc]; field_simp [h2k_pos.ne']
            rw [Finset.sum_congr rfl hper, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcard_pos.ne']
          linarith
        · simp
      have hnn : 0 ≤ pushforwardProb halfZ ⌊v⌋ (suppS (v ^ (2 : ℝ))) (wS (v ^ (2 : ℝ))) E := by
        unfold pushforwardProb
        refine Finset.sum_nonneg fun n _ => ?_
        split_ifs
        · dsimp only [wS]; split_ifs
          · refine Finset.sum_nonneg fun k _ => ?_; split_ifs <;> positivity
          · exact le_rfl
        · exact le_rfl
      linarith
  · intro X' hX' E
    dsimp only
    set x : ℝ := (X' : ℝ) ^ (1 / (2 : ℝ))
    have hX'_pos : (0 : ℝ) < (X' : ℝ) := by exact_mod_cast (by omega : 0 < X')
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hX'_pos _
    have hx2_eq : x ^ (2 : ℝ) = (X' : ℝ) := by
      dsimp only [x]; rw [← Real.rpow_mul hX'_pos.le, show (1 / (2 : ℝ)) * (2 : ℝ) = 1 by norm_num, Real.rpow_one]
    have hlogx : Real.log x = Real.log (X' : ℝ) / 2 := by
      dsimp only [x]; rw [Real.log_rpow hX'_pos]; ring
    have hlogx_pos : 0 < Real.log x := by
      rw [hlogx]; have := Real.log_pos (by exact_mod_cast (by omega : 1 < X') : (1 : ℝ) < (X' : ℝ)); linarith
    have hsum_harm_pos : 0 < ∑ m ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), (1 / (m : ℝ)) := by
      refine Finset.sum_pos (fun m hm => ?_) ⟨(X' : ℤ), Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hX'_pos (by exact_mod_cast h1)
      positivity
    have hpush_le1 : pushforwardProb halfZ ⌊x⌋ (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) (harmonicShellWeight X') E ≤ 1 := by
      unfold pushforwardProb harmonicShellWeight
      calc ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
            @ite ℝ (firstLanding halfZ ⌊x⌋ n ∈ E) (Classical.propDecidable _)
              ((1 / (n : ℝ)) / (∑ m ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), (1 / (m : ℝ)))) 0
          ≤ ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
              (1 / (n : ℝ)) / (∑ m ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), (1 / (m : ℝ))) :=
            Finset.sum_le_sum fun n hn => by
              split_ifs
              · exact le_rfl
              · obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hn
                have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_lt_of_le hX'_pos (by exact_mod_cast h1)
                positivity
        _ = (∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), (1 / (n : ℝ))) /
            (∑ m ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), (1 / (m : ℝ))) := by
            simp only [div_eq_mul_inv, ← Finset.sum_mul]
        _ = 1 := div_self hsum_harm_pos.ne'
    by_cases hX'64 : 64 ≤ X'
    · have hX'64_r : (64 : ℝ) ≤ (X' : ℝ) := by exact_mod_cast hX'64
      have hsum_ge_half : (1 / 2 : ℝ) ≤ ∑ m ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), (1 / (m : ℝ)) := by
        have hterm : ∀ m ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), 1 / (2 * (X' : ℝ)) ≤ 1 / (m : ℝ) := fun m hm => by
          obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hm
          have hm_pos : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le hX'_pos (by exact_mod_cast h1)
          exact one_div_le_one_div_of_le hm_pos (by exact_mod_cast h2.le)
        have hcard : ((Finset.Ico (X' : ℤ) (2 * (X' : ℤ))).card : ℝ) = (X' : ℝ) := by
          rw [Int.card_Ico]; have : (2 * (X' : ℤ) - (X' : ℤ)).toNat = X' := by omega
          rw [this]
        calc (1 / 2 : ℝ) = (X' : ℝ) * (1 / (2 * (X' : ℝ))) := by field_simp [hX'_pos.ne']
          _ = ∑ _m ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), (1 / (2 * (X' : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul, hcard]
          _ ≤ ∑ m ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), (1 / (m : ℝ)) := Finset.sum_le_sum hterm
      let k0 : ℕ := Nat.log 2 X'
      have h2k0_le : 2 ^ k0 ≤ X' := Nat.pow_log_le_self 2 (by omega)
      have hX'_lt : X' < 2 ^ (k0 + 1) := Nat.lt_pow_succ_log_self (by decide) X'
      have hsub : Finset.Ico (X' : ℤ) (2 * (X' : ℤ)) ⊆ posDyadShell k0 ∪ posDyadShell (k0 + 1) := by
        intro n hn
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
        have hp1 : 2 ^ (k0 + 1) = 2 * 2 ^ k0 := by rw [pow_succ']
        have hp2 : 2 ^ (k0 + 2) = 2 * 2 ^ (k0 + 1) := by rw [pow_succ']
        by_cases hlt : n < ((2 ^ (k0 + 1) : ℕ) : ℤ)
        · exact Finset.mem_union_left _ (Finset.mem_Ico.mpr ⟨by omega, hlt⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
      have hx_lt_k0 : ⌊x⌋ < ((2 ^ k0 : ℕ) : ℤ) := by
        have hsq : x ^ (2 : ℕ) < (((2 ^ k0 : ℕ) : ℝ)) ^ (2 : ℕ) := by
          have hxsq : x ^ (2 : ℕ) = (X' : ℝ) := by
            rw [← Real.rpow_natCast x 2]; exact_mod_cast hx2_eq
          rw [hxsq]
          have hk0_ge6 : 6 ≤ k0 := by
            have h1 : Nat.log 2 (2 ^ 6) ≤ Nat.log 2 X' := Nat.log_mono_right (by omega)
            rwa [Nat.log_pow (by decide)] at h1
          have hpow : 2 ^ (k0 + 1) ≤ (2 ^ k0) ^ 2 := by
            rw [← pow_mul]; exact Nat.pow_le_pow_right (by decide) (by omega)
          exact (by exact_mod_cast hX'_lt : (X' : ℝ) < ((2 ^ (k0 + 1) : ℕ) : ℝ)).trans_le
            (by exact_mod_cast hpow)
        have hlt : x < ((2 ^ k0 : ℕ) : ℝ) := lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
        exact_mod_cast (Int.floor_le x).trans_lt hlt
      have hwH_le : ∀ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
          harmonicShellWeight X' n ≤ 2 / ((2 ^ k0 : ℕ) : ℝ) := fun n hn => by
        obtain ⟨h1, _⟩ := Finset.mem_Ico.mp hn
        have hn_ge : ((2 ^ k0 : ℕ) : ℝ) ≤ (n : ℝ) :=
          (by exact_mod_cast h2k0_le : ((2 ^ k0 : ℕ) : ℝ) ≤ (X' : ℝ)).trans (by exact_mod_cast h1)
        unfold harmonicShellWeight
        have h1' : 1 / (n : ℝ) ≤ 1 / ((2 ^ k0 : ℕ) : ℝ) := one_div_le_one_div_of_le (by positivity) hn_ge
        calc (1 / (n : ℝ)) / (∑ m ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), (1 / (m : ℝ)))
            ≤ (1 / ((2 ^ k0 : ℕ) : ℝ)) / (1 / 2 : ℝ) :=
              div_le_div₀ (by positivity) h1' (by norm_num) hsum_ge_half
          _ = 2 / ((2 ^ k0 : ℕ) : ℝ) := by ring
      have hterm_le : pushforwardProb halfZ ⌊x⌋ (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) (harmonicShellWeight X') E ≤
          2 * posDyadUniformProb ⌊x⌋ k0 E + 4 * posDyadUniformProb ⌊x⌋ (k0 + 1) E := by
        unfold pushforwardProb posDyadUniformProb
        have h1 : ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
              @ite ℝ (firstLanding halfZ ⌊x⌋ n ∈ E) (Classical.propDecidable _) (harmonicShellWeight X' n) 0 ≤
            ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
              (2 / ((2 ^ k0 : ℕ) : ℝ)) * @ite ℝ (firstLanding halfZ ⌊x⌋ n ∈ E) (Classical.propDecidable _) 1 0 :=
          Finset.sum_le_sum fun n hn => by
            split_ifs
            · rw [mul_one]; exact hwH_le n hn
            · rw [mul_zero]
        rw [← Finset.mul_sum] at h1
        have h2 : ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
              @ite ℝ (firstLanding halfZ ⌊x⌋ n ∈ E) (Classical.propDecidable _) 1 0 ≤
            ∑ n ∈ posDyadShell k0 ∪ posDyadShell (k0 + 1),
              @ite ℝ (firstLanding halfZ ⌊x⌋ n ∈ E) (Classical.propDecidable _) 1 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by split_ifs <;> norm_num)
        rw [Finset.sum_union (posDyadShell_disjoint (by omega))] at h2
        have hstep := h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
        have hp1 : ((2 ^ (k0 + 1) : ℕ) : ℝ) = 2 * ((2 ^ k0 : ℕ) : ℝ) := by rw [pow_succ']; push_cast; ring
        have hpos0 : (0 : ℝ) < ((2 ^ k0 : ℕ) : ℝ) := by positivity
        refine hstep.trans_eq ?_
        rw [hp1]; field_simp [hpos0.ne']; ring
      have heq1 := posDyadUniformProb_eq_of_ge hx_lt_k0 (by omega : k0 ≤ k0 + 1) E
      have hk0_le_klo : k0 ≤ klo (x ^ (2 : ℝ)) := by
        rw [hx2_eq]; dsimp only [klo, k0]
        rw [Nat.ceil_natCast]; omega
      have hsupp_eq := hpush_eq ⌊x⌋ (x ^ (2 : ℝ)) k0 E (hx2_eq.symm ▸ hX'64_r) hx_lt_k0 hk0_le_klo
      have hU_nn : 0 ≤ posDyadUniformProb ⌊x⌋ k0 E := by
        unfold posDyadUniformProb
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      rw [heq1] at hterm_le
      rw [hsupp_eq]
      linarith [show (0 : ℝ) ≤ 10 * (Real.log x) ^ (-(1 : ℝ)) by positivity]
    · push Not at hX'64
      have hlogx_lt : Real.log x < 3 * Real.log 2 := by
        rw [hlogx]
        have h1 : Real.log (X' : ℝ) < 6 * Real.log 2 := by
          have := Real.log_lt_log hX'_pos (by exact_mod_cast hX'64 : (X' : ℝ) < 64)
          rwa [show (64 : ℝ) = (2 : ℝ) ^ (6 : ℕ) by norm_num, Real.log_pow] at this
        linarith
      have h1_le : (1 : ℝ) ≤ 10 * (Real.log x) ^ (-(1 : ℝ)) := by
        rw [Real.rpow_neg_one, ← div_eq_mul_inv, one_le_div hlogx_pos]
        linarith [Real.log_two_lt_d9]
      have hnn : 0 ≤ pushforwardProb halfZ ⌊x⌋ (suppS (x ^ (2 : ℝ))) (wS (x ^ (2 : ℝ))) E := by
        unfold pushforwardProb
        refine Finset.sum_nonneg fun n _ => ?_
        split_ifs
        · dsimp only [wS]; split_ifs
          · refine Finset.sum_nonneg fun k _ => ?_; split_ifs <;> positivity
          · exact le_rfl
        · exact le_rfl
      linarith
  · intro v hv
    have hv_pos : 0 < v := by linarith
    have hsum0 : ∑ n ∈ suppS (v ^ ((2 : ℝ) ^ (2 : ℕ))),
        @ite ℝ (staysAbove halfZ ⌊v⌋ ⌈16 * Real.log v⌉₊ n) (Classical.propDecidable _)
          (wS (v ^ ((2 : ℝ) ^ (2 : ℕ))) n) 0 = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnot : ¬ staysAbove halfZ ⌊v⌋ ⌈16 * Real.log v⌉₊ n := by
        intro hstay
        set j := ⌈16 * Real.log v⌉₊
        have hgt := hstay j le_rfl
        have habs_le : (|n| : ℝ) ≤ v ^ (8 : ℕ) := by
          dsimp only [suppS] at hn
          split_ifs at hn with h64
          · obtain ⟨k, hk, hnk⟩ := Finset.mem_biUnion.mp hn
            obtain ⟨_, _, hkb⟩ := hk_range _ h64
            obtain ⟨hn_lo, hn_hi⟩ := Finset.mem_Ico.mp hnk
            have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (by positivity : (0 : ℤ) ≤ ((2 ^ k : ℕ) : ℤ)) hn_lo
            rw [abs_of_nonneg hn_nn]
            have h1 := (by exact_mod_cast hn_hi.le : (n : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ)).trans (hkb k hk).2
            have h2 : (v ^ ((2 : ℝ) ^ (2 : ℕ))) ^ (2 : ℕ) = v ^ (8 : ℕ) := by
              rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hv_pos.le,
                show ((2 : ℝ) ^ (2 : ℕ)) * ((2 : ℕ) : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            rwa [h2] at h1
          · simp at hn
        have h2j_gt : v ^ (8 : ℕ) < ((2 ^ j : ℕ) : ℝ) := by
          have h1 : (8 : ℝ) * Real.log v < (j : ℝ) * Real.log 2 := by
            have h16 : 16 * Real.log v ≤ (j : ℝ) := Nat.le_ceil _
            have hlnv : 0 < Real.log v := Real.log_pos (by linarith)
            nlinarith [Real.log_two_gt_d9]
          have h2 := Real.exp_lt_exp.mpr h1
          rw [show (8 : ℝ) * Real.log v = Real.log (v ^ (8 : ℕ)) by rw [Real.log_pow]; norm_num,
            Real.exp_log (pow_pos hv_pos 8),
            show (j : ℝ) * Real.log 2 = Real.log (((2 ^ j : ℕ) : ℝ)) by
              rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow],
            Real.exp_log (by positivity)] at h2
          exact h2
        have hiter := halfZ_iter_abs_le n j
        have hiter_r : (|halfZ^[j] n| : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ (|n| : ℝ) + ((2 ^ j : ℕ) : ℝ) := by
          exact_mod_cast hiter
        have hfl_ge2 : (2 : ℤ) ≤ ⌊v⌋ := Int.le_floor.mpr (by exact_mod_cast hv)
        have hlt2 : (|halfZ^[j] n| : ℝ) < 2 := by
          have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
          nlinarith
        have hlt2_z : |halfZ^[j] n| < 2 := by exact_mod_cast hlt2
        omega
      exact if_neg hnot
    rw [hsum0]; positivity
  · intro X' hX'
    dsimp only
    set x : ℝ := (X' : ℝ) ^ (1 / (2 : ℝ))
    have hX'_pos : (0 : ℝ) < (X' : ℝ) := by exact_mod_cast (by omega : 0 < X')
    have hx_pos : 0 < x := Real.rpow_pos_of_pos hX'_pos _
    have hx_sq : x ^ (2 : ℕ) = (X' : ℝ) := by
      dsimp only [x]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hX'_pos.le,
        show (1 / (2 : ℝ)) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
    have hx_ge1 : (1 : ℝ) ≤ x := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ X')) (by norm_num)
    have hsum0 : ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
        @ite ℝ (staysAbove halfZ ⌊x⌋ ⌈16 * Real.log x⌉₊ n) (Classical.propDecidable _)
          (harmonicShellWeight X' n) 0 = 0 := by
      refine Finset.sum_eq_zero fun n hn => ?_
      have hnot : ¬ staysAbove halfZ ⌊x⌋ ⌈16 * Real.log x⌉₊ n := by
        intro hstay
        set j := ⌈16 * Real.log x⌉₊
        have hgt := hstay j le_rfl
        obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
        have habs_le : (|n| : ℝ) ≤ 2 * (X' : ℝ) := by
          have hn_nn : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
          rw [abs_of_nonneg hn_nn]; exact_mod_cast h2.le
        have h2j_gt : 2 * (X' : ℝ) < ((2 ^ j : ℕ) : ℝ) := by
          have hlogx_ge : Real.log 2 / 2 ≤ Real.log x := by
            dsimp only [x]; rw [Real.log_rpow hX'_pos]
            have := Real.log_le_log (by norm_num) (by exact_mod_cast hX' : (2 : ℝ) ≤ (X' : ℝ))
            linarith
          have hlog2X : Real.log (2 * (X' : ℝ)) = Real.log 2 + 2 * Real.log x := by
            rw [Real.log_mul (by norm_num) hX'_pos.ne', ← hx_sq, Real.log_pow]; push_cast; ring
          have h1' : Real.log (2 * (X' : ℝ)) < (j : ℝ) * Real.log 2 := by
            have h16 : 16 * Real.log x ≤ (j : ℝ) := Nat.le_ceil _
            rw [hlog2X]
            nlinarith [Real.log_two_gt_d9]
          have h2' := Real.exp_lt_exp.mpr h1'
          rw [Real.exp_log (by positivity),
            show (j : ℝ) * Real.log 2 = Real.log (((2 ^ j : ℕ) : ℝ)) by
              rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow],
            Real.exp_log (by positivity)] at h2'
          exact h2'
        have hiter := halfZ_iter_abs_le n j
        have hiter_r : (|halfZ^[j] n| : ℝ) * ((2 ^ j : ℕ) : ℝ) ≤ (|n| : ℝ) + ((2 ^ j : ℕ) : ℝ) := by
          exact_mod_cast hiter
        have hfl_ge1 : (1 : ℤ) ≤ ⌊x⌋ := Int.le_floor.mpr (by exact_mod_cast hx_ge1)
        have hlt2 : (|halfZ^[j] n| : ℝ) < 2 := by
          have h2j_pos : (0 : ℝ) < ((2 ^ j : ℕ) : ℝ) := by positivity
          nlinarith
        have hlt2_z : |halfZ^[j] n| < 2 := by exact_mod_cast hlt2
        omega
      exact if_neg hnot
    rw [hsum0]; positivity

theorem thm5b_concrete_slice_to_cumulative_composition_nonvacuous :
    ∃ (σ V a : ℝ)
      (_ : 0 < σ) (_ : σ ≤ (1 : ℝ) / 1000)
      (_ : (943928 : ℝ) / 10 ^ 6 ≤ V)
      (_ : V + (4 : ℝ) / 10 ^ 9 ≤ a)
      (_ : (7 / 8 : ℝ) ≤ a) (_ : (94476 : ℝ) / 10 ^ 5 ≤ a)
      (_ : a ≤ (94995558 : ℝ) / 10 ^ 8),
      True :=
  ⟨1 / 1000, 94476 / 10 ^ 5, 94477 / 10 ^ 5,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    trivial⟩

end CollatzBarriers.Sanity

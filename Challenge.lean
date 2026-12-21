/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.Set.Card
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

/-!
# Palomar Challenge: Collatz & Ouroboros Transport, Band Transfer, and Structural Barriers (`collatz-barriers-obstructions`)

Self-contained tactic-free definitions and all 79 compared declarations of `CollatzBarriers` (63 core, 12 aux, 4 numeric — separating theorem claims from numerical checks; generated and checked by AI systems).
-/

@[expose] public section

namespace CollatzBarriers

noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))
def decDigit (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 5 | 1 => 1 | 2 => 7 | 3 => 3 | _ => 9
def decEvenChart (c : Fin 5) : Fin 5 := ⟨(3 * c.val) % 5, Nat.mod_lt _ (Nat.zero_lt_succ 4)⟩
def decOddChart (c : Fin 5) : Fin 5 := ⟨(3 * (decDigit c * c.val + 1)) % 5, Nat.mod_lt _ (Nat.zero_lt_succ 4)⟩
def barrierVec (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 10000000000
  | 1 => 8404487576
  | 2 => 9658108510
  | 3 => 9646266837
  | _ => 9458029208
def barrierCeil10 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 11040214744
  | 1 => 9278734765
  | 2 => 11448783658
  | 3 => 10447631737
  | _ => 11763781559
def barrierRNum : ℕ := 4811771190836044491
def barrierRDen : ℕ := 4829054255000000000
def decStationaryNum (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 5 | 1 => 3 | 2 => 1 | 3 => 4 | _ => 2
def decReverseKernel (u s : Fin 5) : ℚ :=
  if decEvenChart s = u ∨ decOddChart s = u then
    (decStationaryNum s : ℚ) / (2 * (decStationaryNum u : ℚ))
  else 0
def decReversePathAdmissible (n : ℕ) (u : Fin (n + 1) → Fin 5) : Prop :=
  ∀ i : Fin n, decEvenChart (u i.succ) = u i.castSucc ∨ decOddChart (u i.succ) = u i.castSucc
def fiberOf {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) (s : β) : Finset α :=
  A.filter (fun x => f x = s)
def collisionCount {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) : ℕ :=
  ∑ s ∈ A.image f, (fiberOf A f s).card ^ 2
def T3 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
def T10 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else ((n % 10) * n + 1) / 2
def spineT (t0 : ℕ) : ℕ → ℕ
  | 0 => t0
  | j + 1 => (3 * spineT t0 j) / 2
def spineS (t0 j : ℕ) : ℕ :=
  1680 * spineT t0 j + 1365
def decAffineStep (st : Fin 5 × ℕ × ℕ) (bit : Bool) (j : ℕ) : Fin 5 × ℕ × ℕ :=
  if bit then
    (decOddChart st.1, st.2.1 * decDigit st.1, decDigit st.1 * st.2.2 + 2 ^ j)
  else
    (decEvenChart st.1, st.2.1, st.2.2)
def decAffineWordAux (j : ℕ) (st : Fin 5 × ℕ × ℕ) : List Bool → Fin 5 × ℕ × ℕ
  | [] => st
  | b :: bs => decAffineWordAux (j + 1) (decAffineStep st b j) bs
def decAffineWord (s0 : Fin 5) (w : List Bool) : Fin 5 × ℕ × ℕ :=
  decAffineWordAux 0 (s0, 1, 0) w
def decLoopWordA (s : Fin 5) : List Bool :=
  match s.val with
  | 0 => [false, false, false, false, false, false, false, true, true]
  | 1 => [false, true, false, true, true, true, false, false, false]
  | 2 => [true, false, false, false, true, true, true, false, false]
  | 3 => [true, false, false, false, false, false, true, true, true]
  | _ => [false, true, false, false, false, true, true, true, false]
def decLoopWordB (s : Fin 5) : List Bool :=
  match s.val with
  | 0 => [false, false, false, false, false, false, true, true, false]
  | 1 => [false, true, true, true, false, true, false, false, false]
  | 2 => [true, false, false, true, true, false, true, false, false]
  | 3 => [true, false, false, false, false, true, true, false, true]
  | _ => [false, true, false, false, true, true, false, true, false]
def decLoopWord0 (s : Fin 5) : List Bool :=
  match s.val with
  | 0 => [false, false, false, false, false, false, false, false, false]
  | 1 => [false, true, false, false, false, true, false, false, false]
  | 2 => [true, false, false, false, false, false, true, false, false]
  | 3 => [true, false, false, false, false, false, false, false, true]
  | _ => [false, true, false, false, false, false, false, true, false]
def decLoopProd (s : Fin 5) : ℕ :=
  match s.val with
  | 0 => 15 | 1 => 225 | 2 => 525 | 3 => 225 | _ => 525
def decLoopDelta (s : Fin 5) : ℕ :=
  match s.val with
  | 0 => 320 | 1 => 100 | 2 => 200 | 3 => 800 | _ => 400
def cap24FirstV (h : Fin 25) : ℕ := max 1 ((10 - h.val) / 4)
def cap24NextH (h : Fin 25) (v : ℕ) : Fin 25 :=
  ⟨min 24 (h.val + 4 * v - 7), Nat.lt_succ_of_le (Nat.min_le_left 24 _)⟩
noncomputable def dirichletKernel (N : ℕ) (z : ℝ) : ℂ :=
  ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I)
noncomputable def fejerKernel (M : ℕ) (z : ℝ) : ℝ :=
  (1 / (M : ℝ)) *
    ‖∑ a ∈ Finset.range M, Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I)‖ ^ 2
noncomputable def finDFT (m : ℕ) (g : Fin m → ℝ) (ξ : Fin m) : ℂ :=
  ∑ x : Fin m, (g x : ℂ) *
    Complex.exp (-(2 * Real.pi * ((x.val * ξ.val : ℕ) : ℂ) / (m : ℂ) * Complex.I))
noncomputable def dyadicFejerCoeff (N : ℕ) (a : ℤ) : ℝ :=
  10 * ∑ j ∈ Finset.range (Nat.log 2 (N + 1) + 1),
    max 0 (1 - ((|a| : ℤ) : ℝ) / ((2 : ℝ) ^ j))
noncomputable def rationalShiftWeight (k : ℕ) (P : ℤ) (D T : ℕ) (R : ℝ)
    (h : Fin (2 ^ k)) : ℝ :=
  ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
    ((Finset.filter (fun n : ℤ => n % (2 : ℤ) ^ k = (h.val : ℤ))
      (Finset.Icc ⌈((P * t : ℤ) : ℝ) / (D : ℝ) - R⌉
        ⌊((P * t : ℤ) : ℝ) / (D : ℝ) + R⌋)).card : ℝ)
noncomputable def rationalShiftMajorant (k : ℕ) (P : ℤ) (D T V : ℕ)
    (h : Fin (2 ^ k)) : ℝ :=
  ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
    if (D : ℤ) ∣ v + P * t ∧ ((v + P * t) / (D : ℤ)) % (2 : ℤ) ^ k = (h.val : ℤ) then
      dyadicFejerCoeff T t * dyadicFejerCoeff V v
    else 0
inductive AFSym : Type
  | a | b | c | d | e | f | g
def afStepVal (v : ℕ) : AFSym → ℕ
  | .a => 2 * v
  | .b => 2 * v + 1
  | .e => 3 * v
  | .f => 3 * v + 1
  | .g => 3 * v + 2
  | .c => v
  | .d => v
def afDecodeBody (v : ℕ) : List AFSym → ℕ
  | [] => v
  | s :: rest => afDecodeBody (afStepVal v s) rest
def afMap (z : ℕ) : Option ℕ :=
  if z = 0 then some 0
  else if z % 2 = 0 then some (z / 2)
  else if z % 8 = 7 then some ((9 * z + 1) / 8)
  else if z % 16 = 3 then some ((z - 3) / 16)
  else none
def afIsBin : AFSym → Bool
  | .a => true
  | .b => true
  | _ => false
def afIsTern : AFSym → Bool
  | .e => true
  | .f => true
  | .g => true
  | _ => false
def afCountBin : List AFSym → ℕ
  | [] => 0
  | s :: rest => (if afIsBin s then 1 else 0) + afCountBin rest
def afCountTern : List AFSym → ℕ
  | [] => 0
  | s :: rest => (if afIsTern s then 1 else 0) + afCountTern rest
def afBinTernInversions : List AFSym → ℕ
  | [] => 0
  | s :: rest => (if afIsBin s then afCountTern rest else 0) + afBinTernInversions rest
def afCarryRules : List (List AFSym × List AFSym) :=
  [ ([.a, .e], [.e, .a]),
    ([.a, .f], [.e, .b]),
    ([.a, .g], [.f, .a]),
    ([.b, .e], [.f, .b]),
    ([.b, .f], [.g, .a]),
    ([.b, .g], [.g, .b]) ]
def afLeadRules : List (List AFSym × List AFSym) :=
  [ ([.c, .e], [.c, .b]),
    ([.c, .f], [.c, .a, .a]),
    ([.c, .g], [.c, .a, .b]) ]
def findSpineIndexAux (t0 n : ℕ) : ℕ → Option ℕ
  | 0 => if spineS t0 0 = n then some 0 else none
  | j + 1 => if spineS t0 (j + 1) = n then some (j + 1) else findSpineIndexAux t0 n j
def spineComparisonMap (t0 n : ℕ) : ℕ :=
  match findSpineIndexAux t0 n n with
  | some j => spineS t0 (j + 1)
  | none => if n % 2 = 0 then n / 2 else 1
def cap24LiftChild (k v : ℕ) (x : Fin (3 * 3 ^ k)) : Fin (3 ^ k) :=
  ⟨((2 ^ v * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩
def cap24LiftEligible (k v : ℕ) (x : Fin (3 * 3 ^ k)) : Bool :=
  (2 ^ v * x.val) % 3 == 1 && ((2 ^ v * x.val - 1) / 3) % 3 != 0
def decStepChart (s : Fin 5) (b : Bool) : Fin 5 :=
  if b then decOddChart s else decEvenChart s
def decWalkEnd (s : Fin 5) : List Bool → Fin 5
  | [] => s
  | b :: bs => decWalkEnd (decStepChart s b) bs
def decWalkEdgeCount (s u : Fin 5) (b : Bool) : List Bool → ℕ
  | [] => 0
  | b' :: bs =>
      (if s = u ∧ b' = b then 1 else 0) + decWalkEdgeCount (decStepChart s b') u b bs
def decTreeBit (s : Fin 5) : Bool :=
  if s.val = 3 then true else false
def afDynRules : List (List AFSym × List AFSym) :=
  [ ([.a, .d], [.d]),
    ([.b, .b, .b, .d], [.g, .g, .d]),
    ([.a, .a, .b, .b, .d], [.d]) ]
def afAllRules : List (List AFSym × List AFSym) :=
  afDynRules ++ afCarryRules ++ afLeadRules
def afStepBy (rules : List (List AFSym × List AFSym)) (w₁ w₂ : List AFSym) : Prop :=
  ∃ r ∈ rules, ∃ pre suf : List AFSym, w₁ = pre ++ r.1 ++ suf ∧ w₂ = pre ++ r.2 ++ suf
def afIsDigit : AFSym → Bool
  | .c => false
  | .d => false
  | _ => true
def afWellFormed (w : List AFSym) : Prop :=
  ∃ body : List AFSym, (∀ s ∈ body, afIsDigit s = true) ∧ w = .c :: body ++ [.d]
def afBinDigitsAux : ℕ → ℕ → List AFSym
  | 0, _ => []
  | fuel + 1, z =>
      if z ≤ 1 then []
      else afBinDigitsAux fuel (z / 2) ++ [if z % 2 = 0 then .a else .b]
def afBinDigits (z : ℕ) : List AFSym :=
  afBinDigitsAux z z
def afBinWord (z : ℕ) : List AFSym :=
  .c :: afBinDigits z ++ [.d]
noncomputable def firstLanding (T : ℤ → ℤ) (x : ℤ) (n : ℤ) : Option ℤ :=
  @dite (Option ℤ) (∃ j : ℕ, |T^[j] n| ≤ x) (Classical.propDecidable _)
    (fun h => some (T^[@Nat.find (fun j : ℕ => |T^[j] n| ≤ x) (Classical.decPred _) h] n))
    (fun _ => none)
noncomputable def pushforwardProb (T : ℤ → ℤ) (x : ℤ) (supp : Finset ℤ) (w : ℤ → ℝ)
    (E : Set (Option ℤ)) : ℝ :=
  ∑ n ∈ supp, @ite ℝ (firstLanding T x n ∈ E) (Classical.propDecidable _) (w n) 0
def staysAbove (T : ℤ → ℤ) (Y : ℤ) (t : ℕ) (n : ℤ) : Prop :=
  ∀ j ≤ t, Y < |T^[j] n|
noncomputable def harmonicShellWeight (X : ℕ) (n : ℤ) : ℝ :=
  (1 / (n : ℝ)) / (∑ m ∈ Finset.Ico (X : ℤ) (2 * (X : ℤ)), (1 / (m : ℝ)))
def oddPartAux : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then oddPartAux fuel (n / 2) else n
def oddPart (n : ℕ) : ℕ :=
  oddPartAux n n
def collatzOddAccel (x : ℕ) : ℕ :=
  oddPart (3 * x + 1)
noncomputable def unrestrictedOp (k : ℕ) (s : ℝ) (W : Fin (3 ^ k) → ℝ)
    (x : Fin (3 * 3 ^ k)) : ℝ :=
  ∑' j : ℕ,
    let v := j + 1
    if (2 ^ v * x.val) % 3 = 1 then
      ((3 : ℝ) / (2 : ℝ) ^ v) ^ s *
        W ⟨((2 ^ v * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩
    else 0
noncomputable def orbitMin (T : ℕ → ℕ) (n : ℕ) : ℕ :=
  @Nat.find (fun m : ℕ => ∃ k : ℕ, T^[k] n = m) (Classical.decPred _) ⟨n, 0, rfl⟩
noncomputable def decWordSurplus (s : Fin 5) : List Bool → ℝ
  | [] => 0
  | b :: bs =>
      (if b then Real.logb 2 ((decDigit s : ℝ) / 2) else -1) +
        decWordSurplus (decStepChart s b) bs
def decWordProd (s : Fin 5) : List Bool → ℕ
  | [] => 1
  | b :: bs =>
      (if b then decDigit s else 1) * decWordProd (decStepChart s b) bs
def decOddAccel (x : ℕ) : ℕ :=
  oddPart ((x % 10) * x + 1)
def T3Int (n : ℤ) : ℤ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
def T10Int (n : ℤ) : ℤ :=
  if n % 2 = 0 then n / 2 else ((n % 10) * n + 1) / 2
noncomputable def binaryTiltEnt (a j z : ℝ) : ℝ :=
  -j * Real.logb 2 z - (a - j) * Real.logb 2 (1 - z)
def T3OddCount (i n : ℕ) : ℕ :=
  ((Finset.range i).filter (fun t => T3^[t] n % 2 = 1)).card
def T10PrimeExp (p i n : ℕ) : ℕ :=
  ∑ t ∈ Finset.range i,
    let x := T10^[t] n
    if x % 2 = 1 then
      if p = 3 ∧ x % 10 = 9 then 2
      else if p = 3 ∧ x % 10 = 3 then 1
      else if p = 5 ∧ x % 10 = 5 then 1
      else if p = 7 ∧ x % 10 = 7 then 1
      else 0
    else 0

theorem affine_orbit_expansion (b : ℝ) (a c x : ℕ → ℝ) (hstep : ∀ i : ℕ, x (i + 1) = (a i / b) * x i + c i / b) (j : ℕ) : x j = x 0 * (∏ i ∈ Finset.range j, (a i / b)) + ∑ i ∈ Finset.range j, (c i / b) * (∏ k ∈ Finset.Ico (i + 1) j, (a k / b)) := by sorry
theorem geom_reverse_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (j : ℕ) : ∑ i ∈ Finset.range j, r ^ (j - 1 - i) ≤ 1 / (1 - r) := by sorry
theorem record_time_geometric_offset_bound {b C lam : ℝ} (hb : 0 < b) (hC : 0 ≤ C) (hlam : 0 < lam) (a c x : ℕ → ℝ) (hstep : ∀ i : ℕ, x (i + 1) = (a i / b) * x i + c i / b) (hc : ∀ i : ℕ, |c i| ≤ C) (j : ℕ) (hrec : ∀ i < j, |∏ k ∈ Finset.Ico (i + 1) j, (a k / b)| ≤ Real.exp (-lam * (j - 1 - i : ℕ))) : |x j - x 0 * (∏ i ∈ Finset.range j, (a i / b))| ≤ (C / b) / (1 - Real.exp (-lam)) := by sorry
theorem record_fiber_power_bracket {m n A_signed b H X : ℝ} {j : ℕ} (hb : 0 < b) (hH : 0 ≤ H) (hX : 0 < X) (hA : 0 < |A_signed|) (hn_lo : X ≤ n) (hn_hi : n ≤ 2 * X) (hm : 2 * H + 2 ≤ |m|) (hoff : |m - n * (A_signed / b ^ j)| ≤ H) : X * |A_signed| / (|m| + H) ≤ b ^ j ∧ b ^ j ≤ 2 * X * |A_signed| / (|m| - H) ∧ (2 * X * |A_signed| / (|m| - H)) / (X * |A_signed| / (|m| + H)) < 6 := by sorry
theorem record_fiber_exponent_gap_le_two {b L U : ℝ} {j1 j2 : ℕ} (hb : 2 ≤ b) (hL : 0 < L) (hj : j1 ≤ j2) (h1 : L ≤ b ^ j1) (h2 : b ^ j2 ≤ U) (hrat : U / L < 6) : j2 - j1 ≤ 2 := by sorry
theorem record_fiber_start_interval_width {m n1 n2 A_signed b H X : ℝ} {j : ℕ} (hb : 0 < b) (hH : 0 ≤ H) (hA : 0 < |A_signed|) (hm : 2 * H + 2 ≤ |m|) (hbj_hi : b ^ j ≤ 2 * X * |A_signed| / (|m| - H)) (h1 : |m - n1 * (A_signed / b ^ j)| ≤ H) (h2 : |m - n2 * (A_signed / b ^ j)| ≤ H) : |n1 - n2| ≤ 2 * H * b ^ j / |A_signed| ∧ 2 * H * b ^ j / |A_signed| ≤ 8 * H * X / |m| := by sorry
theorem passage_exponent_gt_one_bounds_minima {a K θ : ℝ} (ha : 2 ≤ a) (hK : 0 < K) (hθ : 1 < θ) (htail : 1 ≤ K * a / (a - 1) ^ θ) : (a - 1) ^ (θ - 1) ≤ 2 * K ∧ a ≤ 1 + (2 * K) ^ (1 / (θ - 1)) := by sorry
theorem binaryEntropy_strictAntiOn_half_one {p q : ℝ} (hp : 1 / 2 < p) (hpq : p < q) (hq : q < 1) : binaryEntropy q < binaryEntropy p := by sorry
theorem decimal_perron_rows_and_scaled_log_R_bounds : (∀ c : Fin 5, (1 / 2 : ℝ) * ((2 : ℝ) ^ (-(27 / 250 : ℝ)) * (barrierVec (decEvenChart c) : ℝ) + ((decDigit c : ℝ) / 2) ^ (27 / 250 : ℝ) * (barrierVec (decOddChart c) : ℝ)) / (barrierVec c : ℝ) ≤ (barrierRNum : ℝ) / (barrierRDen : ℝ)) ∧ (3 : ℝ) / 580 < -Real.logb 2 ((barrierRNum : ℝ) / (barrierRDen : ℝ)) ∧ (52334 : ℝ) / 10 ^ 7 < (102 / 100 : ℝ) * (-Real.logb 2 ((barrierRNum : ℝ) / (barrierRDen : ℝ))) := by sorry
theorem decimal_reverse_kernel_stationary : (∑ c : Fin 5, (decStationaryNum c : ℚ) / 15) = 1 ∧ (∀ u : Fin 5, (∑ s : Fin 5, ((if decEvenChart s = u then (decStationaryNum s : ℚ) else 0) + (if decOddChart s = u then (decStationaryNum s : ℚ) else 0))) / (2 * (decStationaryNum u : ℚ)) = 1) ∧ Nat.lcm 320 (Nat.lcm 100 (Nat.lcm 200 (Nat.lcm 800 400))) = 1600 := by sorry
theorem halving_buffer_preserves_height (T : ℕ → ℕ) (hstep : ∀ x : ℕ, x ≤ 2 * T x) (n k q : ℕ) (hbuf : 2 ^ q * n ≤ T^[k] n) : ∀ i ≤ q, 2 ^ (q - i) * n ≤ T^[k + i] n := by sorry
theorem sublinear_partner_height_cap (T : ℕ → ℕ) (hcap : ∀ x : ℕ, T x ≤ 5 * x) {m n : ℕ} (hmn : m < n) (H : ℕ) : ∀ j ≤ H, T^[j] m < 2 ^ (3 * H) * n := by sorry
theorem passage_exponent_gt_one_finite_attractor (T : ℕ → ℕ) (hT_pos : ∀ n : ℕ, 1 ≤ n → 1 ≤ T n) {K θ : ℝ} (hK : 0 < K) (hθ : 1 < θ) (hTail : ∀ X Y : ℕ, 1 ≤ X → 1 ≤ Y → (((@Finset.filter ℕ (fun n => Y < orbitMin T n) (Classical.decPred _) (Finset.Icc 1 X)).card : ℕ) : ℝ) ≤ K * (X : ℝ) * (Y : ℝ) ^ (-θ)) :
    let B : ℕ := ⌊1 + (2 * K) ^ ((θ - 1)⁻¹)⌋₊
    (∀ n : ℕ, 1 ≤ n → (orbitMin T n : ℝ) ≤ 1 + (2 * K) ^ ((θ - 1)⁻¹) ∧ orbitMin T n ≤ B) ∧
    (∀ n k : ℕ, 1 ≤ n → ∃ j : ℕ, k ≤ j ∧ T^[j] n ≤ B) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ j0 p : ℕ, 1 ≤ p ∧ T^[j0] n ≤ B ∧ ∀ t : ℕ, T^[j0 + p + t] n = T^[j0 + t] n) := by sorry
theorem sum_fiber_card_eq_card {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) : ∑ s ∈ A.image f, (fiberOf A f s).card = A.card := by sorry
theorem self_collision_lower_bound {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) : A.card ≤ collisionCount A f := by sorry
theorem cauchy_schwarz_two_window_bound {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) : A.card ^ 2 ≤ (A.image f).card * collisionCount A f := by sorry
theorem cauchy_schwarz_sqrt_floor {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) (hA : A.Nonempty) : Real.sqrt (A.card : ℝ) ≤ Real.sqrt (((A.image f).card : ℝ) * (A.card : ℝ)) ∧ Real.sqrt (((A.image f).card : ℝ) * (A.card : ℝ)) ≤ Real.sqrt (((A.image f).card : ℝ) * (collisionCount A f : ℝ)) := by sorry
theorem cauchy_schwarz_exponent_half_floor {c σ k S C2 N1 : ℝ} (hc : 0 < c) (hS : 1 ≤ S) (hN1 : c * (2 : ℝ) ^ (σ * k) ≤ N1) (hC2 : N1 ≤ C2) : Real.sqrt c * (2 : ℝ) ^ ((σ / 2) * k) ≤ Real.sqrt (S * C2) := by sorry
theorem holder_trivial_moment_no_improvement {s C2 M q : ℝ} (hs : 0 < s) (hC2 : 0 < C2) (hM : 0 < M) (hq : 2 < q) : (s ^ (q - 1) * (M ^ (q - 2) * C2)) ^ (1 / q) = (Real.sqrt (s * C2)) ^ (2 / q) * (s * M) ^ (1 - 2 / q) ∧ min (Real.sqrt (s * C2)) (s * M) ≤ (s ^ (q - 1) * (M ^ (q - 2) * C2)) ^ (1 / q) := by sorry
theorem holder_fiber_moment_barrier_and_counterexample {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) {s M q : ℝ} (hs : 0 < s) (hM : 0 < M) (hq : 2 < q) (hcap : ∀ z ∈ A.image f, ((fiberOf A f z).card : ℝ) ≤ M) :
    let C2 : ℝ := ∑ z ∈ A.image f, ((fiberOf A f z).card : ℝ) ^ (2 : ℕ)
    let Cq : ℝ := ∑ z ∈ A.image f, ((fiberOf A f z).card : ℝ) ^ q
    Cq ≤ M ^ (q - 2) * C2 ∧ (∀ r : β → ℝ, (∀ z ∈ A.image f, 0 ≤ r z ∧ r z ≤ 1) → (∑ z ∈ A.image f, r z) ≤ s →
      ∑ z ∈ A.image f, ((fiberOf A f z).card : ℝ) * r z ≤ (s ^ (q - 1) * Cq) ^ (1 / q)) ∧
    (A.Nonempty → (s ^ (q - 1) * (M ^ (q - 2) * C2)) ^ (1 / q) = (Real.sqrt (s * C2)) ^ (2 / q) * (s * M) ^ (1 - 2 / q) ∧
      min (Real.sqrt (s * C2)) (s * M) ≤ (s ^ (q - 1) * (M ^ (q - 2) * C2)) ^ (1 / q)) ∧
    (((8 : ℝ) ^ 2 * (8 ^ 3 + 511 * 1 ^ 3)) ^ (1 / 3 : ℝ) < 8 * 8 ∧ (8 * 8 : ℝ) < Real.sqrt (8 * (8 ^ 2 + 511 * 1 ^ 2))) := by sorry
theorem spineT_ge_two {t0 : ℕ} (ht : 2 ≤ t0) (j : ℕ) : 2 ≤ spineT t0 j := by sorry
theorem spineS_properties {t0 : ℕ} (ht : 2 ≤ t0) (j : ℕ) : 105 ∣ spineS t0 j ∧ spineS t0 j % 2 = 1 ∧ spineS t0 j % 16 = 5 ∧ spineS t0 j % 20 = 5 ∧ spineS t0 j < spineS t0 (j + 1) ∧ 6 * spineS t0 j ≤ 5 * spineS t0 (j + 1) ∧ 2 * spineS t0 (j + 1) ≤ 3 * spineS t0 j + 1 := by sorry
theorem no_odd_predecessor_mul_105 (n : ℕ) (hodd : n % 2 = 1) : ¬ (3 ∣ T3 n) ∧ ¬ (105 ∣ T3 n) ∧ ¬ (105 ∣ T10 n) := by sorry
theorem spine_original_maps_contract {t0 : ℕ} (ht : 2 ≤ t0) (j : ℕ) : T3^[2] (spineS t0 j) = (3 * spineS t0 j + 1) / 4 ∧ T3^[2] (spineS t0 j) < spineS t0 j ∧ T10^[4] (spineS t0 j) = (15 * spineS t0 j + 5) / 16 ∧ T10^[4] (spineS t0 j) < spineS t0 j := by sorry
theorem exponent_one_tail_sum_le_six {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 < Y) (s : ℕ → ℝ) (hs0 : Y < s 0) (hgrow : ∀ k : ℕ, (6 / 5 : ℝ) * s k ≤ s (k + 1)) (N : ℕ) : ∑ k ∈ Finset.range N, X / s k ≤ 6 * X / Y := by sorry
theorem finite_edit_preserves_high_minima (f g : ℕ → ℕ) (D : ℕ) (hagree : ∀ x : ℕ, D < x → f x = g x) (n Y : ℕ) (hYD : D ≤ Y) : ((∀ k : ℕ, Y < f^[k] n) → ∀ k : ℕ, f^[k] n = g^[k] n) ∧ ((∀ k : ℕ, Y < f^[k] n) ↔ (∀ k : ℕ, Y < g^[k] n)) := by sorry
theorem peak_obstruction_ratio_ne_three_twentyfifths {s a : ℕ} (hs : 1 ≤ s) (ha_lt : a < 4 ^ s) : 25 * a ≠ 3 * 15 ^ s := by sorry
theorem decimal_nine_step_nonalignment_loops : (∀ s : Fin 5, (decLoopWordA s).length = 9 ∧ (decLoopWordB s).length = 9 ∧ (decLoopWord0 s).length = 9 ∧ (decAffineWord s (decLoopWordA s)).1 = s ∧ (decAffineWord s (decLoopWordB s)).1 = s ∧ (decAffineWord s (decLoopWord0 s)).1 = s ∧ (decAffineWord s (decLoopWordA s)).2.1 = decLoopProd s ∧ (decAffineWord s (decLoopWordB s)).2.1 = decLoopProd s ∧ (decAffineWord s (decLoopWordA s)).2.1 = 15 * (decAffineWord s (decLoopWord0 s)).2.1 ∧ (decAffineWord s (decLoopWordA s)).2.2 = (decAffineWord s (decLoopWordB s)).2.2 + decLoopDelta s) ∧ Nat.lcm (decLoopDelta 0) (Nat.lcm (decLoopDelta 1) (Nat.lcm (decLoopDelta 2) (Nat.lcm (decLoopDelta 3) (decLoopDelta 4)))) = 1600 := by sorry
theorem decimal_reverse_path_mass_exact (n : ℕ) (u : Fin (n + 1) → Fin 5) : (decReversePathAdmissible n u → ((decStationaryNum (u 0) : ℚ) / 15) * (∏ i : Fin n, decReverseKernel (u i.castSucc) (u i.succ)) * (1 / (5 * ((decStationaryNum (u (Fin.last n)) : ℚ) / 15))) = 1 / (5 * (2 : ℚ) ^ n)) ∧ (¬ decReversePathAdmissible n u → ((decStationaryNum (u 0) : ℚ) / 15) * (∏ i : Fin n, decReverseKernel (u i.castSucc) (u i.succ)) * (1 / (5 * ((decStationaryNum (u (Fin.last n)) : ℚ) / 15))) = 0) := by sorry
theorem cap24_reserve_inequality_forces_zero_135_139 {s : ℝ} (hs : (135 : ℝ) / 139 ≤ s) (m : Fin 25 → ℝ) (hm_nn : ∀ h : Fin 25, 0 ≤ m h) (hm_le : ∀ h : Fin 25, m h ≤ ∑' k : ℕ, (3 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (-s * ((cap24FirstV h + k : ℕ) : ℝ)) * m (cap24NextH h (cap24FirstV h + k))) : ∀ h : Fin 25, m h = 0 := by sorry
theorem cyclic_nonneg_prefix_rotation {n : ℕ} (hn : 0 < n) (u : Fin n → ℝ) (hsum : 0 ≤ ∑ i : Fin n, u i) : ∃ r : Fin n, ∀ m : ℕ, m ≤ n → 0 ≤ ∑ j ∈ Finset.range m, u ⟨(r.val + j) % n, Nat.mod_lt _ hn⟩ := by sorry
theorem prob_dist_max_cell_ge_inv (p : ℕ) (w : Fin (2 ^ p) → ℝ) (hsum : ∑ i : Fin (2 ^ p), w i = 1) : ∃ i : Fin (2 ^ p), ((2 : ℝ) ^ p)⁻¹ ≤ w i := by sorry
theorem dyadic_fejer_dirichlet_majorant (N : ℕ) (z : ℝ) : ‖dirichletKernel N z‖ ≤ 10 * ∑ j ∈ Finset.range (Nat.log 2 (N + 1) + 1), fejerKernel (2 ^ j) z := by sorry
theorem fejer_overlap_domination {m : ℕ} (hm : 0 < m) {C : ℝ} (f W W' : Fin m → ℝ) (hf : ∀ x : Fin m, 0 ≤ f x) (hW' : ∀ h : Fin m, W' h ≤ C * W h) (hW_real : ∀ ξ : Fin m, (finDFT m W ξ).im = 0) (hW'_real : ∀ ξ : Fin m, (finDFT m W' ξ).im = 0) (hmaj : ∀ ξ : Fin m, ‖finDFT m W ξ‖ ≤ (finDFT m W' ξ).re) :
    let S : ℝ := (1 / (m : ℝ)) * ∑ ξ : Fin m, ‖finDFT m f ξ‖ ^ 2 * (finDFT m W ξ).re
    let A : ℝ := (1 / (m : ℝ)) * ∑ ξ : Fin m, ‖finDFT m f ξ‖ ^ 2 * ‖finDFT m W ξ‖
    S ≤ A ∧ A ≤ C * S := by sorry
theorem af_srs_faithful_and_s1_terminates : (∀ r ∈ afCarryRules, ∀ (v : ℕ) (rest : List AFSym), afDecodeBody v (r.1 ++ rest) = afDecodeBody v (r.2 ++ rest)) ∧ (∀ r ∈ afLeadRules, ∀ (rest : List AFSym), afDecodeBody 1 (r.1 ++ rest) = afDecodeBody 1 (r.2 ++ rest)) ∧ (∀ k : ℕ, afMap (afDecodeBody k [.a, .d]) = some (afDecodeBody k [.d]) ∧ afMap (afDecodeBody k [.b, .b, .b, .d]) = some (afDecodeBody k [.g, .g, .d]) ∧ afMap (afDecodeBody k [.a, .a, .b, .b, .d]) = some (afDecodeBody k [.d])) ∧ (∀ r ∈ afCarryRules ++ afLeadRules, ∀ pre suf : List AFSym, afCountTern (pre ++ r.2 ++ suf) < afCountTern (pre ++ r.1 ++ suf) ∨ (afCountTern (pre ++ r.2 ++ suf) = afCountTern (pre ++ r.1 ++ suf) ∧ afBinTernInversions (pre ++ r.2 ++ suf) < afBinTernInversions (pre ++ r.1 ++ suf))) := by sorry
theorem dyadic_fejer_coefficients (N : ℕ) : (∀ a : ℤ, 0 ≤ dyadicFejerCoeff N a) ∧ (∀ a : ℤ, (N : ℤ) < |a| → dyadicFejerCoeff N a = 0) ∧ (∀ a : ℤ, dyadicFejerCoeff N a ≤ 10 * ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ)) ∧ (∀ z : ℝ, ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ), (dyadicFejerCoeff N a : ℂ) * Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I) = ((10 * ∑ j ∈ Finset.range (Nat.log 2 (N + 1) + 1), fejerKernel (2 ^ j) z : ℝ) : ℂ)) := by sorry
theorem rational_shift_fejer_majorant (k : ℕ) (P : ℤ) (D T : ℕ) (hD : 0 < D) (R : ℝ) (hR : 0 ≤ R) :
    let W : Fin (2 ^ k) → ℝ := rationalShiftWeight k P D T R
    let V : ℕ := ⌊R * (D : ℝ)⌋₊
    let W' : Fin (2 ^ k) → ℝ := rationalShiftMajorant k P D T V
    let J : ℕ → ℝ := fun N => ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ)
    (∀ h : Fin (2 ^ k), 0 ≤ W' h) ∧
    (∀ h : Fin (2 ^ k), W' h ≤ 100 * J T * J V * W h) ∧
    (∀ ξ : Fin (2 ^ k), (finDFT (2 ^ k) W ξ).im = 0) ∧
    (∀ ξ : Fin (2 ^ k), (finDFT (2 ^ k) W' ξ).im = 0) ∧
    (∀ ξ : Fin (2 ^ k), ‖finDFT (2 ^ k) W ξ‖ ≤ (finDFT (2 ^ k) W' ξ).re) := by sorry
theorem rational_shift_overlap_domination (k : ℕ) (P : ℤ) (D T : ℕ) (hD : 0 < D) (R : ℝ) (hR : 0 ≤ R) (f : Fin (2 ^ k) → ℝ) (hf : ∀ x : Fin (2 ^ k), 0 ≤ f x) :
    let W : Fin (2 ^ k) → ℝ := rationalShiftWeight k P D T R
    let V : ℕ := ⌊R * (D : ℝ)⌋₊
    let J : ℕ → ℝ := fun N => ((Nat.log 2 (N + 1) + 1 : ℕ) : ℝ)
    let S : ℝ := (1 / ((2 ^ k : ℕ) : ℝ)) *
      ∑ ξ : Fin (2 ^ k), ‖finDFT (2 ^ k) f ξ‖ ^ 2 * (finDFT (2 ^ k) W ξ).re
    let A : ℝ := (1 / ((2 ^ k : ℕ) : ℝ)) *
      ∑ ξ : Fin (2 ^ k), ‖finDFT (2 ^ k) f ξ‖ ^ 2 * ‖finDFT (2 ^ k) W ξ‖
    S ≤ A ∧ A ≤ 100 * J T * J V * S := by sorry
theorem classical_prefactor_absorbed_beyond_2_pow_40 {k : ℝ} (hk : (2 : ℝ) ^ (40 : ℕ) ≤ k) : 65 + 3 * Real.logb 2 (k + 1) < 4 / 10 ^ 9 * k := by sorry
theorem scale_tower_geometric_sums {α D B : ℝ} (hα : 1 < α) (hD : 0 < D) (hB : 0 < B) (L : ℕ → ℝ) (hL : ∀ i : ℕ, α ^ ((i : ℝ) - 1) * B ≤ L i) : (∀ j : ℕ, ∑ i ∈ Finset.range j, L i ^ (-D) ≤ α ^ D * B ^ (-D) / (1 - α ^ (-D))) ∧ (∀ j : ℕ, ∑ i ∈ Finset.range (j + 1), α ^ i ≤ α / (α - 1) * α ^ j) := by sorry
theorem oscillation_step_from_defect_identity {Wz Wz' Wy Wy' W2y W2y' Ry Ry' R2y R2y' ω Δ : ℝ} (h : 3 * Wz = 2 * Wy - W2y + 2 * Ry - R2y) (h' : 3 * Wz' = 2 * Wy' - W2y' + 2 * Ry' - R2y') (hWy : |Wy - Wy'| ≤ ω) (hW2y : |W2y - W2y'| ≤ ω) (hRy : |Ry - Ry'| ≤ Δ) (hR2y : |R2y - R2y'| ≤ Δ) : Wz - Wz' ≤ ω + Δ := by sorry
theorem unrestricted_oscillation_gap {k : ℕ} {s : ℝ} (ω : ℕ → ℝ) (R : Fin (2 * 3 ^ k) → ℝ) (hR_sum : ∑ x, R x = 0) (hR_low : ∀ x, -(24 * (1 - s)) ≤ R x) (h0 : ω 0 = 1) (hk : ω k = 0) (hstep : ∀ j : ℕ, 1 ≤ j → j ≤ k → ∃ x y, ω (j - 1) ≤ ω j + (R x - R y)) : 1 ≤ 48 * (k : ℝ) * 3 ^ k * (1 - s) := by sorry
theorem least_T3_exception_shape {a : ℕ} (ha : 1 ≤ a) (hmin : ∀ n : ℕ, 1 ≤ n → n < a → ∃ j : ℕ, T3^[j] n = 1) : (∃ j : ℕ, T3^[j] a = 1) ∨ (a % 2 = 1 ∧ 7 ≤ a ∧ a % 3 ≠ 2 ∧ 3 * (4 * a + 1) + 1 = 4 * (3 * a + 1) ∧ T3^[3] (4 * a + 1) = T3 a) := by sorry
theorem inverse_stem_first_entry_bound {M a : ℕ} (ha1 : 1 ≤ a) (haM : a ≤ M) (ha2 : a % 2 = 1) (ha3 : a % 3 ≠ 0) : ∃ v b : ℕ, 1 ≤ v ∧ 3 * b + 1 = 2 ^ v * a ∧ M < b ∧ b ≤ 16 * M + 5 ∧ b % 2 = 1 ∧ b % 3 ≠ 0 := by sorry
theorem spine_dyadic_preimage_count {t0 : ℕ} (ht : 2 ≤ t0) (X : ℕ) : {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∃ e j : ℕ, n = 2 ^ e * spineS t0 j}.ncard ≤ 4 * (Nat.log 2 X + 1) ^ 2 := by sorry
theorem decimal_odd_successor_le_seven_halves {r : ℕ} (hr : r % 2 = 1) : ∃ i ∈ ({1, 2} : Finset ℕ), 2 * T10^[i] r ≤ 7 * r + 1 := by sorry
theorem sparse_spine_diagonal_jump {t0 : ℕ} (ht : 2 ≤ t0) (j : ℕ) (F : ℕ → ℕ) (hF : ∀ i : ℕ, F (spineS t0 i) = spineS t0 (i + 1)) : {n : ℕ | 1 ≤ n ∧ n ≤ spineS t0 j ∧ ∀ i : ℕ, spineS t0 j ≤ F^[i] n}.ncard = 1 ∧ {n : ℕ | 1 ≤ n ∧ n ≤ spineS t0 j ∧ ∀ i : ℕ, spineS t0 j ≤ T3^[i] n}.ncard = 0 ∧ {n : ℕ | 1 ≤ n ∧ n ≤ spineS t0 j ∧ ∀ i : ℕ, spineS t0 j ≤ T10^[i] n}.ncard = 0 := by sorry
theorem transport_landing_event_and_tower_bound : (∀ (T : ℤ → ℤ) (Y v : ℤ) (k t L : ℕ) (n : ℤ), Y ≤ v → ((L ≤ k → (∀ j ≤ k + t, Y < |T^[j] n|) → ∀ r ≤ t, Y < |T^[r] (T^[L] n)|) ∧ ((∀ i < L, v < |T^[i] n|) → (∀ r ≤ t, Y < |T^[r] (T^[L] n)|) → ∀ j ≤ t, Y < |T^[j] n|))) ∧ (∀ {α D B C_D ρ t0 E_narrow p_unif : ℝ} (_hα : 1 < α) (_hD : 0 < D) (_hB : 0 < B) (_hC : 0 ≤ C_D) (_hρ : 0 ≤ ρ) (j : ℕ) (L stepT : ℕ → ℝ) (tail : ℕ → ℝ → ℝ), (∀ i : ℕ, α ^ ((i : ℝ) - 1) * B ≤ L i) → (∀ i < j, ∀ t : ℝ, tail (i + 1) (t + stepT i) ≤ tail i t + C_D * (L i) ^ (-D)) → p_unif ≤ ρ * (tail j (t0 + ∑ i ∈ Finset.range j, stepT i) + E_narrow) → p_unif ≤ ρ * (tail 0 t0 + C_D * (α ^ D * B ^ (-D) / (1 - α ^ (-D))) + E_narrow)) := by sorry
theorem two_window_record_stopping_and_shell_sum : (∀ {X Y ε β : ℝ} (_hX : 1 / 4 ≤ X) (_hY : 1 ≤ Y) (_hε : 0 < ε) (_hβ : 1 + β ≤ ε⁻¹) (x : ℕ → ℝ) (IsRec : ℕ → Prop), IsRec 0 → (∀ j : ℕ, IsRec j → Y < x j → (j : ℝ) ≤ ε⁻¹ * Real.logb 2 (4 * X / x j) ∧ ∃ j' : ℕ, j < j' ∧ IsRec j' ∧ (j' : ℝ) ≤ (j : ℝ) + (1 + β) * Real.logb 2 (x j)) → ∃ j : ℕ, IsRec j ∧ (j : ℝ) ≤ ε⁻¹ * Real.logb 2 (4 * X) ∧ x j ≤ Y) ∧ (∀ {X Y g' F C_shell : ℝ} (_hX : 0 ≤ X) (_hY : 0 < Y) (_hg : 0 < g') (_hF : 0 ≤ F) (_hC : 0 ≤ C_shell) (ℓ0 L : ℕ), Y < (2 : ℝ) ^ (ℓ0 + 1) → ∑ ℓ ∈ Finset.Ico ℓ0 L, (F * X / (2 : ℝ) ^ ℓ) * (C_shell * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ))) ≤ (2 : ℝ) ^ g' / (1 - (2 : ℝ) ^ (-g')) * (F * C_shell * X * Y ^ (-g'))) := by sorry
theorem sparse_spine_edit_orbit_agreement {t0 : ℕ} (ht : 2 ≤ t0) (G F : ℕ → ℕ) (hG_even : ∀ m : ℕ, m % 2 = 0 → G m = m / 2) (hG_odd : ∀ m : ℕ, m % 2 = 1 → ¬ (105 ∣ G m)) (hagree : ∀ m : ℕ, (∀ j : ℕ, m ≠ spineS t0 j) → F m = G m) : (∀ n : ℕ, (∀ e j : ℕ, n ≠ 2 ^ e * spineS t0 j) → ∀ k : ℕ, F^[k] n = G^[k] n) ∧ (∀ X : ℕ, {n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∃ k : ℕ, F^[k] n ≠ G^[k] n}.ncard ≤ 4 * (Nat.log 2 X + 1) ^ 2) := by sorry
theorem comparison_map_escaping_tail_le_six {t0 : ℕ} (ht : 2 ≤ t0) (X Y : ℕ) (hY : 1 ≤ Y) : (∀ j : ℕ, spineComparisonMap t0 (spineS t0 j) = spineS t0 (j + 1)) ∧ (∀ n : ℕ, (∀ k : ℕ, Y < (spineComparisonMap t0)^[k] n) → ∃ e j : ℕ, n = 2 ^ e * spineS t0 j ∧ Y < spineS t0 j) ∧ (({n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ k : ℕ, Y < (spineComparisonMap t0)^[k] n}.ncard : ℝ) ≤ 6 * (X : ℝ) / (Y : ℝ)) := by sorry
theorem cap24_shared_lift_projection_forces_zero_135_139 {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : (135 : ℝ) / 139 ≤ s) (W : Fin 25 → Fin (3 ^ k) → ℝ) (hW_nn : ∀ (h : Fin 25) (r : Fin (3 ^ k)), 0 ≤ W h r) (hW_le : ∀ (h : Fin 25) (x : Fin (3 * 3 ^ k)), x.val % 3 ≠ 0 → W h ⟨x.val % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ ≤ ∑' j : ℕ,
          let v := cap24FirstV h + j
          if cap24LiftEligible k v x then (3 : ℝ) ^ s * (2 : ℝ) ^ (-s * (v : ℝ)) * W (cap24NextH h v) (cap24LiftChild k v x) else 0) :
    (let m : Fin 25 → ℝ := fun h =>
       ∑ r : Fin (3 ^ k), if r.val % 3 = 0 then 0 else W h r
     ∀ h : Fin 25, m h ≤ ∑' j : ℕ, (3 : ℝ) ^ (s - 1) * (2 : ℝ) ^ (-s * ((cap24FirstV h + j : ℕ) : ℝ)) * m (cap24NextH h (cap24FirstV h + j))) ∧
    (∀ (h : Fin 25) (r : Fin (3 ^ k)), r.val % 3 ≠ 0 → W h r = 0) := by sorry
theorem decimal_eulerian_walk_count_lower_bound : (∀ (n k : ℕ) (hn : 0 < n) (u : Bool → ℝ), 0 ≤ (k : ℝ) * u true + ((n - k : ℕ) : ℝ) * u false → Nat.choose n k ≤ n * {w : Fin n → Bool | (Finset.univ.filter (fun i => w i = true)).card = k ∧ ∀ m ≤ n, 0 ≤ ∑ j ∈ Finset.range m, u (w ⟨j % n, Nat.mod_lt _ hn⟩)}.ncard) ∧ (∀ (e0 e1 : Fin 5 → ℕ), (∀ u : Fin 5, e0 u + e1 u = ∑ s : Fin 5, ((if decEvenChart s = u then e0 s else 0) + (if decOddChart s = u then e1 s else 0))) → (∀ s : Fin 5, s ≠ 0 → if decTreeBit s then 1 ≤ e1 s else 1 ≤ e0 s) → Nat.choose (e0 0 + e1 0) (e0 0) * (∏ s ∈ Finset.univ.erase (0 : Fin 5), Nat.choose (e0 s + e1 s - 1) (if decTreeBit s then e0 s else e1 s)) ≤ {w : List Bool | w.length = ∑ s : Fin 5, (e0 s + e1 s) ∧ decWalkEnd 0 w = 0 ∧ ∀ u : Fin 5, decWalkEdgeCount 0 u false w = e0 u ∧ decWalkEdgeCount 0 u true w = e1 u}.ncard) := by sorry
theorem af_simulation_normalization_and_termination : (∀ body : List AFSym, (∀ s ∈ body, afIsDigit s = true) → 1 ≤ afDecodeBody 1 body ∧ Relation.ReflTransGen (afStepBy (afCarryRules ++ afLeadRules)) (.c :: body ++ [.d]) (afBinWord (afDecodeBody 1 body))) ∧ (∀ z : ℕ, 1 ≤ z → ((∃ w' : List AFSym, afStepBy afAllRules (afBinWord z) w') ↔ (z % 2 = 0 ∨ (z % 8 = 7 ∧ 15 ≤ z) ∨ (z % 16 = 3 ∧ 19 ≤ z))) ∧ (∀ w1 w2 : List AFSym, afStepBy afAllRules (afBinWord z) w1 → afStepBy afAllRules (afBinWord z) w2 → w1 = w2) ∧ ((z % 2 = 0 ∨ (z % 8 = 7 ∧ 15 ≤ z) ∨ (z % 16 = 3 ∧ 19 ≤ z)) → ∃ z' : ℕ, 1 ≤ z' ∧ afMap z = some z' ∧ Relation.TransGen (afStepBy afAllRules) (afBinWord z) (afBinWord z'))) ∧ (∀ z : ℕ, 1 ≤ z →
      let n := 5 * z + 1
      (z % 2 = 0 → T10 n = 5 * (z / 2) + 1) ∧ (z % 8 = 7 → T10 n % 5 ≠ 0 ∧ T10^[2] n % 5 ≠ 0 ∧ T10^[3] n = 5 * ((9 * z + 1) / 8) + 1) ∧
      (z % 16 = 3 → T10 n % 5 ≠ 0 ∧ T10^[2] n % 5 ≠ 0 ∧ T10^[3] n % 5 ≠ 0 ∧ T10^[4] n = 5 * ((z - 3) / 16) + 1) ∧
      (z % 2 = 1 ∧ z % 8 ≠ 7 ∧ z % 16 ≠ 3 → ∃ k ∈ ({2, 4} : Finset ℕ), T10^[k] n % 5 = 0)) ∧
    (((∃ W : ℕ → List AFSym, afWellFormed (W 0) ∧ ∀ i : ℕ, afStepBy afAllRules (W i) (W (i + 1))) ↔
        (∃ z : ℕ → ℕ, (∀ i : ℕ, 1 ≤ z i) ∧ ∀ i : ℕ, afMap (z i) = some (z (i + 1)))) ∧
     ((∃ z : ℕ → ℕ, (∀ i : ℕ, 1 ≤ z i) ∧ ∀ i : ℕ, afMap (z i) = some (z (i + 1))) ↔
        (∃ n : ℕ, 1 ≤ n ∧ ∀ k : ℕ, T10^[k] n ≠ 1 ∧ ¬ (T10^[k] n % 5 = 0 ∧ T10^[k] n % 2 = 1)))) ∧
    ((¬ ∃ W : ℕ → List AFSym, afWellFormed (W 0) ∧ ∀ i : ℕ, afStepBy afAllRules (W i) (W (i + 1))) ↔
      (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, T10^[k] n = 1 ∨ (T10^[k] n % 5 = 0 ∧ T10^[k] n % 2 = 1))) := by sorry
theorem signed_shell_exceptional_count_and_record_stopping : (∀ (b L ℓ : ℕ) (_hb : 2 ≤ b) (_hL : 1 ≤ L) (_hbL : b ∣ L) (Exc : ℤ → Prop) (U_ell : Fin (L * b ^ ℓ) → ℝ) {t σ C_M : ℝ}, 0 < t → 0 ≤ C_M → (∀ m1 m2 : ℤ, m1 % ((L * b ^ ℓ : ℕ) : ℤ) = m2 % ((L * b ^ ℓ : ℕ) : ℤ) → (Exc m1 ↔ Exc m2)) → (∀ r : Fin (L * b ^ ℓ), Exc (r.val : ℤ) → 1 ≤ Real.exp (t * U_ell r)) → ((1 : ℝ) / ((L * b ^ ℓ : ℕ) : ℝ)) * ∑ r : Fin (L * b ^ ℓ), Real.exp (t * U_ell r) ≤ C_M * (b : ℝ) ^ (-σ * (ℓ : ℝ)) →
      let Z : ℕ := b ^ ℓ
      let Shell : Finset ℤ := Finset.Ico (Z : ℤ) ((b * Z : ℕ) : ℤ) ∪ Finset.Ioc (-((b * Z : ℕ) : ℤ)) (-(Z : ℤ))
      (((@Finset.filter ℤ Exc (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤ 2 * (L : ℝ) * C_M * ((Z : ℕ) : ℝ) ^ (1 - σ)) ∧
    (∀ (b : ℕ) (_hb : 2 ≤ b) {X Y lam : ℝ}, (1 / 4 : ℝ) ≤ X → 1 ≤ Y → 0 < lam → lam < Real.log (b : ℝ) →
      ∀ (orb : ℕ → ℤ) (IsRec : ℕ → Prop), IsRec 0 →
        (∀ j : ℕ, IsRec j → Y < (|orb j| : ℝ) → (j : ℝ) ≤ lam⁻¹ * Real.log (4 * X / (|orb j| : ℝ)) ∧
          ∃ j' : ℕ, j < j' ∧ IsRec j' ∧ (j' : ℝ) ≤ (j : ℝ) + Real.logb (b : ℝ) (|orb j| : ℝ)) →
        ∃ j : ℕ, IsRec j ∧ j ≤ ⌊lam⁻¹ * Real.log (4 * X)⌋₊ ∧ (|orb j| : ℝ) ≤ Y) := by sorry
theorem conditional_scale_tower_transfer (T : ℤ → ℤ) {Y : ℤ} (hY : 1 ≤ Y) {α D C_step C_TV C_late C_H C_fin C_base c_late δ η : ℝ} (hα : 1 < α) (hD : 0 < D) (hC_step : 0 < C_step) (hC_TV : 0 ≤ C_TV) (hC_late : 0 ≤ C_late) (hC_H : 1 ≤ C_H) (hC_fin : 0 ≤ C_fin) (hC_base : 0 ≤ C_base) (hc_late : 0 < c_late) (hδ : 0 < δ) (hη : 0 < η) (hδD : δ ≤ η * D) (hYZ : (Y : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α)) (suppS : ℝ → Finset ℤ) (wS : ℝ → ℤ → ℝ) (hwS_nn : ∀ (z : ℝ) (n : ℤ), 0 ≤ wS z n) (hTV : ∀ v : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) ≤ v → ∀ E : Set (Option ℤ), pushforwardProb T ⌊v⌋ (suppS (v ^ (α ^ (2 : ℕ)))) (wS (v ^ (α ^ (2 : ℕ)))) E ≤ pushforwardProb T ⌊v⌋ (suppS (v ^ α)) (wS (v ^ α)) E + C_TV * (Real.log v) ^ (-D)) (hNarrow : ∀ X' : ℕ, Real.exp ((Y : ℝ) ^ η) < (X' : ℝ) → ∀ E : Set (Option ℤ),
        let x : ℝ := (X' : ℝ) ^ (1 / α)
        pushforwardProb T ⌊x⌋ (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) (harmonicShellWeight X') E ≤
          C_H * pushforwardProb T ⌊x⌋ (suppS (x ^ α)) (wS (x ^ α)) E + C_TV * (Real.log x) ^ (-D))
    (hLateS : ∀ v : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) ≤ v → ∑ n ∈ suppS (v ^ (α ^ (2 : ℕ))),
        @ite ℝ (staysAbove T ⌊v⌋ ⌈C_step * Real.log v⌉₊ n) (Classical.propDecidable _) (wS (v ^ (α ^ (2 : ℕ))) n) 0 ≤ C_late * v ^ (-c_late))
    (hLateH : ∀ X' : ℕ, Real.exp ((Y : ℝ) ^ η) < (X' : ℝ) →
      let x : ℝ := (X' : ℝ) ^ (1 / α)
      ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), @ite ℝ (staysAbove T ⌊x⌋ ⌈C_step * Real.log x⌉₊ n) (Classical.propDecidable _)
          (harmonicShellWeight X' n) 0 ≤ C_late * x ^ (-c_late))
    (hFinShell : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ Real.exp ((Y : ℝ) ^ η) →
      (((@Finset.filter ℤ (staysAbove T Y ⌈C_fin * Real.log (2 * (X' : ℝ))⌉₊) (Classical.decPred _)
          (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤ C_base * (X' : ℝ) * (Y : ℝ) ^ (-δ))
    (hBaseS : ∀ u : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) < u → u ≤ Real.exp ((Y : ℝ) ^ η) → ∑ n ∈ suppS (u ^ α),
        @ite ℝ (staysAbove T Y ⌈C_fin * Real.log (2 * u)⌉₊ n) (Classical.propDecidable _) (wS (u ^ α) n) 0 ≤ C_base * (Y : ℝ) ^ (-δ)) :
    let m_late : ℕ := ⌈δ / η⌉₊
    let K_late : ℝ := (m_late.factorial : ℝ) * (α / c_late) ^ m_late
    let C_dead : ℝ := C_fin + (Real.log 2)⁻¹ + (C_step + α) / (α - 1)
    let K_shell : ℝ := max C_base
      (2 * (C_H * (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - Real.exp (-(c_late * (α - 1) / α)))) + C_TV * α ^ D + C_late * K_late))
    (∀ X' : ℕ, 1 ≤ X' → (((@Finset.filter ℤ (staysAbove T Y ⌈C_dead * Real.log (2 * (X' : ℝ))⌉₊) (Classical.decPred _)
          (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤ K_shell * (X' : ℝ) * (Y : ℝ) ^ (-δ)) ∧
    (∀ X : ℕ, 1 ≤ X → (((@Finset.filter ℤ (staysAbove T Y ⌈C_dead * Real.log (2 * (X : ℝ))⌉₊) (Classical.decPred _)
          (Finset.Icc (1 : ℤ) (X : ℤ))).card : ℕ) : ℝ) ≤ 2 * K_shell * (X : ℝ) * (Y : ℝ) ^ (-δ)) := by sorry
theorem decimal_polylog_window_and_prime_fiber_reduction : (∀ {μ lam C_A logN ℓ U_min U_ell : ℝ}, 0 < ℓ → 0 ≤ logN → U_min ≤ U_ell → |U_ell - (μ + lam) * ℓ| ≤ C_A * Real.sqrt (ℓ * logN) → C_A * Real.sqrt (logN / ℓ) ≤ -(μ + lam) / 2 → U_min ≤ ((μ + lam) / 2) * ℓ) ∧ (∀ {c0 : ℝ} (_hc0 : 0 < c0) (_hc1 : c0 < 1) (L : ℕ → ℝ) (s : ℕ), (∀ r : ℕ, 0 ≤ L r) → (∀ r < s, L (r + 1) ≤ (1 - c0) * L r) → ∑ r ∈ Finset.range s, Real.sqrt (L r) ≤ Real.sqrt (L 0) / (1 - Real.sqrt (1 - c0))) ∧ (∀ (c3 c5 c7 W : ℕ), {A : ℕ | ∃ u3 u5 u7 : ℕ, c3 ≤ u3 + W ∧ u3 ≤ c3 + W ∧ c5 ≤ u5 + W ∧ u5 ≤ c5 + W ∧ c7 ≤ u7 + W ∧ u7 ≤ c7 + W ∧ A = 3 ^ u3 * 5 ^ u5 * 7 ^ u7}.ncard ≤ (2 * W + 1) ^ 3) := by sorry
theorem two_window_A12_concrete_record_step (T : ℤ → ℤ) (D : ℕ → ℤ → ℝ) (hD_pos : ∀ t m, 0 < D t m) (hD0 : ∀ m, D 0 m = 1) (hD_cocycle : ∀ j i n, D (j + i) n = D j n * D i (T^[j] n)) {ε β : ℝ} (hε : 0 < ε) (hβ : 0 ≤ β) (n : ℤ) (j k : ℕ) (hj_rec : ∀ t < j, Real.logb 2 (D j n) - (1 - ε) * (j : ℝ) < Real.logb 2 (D t n) - (1 - ε) * (t : ℝ)) :
    let U : ℕ → ℝ := fun t => Real.logb 2 (D t n) - (1 - ε) * (t : ℝ)
    let L : ℕ := k + ⌊β * (k : ℝ)⌋₊
    let m : ℤ := T^[j] n
    ((∃ j' : ℕ, j < j' ∧ j' ≤ j + L ∧ ∀ t < j', U j' < U t) ↔ ¬ ∀ i ≤ L, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ D i m) ∧
    (∀ X' : ℕ, 1 ≤ X' → (2 : ℝ) ^ (k : ℝ) ≤ (|m| : ℝ) → (|m| : ℝ) ≤ 4 * (X' : ℝ) * (2 : ℝ) ^ (-(j : ℝ)) * D j n →
      (j : ℝ) ≤ ε⁻¹ * Real.logb 2 (4 * (X' : ℝ) / (|m| : ℝ)) ∧
      ((¬ ∀ i ≤ L, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ D i m) →
        ∃ j' : ℕ, j < j' ∧ (∀ t < j', U j' < U t) ∧ (j' : ℝ) ≤ (j : ℝ) + (1 + β) * Real.logb 2 (|m| : ℝ))) := by sorry
theorem two_window_conditional_shell_transfer (T : ℤ → ℤ) {Y : ℤ} (hY : 1 ≤ Y) {ε β g' h r η α D C_step C_TV C_late C_H F0 C1 C_w c_late : ℝ} (hε : 0 < ε) (hβ : 1 + β ≤ ε⁻¹) (hg' : 0 < g') (hh : 0 < h) (hr : 0 ≤ r) (hη : 0 < η) (hα : 1 < α) (hD : 0 < D) (hC_step : 0 < C_step) (hC_TV : 0 ≤ C_TV) (hC_late : 0 ≤ C_late) (hC_H : 1 ≤ C_H) (hF0 : 0 ≤ F0) (hC1 : 0 ≤ C1) (hC_w : 0 ≤ C_w) (hc_late : 0 < c_late) (hh_gap : h + r * η ≤ g') (hhD : h ≤ η * D) (hYZ : (Y : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α)) (k0 : ℕ) (A12 : ℕ → Finset ℤ) (hA12_sub : ∀ ℓ : ℕ, A12 ℓ ⊆ Finset.Ico ((2 ^ ℓ : ℕ) : ℤ) (2 * ((2 ^ ℓ : ℕ) : ℤ))) (hA12_shell : ∀ ℓ : ℕ, k0 ≤ ℓ → ((A12 ℓ).card : ℝ) ≤ C1 * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ))) (IsRec : ℤ → ℕ → Prop) (Lmax : ℕ → ℕ) (hRec0 : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (α ^ (2 : ℕ)) → ∀ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), IsRec n 0) (hRec_step : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (α ^ (2 : ℕ)) → ∀ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), ∀ j : ℕ, IsRec n j → (Y : ℝ) < (|T^[j] n| : ℝ) → (∀ ℓ < Lmax X', T^[j] n ∉ A12 ℓ) → (j : ℝ) ≤ ε⁻¹ * Real.logb 2 (4 * (X' : ℝ) / (|T^[j] n| : ℝ)) ∧ ∃ j' : ℕ, j < j' ∧ IsRec n j' ∧ (j' : ℝ) ≤ (j : ℝ) + (1 + β) * Real.logb 2 (|T^[j] n| : ℝ)) (hFiber : ∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (α ^ (2 : ℕ)) → ∀ ℓ < Lmax X', ∀ m ∈ A12 ℓ, (((@Finset.filter ℤ (fun n => ∃ j : ℕ, IsRec n j ∧ T^[j] n = m) (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤ F0 * (1 + Real.log (X' : ℝ)) ^ r * (X' : ℝ) / (2 : ℝ) ^ ℓ) (suppS : ℝ → Finset ℤ) (wS : ℝ → ℤ → ℝ) (hwS_nn : ∀ (z : ℝ) (n : ℤ), 0 ≤ wS z n) (hSuppS_range : ∀ u : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) < u → u ≤ Real.exp ((Y : ℝ) ^ η) → ∀ n ∈ suppS (u ^ α), u ^ α ≤ (n : ℝ) ∧ (n : ℝ) ≤ u ^ (α ^ (2 : ℕ))) (hwS_bound : ∀ u : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) < u → u ≤ Real.exp ((Y : ℝ) ^ η) → ∀ n ∈ suppS (u ^ α), wS (u ^ α) n ≤ C_w / ((n : ℝ) * Real.log u)) (hTV : ∀ v : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) ≤ v → ∀ E : Set (Option ℤ), pushforwardProb T ⌊v⌋ (suppS (v ^ (α ^ (2 : ℕ)))) (wS (v ^ (α ^ (2 : ℕ)))) E ≤ pushforwardProb T ⌊v⌋ (suppS (v ^ α)) (wS (v ^ α)) E + C_TV * (Real.log v) ^ (-D)) (hNarrow : ∀ X' : ℕ, Real.exp ((Y : ℝ) ^ η) < (X' : ℝ) → ∀ E : Set (Option ℤ),
        let x : ℝ := (X' : ℝ) ^ (1 / α)
        pushforwardProb T ⌊x⌋ (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) (harmonicShellWeight X') E ≤
          C_H * pushforwardProb T ⌊x⌋ (suppS (x ^ α)) (wS (x ^ α)) E + C_TV * (Real.log x) ^ (-D))
    (hLateS : ∀ v : ℝ, (Real.exp ((Y : ℝ) ^ η)) ^ (1 / α) ≤ v → ∑ n ∈ suppS (v ^ (α ^ (2 : ℕ))),
        @ite ℝ (staysAbove T ⌊v⌋ ⌈C_step * Real.log v⌉₊ n) (Classical.propDecidable _) (wS (v ^ (α ^ (2 : ℕ))) n) 0 ≤ C_late * v ^ (-c_late))
    (hLateH : ∀ X' : ℕ, Real.exp ((Y : ℝ) ^ η) < (X' : ℝ) →
      let x : ℝ := (X' : ℝ) ^ (1 / α)
      ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), @ite ℝ (staysAbove T ⌊x⌋ ⌈C_step * Real.log x⌉₊ n) (Classical.propDecidable _)
          (harmonicShellWeight X' n) 0 ≤ C_late * x ^ (-c_late)) :
    let C_shell : ℝ := max C1 ((2 : ℝ) ^ (g' * (k0 : ℝ)))
    let C_base0 : ℝ := ((2 : ℝ) ^ g' / (1 - (2 : ℝ) ^ (-g'))) * (F0 * (1 + α ^ (2 : ℕ)) ^ r) * C_shell
    let C_base : ℝ := max 1 (C_w * ((α ^ (2 : ℕ) - α) / Real.log 2 + 2 * α)) * C_base0
    let m_late : ℕ := ⌈h / η⌉₊
    let K_late : ℝ := (m_late.factorial : ℝ) * (α / c_late) ^ m_late
    let C_h : ℝ := max 2 (α ^ (2 : ℕ)) * ε⁻¹ / Real.log 2 + (Real.log 2)⁻¹ + (C_step + α) / (α - 1)
    let K_shell : ℝ := max C_base
      (2 * (C_H * (C_base + C_TV * (α ^ D / (1 - α ^ (-D))) + C_late * K_late / (1 - Real.exp (-(c_late * (α - 1) / α)))) + C_TV * α ^ D + C_late * K_late))
    (∀ ℓ : ℕ, ((A12 ℓ).card : ℝ) ≤ C_shell * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ))) ∧
    (∀ X' : ℕ, 1 ≤ X' → (X' : ℝ) ≤ (Real.exp ((Y : ℝ) ^ η)) ^ (α ^ (2 : ℕ)) → (((@Finset.filter ℤ (staysAbove T Y ⌊ε⁻¹ * Real.logb 2 (4 * (X' : ℝ))⌋₊)
          (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤ ((2 : ℝ) ^ g' / (1 - (2 : ℝ) ^ (-g'))) *
          (F0 * (1 + Real.log (X' : ℝ)) ^ r * C_shell * (X' : ℝ) * (Y : ℝ) ^ (-g'))) ∧
    (∀ X : ℕ, 1 ≤ X → (((@Finset.filter ℤ (staysAbove T Y ⌈C_h * Real.log (2 * (X : ℝ))⌉₊)
          (Classical.decPred _) (Finset.Icc (1 : ℤ) (X : ℤ))).card : ℕ) : ℝ) ≤ 2 * K_shell * (X : ℝ) * (Y : ℝ) ^ (-h)) := by sorry
theorem cap24_tree_count_from_row_inequalities {k V : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) (W : Fin 25 → Fin (3 ^ k) → ℝ) {w0 S m_star : ℝ} (hw0 : 0 < w0) (hS : 0 < S) (hm_nn : 0 ≤ m_star) (hW_bounds : ∀ (h : Fin 25) (r : Fin (3 ^ k)), 0 ≤ W h r ∧ W h r ≤ S) (hW_h0 : ∀ r : Fin (3 ^ k), r.val % 3 ≠ 0 → w0 ≤ W (0 : Fin 25) r) (hW_row : ∀ (h : Fin 25) (x : ℕ), x % 2 = 1 → x % 3 ≠ 0 → W h ⟨x % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ + m_star ≤ ∑ v ∈ Finset.Icc (cap24FirstV h) V, if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then ((2 : ℝ) ^ v / 3) ^ (-s) * W (cap24NextH h v) ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ else 0) : (∀ (b : ℕ) (X : ℝ), 11 ≤ b → b % 2 = 1 → b % 3 ≠ 0 → (b : ℝ) ≤ X → ∃ T : Finset ℕ, (∀ n ∈ T, 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧ ∃ d : ℕ, collatzOddAccel^[d] n = b ∧ ∀ i < d, b < collatzOddAccel^[i] n) ∧ ((1 - (2 : ℝ) ^ (-(6 * s))) / (1 + (2 : ℝ) ^ (-(2 * s)))) * (w0 / S) * (X / (b : ℝ)) ^ s ≤ (T.card : ℝ) ∧ ((7 / 8 : ℝ) ≤ s → (13 * w0 / (18 * S)) * (X / (b : ℝ)) ^ s ≤ (T.card : ℝ))) ∧ (V ≤ 42 → m_star ≤ S →
      let eps : ℝ := m_star / (42 * S)
      ∀ (h : Fin 25) (x : ℕ), x % 2 = 1 → x % 3 ≠ 0 → W h ⟨x % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ ≤
          ∑ v ∈ Finset.Icc (cap24FirstV h) V, if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then ((2 : ℝ) ^ v / 3) ^ (-(s + eps)) *
                W (cap24NextH h v) ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ else 0) := by sorry
theorem classical_reserve_first_entry_and_dyadic_moment_iff {k V : ℕ} (hk : 1 ≤ k) (hV : V ≤ 42) {s : ℝ} (hs : 0 < s) (W : Fin 25 → Fin (3 ^ k) → ℝ) {w0 S m_star : ℝ} (hw0 : 0 < w0) (hS : 0 < S) (hm_pos : 0 < m_star) (hm_le : m_star ≤ S) (hW_bounds : ∀ (h : Fin 25) (r : Fin (3 ^ k)), 0 ≤ W h r ∧ W h r ≤ S) (hW_h0 : ∀ r : Fin (3 ^ k), r.val % 3 ≠ 0 → w0 ≤ W (0 : Fin 25) r) (hW_row : ∀ (h : Fin 25) (x : ℕ), x % 2 = 1 → x % 3 ≠ 0 → W h ⟨x % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ + m_star ≤ ∑ v ∈ Finset.Icc (cap24FirstV h) V, if (2 ^ v * x) % 3 = 1 ∧ ((2 ^ v * x - 1) / 3) % 3 ≠ 0 then ((2 : ℝ) ^ v / 3) ^ (-s) * W (cap24NextH h v) ⟨((2 ^ v * x - 1) / 3) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ else 0) : (∀ (M a : ℕ) (X : ℝ), 10 ≤ M → 1 ≤ a → a ≤ M → a % 2 = 1 → a % 3 ≠ 0 → ((16 * M + 5 : ℕ) : ℝ) ≤ X → ∃ T : Finset ℕ, (∀ n ∈ T, 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧ n % 3 ≠ 0 ∧ ∃ d : ℕ, 1 ≤ d ∧ collatzOddAccel^[d] n = a ∧ ∀ i < d, M < collatzOddAccel^[i] n) ∧ ((1 - (2 : ℝ) ^ (-(6 * s))) / (1 + (2 : ℝ) ^ (-(2 * s)))) * (w0 / S) * (X / ((16 * M + 5 : ℕ) : ℝ)) ^ s ≤ (T.card : ℝ) ∧ ((7 / 8 : ℝ) ≤ s → (13 * w0 / (18 * S)) * (X / ((16 * M + 5 : ℕ) : ℝ)) ^ s ≤ (T.card : ℝ))) ∧ ((∀ n : ℕ, 1 ≤ n → ∃ t : ℕ, T3^[t] n = 1) ↔ ∃ C : ℝ, ∀ X0 : ℕ, ∃ X : ℕ, X0 ≤ X ∧ 1 ≤ X ∧ (X : ℝ) ^ (-s) * ∑ n ∈ Finset.Ioc (X / 2) X, (((orbitMin T3 n - 1 : ℕ) : ℝ)) ^ s ≤ C) := by sorry
theorem unrestricted_operator_ceiling {k : ℕ} (hk : 1 ≤ k) {s : ℝ} (hs : 0 < s) (W : Fin (3 ^ k) → ℝ) (hW_pos : ∀ r : Fin (3 ^ k), r.val % 3 ≠ 0 → 0 < W r) (hW_zero : ∀ r : Fin (3 ^ k), r.val % 3 = 0 → W r = 0) (hW_le : ∀ x : Fin (3 * 3 ^ k), x.val % 3 ≠ 0 → W ⟨x.val % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩ ≤ unrestrictedOp k s W x) : s ≤ 1 - 1 / (48 * (k : ℝ) * (3 : ℝ) ^ k) := by sorry
theorem decimal_escape_first_moment_ge_93_80 {n0 : ℕ} (hn0 : 1 ≤ n0) : (∃ M : ℕ, ∀ K : ℕ, ∃ k ≥ K, T10^[k] n0 ≤ M) ∨ (∀ (B : ℕ) (ε : ℝ), 0 < ε → ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X → (93 / 80 - ε) * (X : ℝ) ≤ ∑ n ∈ Finset.Icc 1 X, ((orbitMin T10 n - B : ℕ) : ℝ)) := by sorry
theorem decimal_reserve_finite_attractor_iff {s c0 : ℝ} (hs : 0 < s) (hc0 : 0 < c0) (hDecTree : ∀ (M a : ℕ) (X : ℝ), 8 ≤ M → 1 ≤ a → a ≤ M → a % 2 = 1 → a % 5 ≠ 0 → (288 * (M : ℝ)) ≤ X → ∃ T : Finset ℕ, (∀ n ∈ T, 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧ ∃ t : ℕ, T10^[t] n = a ∧ ∀ i < t, a ≤ T10^[i] n) ∧ c0 * (X / (M : ℝ)) ^ s ≤ (T.card : ℝ)) : (∀ (n0 : ℕ), 1 ≤ n0 → (∀ M : ℕ, ∃ K : ℕ, ∀ k ≥ K, M < T10^[k] n0) → ∀ (B : ℕ) (C : ℝ), ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X → C < (X : ℝ) ^ (-s) * ∑ n ∈ Finset.Icc 1 X, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s) ∧ ((∀ M : ℕ, ∃ (c p : ℕ), M < c ∧ orbitMin T10 c = c ∧ 1 ≤ p ∧ T10^[p] c = c) → ∀ (B : ℕ) (C : ℝ), ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X → C < (X : ℝ) ^ (-s) * ∑ n ∈ Finset.Icc 1 X, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s) ∧ ((∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → orbitMin T10 n ≤ B) ↔ ∃ (B : ℕ) (C : ℝ), ∀ X0 : ℕ, ∃ X : ℕ, X0 ≤ X ∧ 1 ≤ X ∧ (X : ℝ) ^ (-s) * ∑ n ∈ Finset.Icc 1 X, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s ≤ C) := by sorry
theorem failed_stage_division_budget : (∀ {δ d C : ℝ} {A : ℕ}, 0 < δ → 0 < C → (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ w : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊) → ℝ, (∑ i : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊), w i = 1) ∧ ∀ i : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊), w i ≤ C * (k : ℝ) ^ A * (2 : ℝ) ^ (-d * (⌊δ * (k : ℝ)⌋₊ : ℝ))) → d ≤ 1) ∧ (∀ {δ η d C : ℝ} {A : ℕ}, 0 < δ → 0 ≤ η → 0 < C → (∀ K : ℕ, ∃ k : ℕ, K ≤ k ∧ ∃ w wE : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊) → ℝ, (∑ i : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊), wE i = 1) ∧ (∀ i : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊), w i ≤ C * (k : ℝ) ^ A * (2 : ℝ) ^ (-d * (⌊δ * (k : ℝ)⌋₊ : ℝ))) ∧ (∀ i : Fin (2 ^ ⌊δ * (k : ℝ)⌋₊), wE i ≤ w i / (2 : ℝ) ^ (-η * (k : ℝ)))) → d - η / δ ≤ 1) ∧ (∀ (H d δ η h q : ℝ), 0 < δ → (1 - H + ((d - η / δ) - H) * δ = (1 - H + (d - H) * δ) - η) ∧ (1 - H < 1 - H + ((d - η / δ) - H) * δ ↔ H + η / δ < d) ∧ (h ≤ 1 - H + ((d - h / δ) - H) * δ ↔ H + (2 * h - (1 - H)) / δ ≤ d) ∧ (H < 1 → 0 < q → d ≤ 1 → δ < 1 / (q + Real.logb 2 3) → (d - H) * δ < (1 - H) / (q + Real.logb 2 3))) := by sorry
theorem classical_symbolic_entropy_and_deadline_wall :
    let H : ℝ := binaryEntropy (Real.logb 3 2)
    (∀ (n : ℕ) (hn : 3 ≤ n),
      let k : ℕ := ⌈(n : ℝ) * Real.logb 3 2⌉₊
      k ≤ n ∧ 0 ≤ (k : ℝ) * Real.logb 2 (3 / 2) + ((n - k : ℕ) : ℝ) * (-1) ∧
      (k : ℝ) * Real.logb 2 (3 / 2) + ((n - k : ℕ) : ℝ) * (-1) < Real.logb 2 3 ∧ (2 : ℝ) ^ (H * (n : ℝ)) / (32 * ((n + 1 : ℕ) : ℝ) ^ 2) ≤
        ({w : Fin n → Bool | (Finset.univ.filter (fun i => w i = true)).card = k ∧ ∀ m ≤ n, 0 ≤ ∑ j ∈ Finset.range m,
            if w ⟨j % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) hn)⟩ then Real.logb 2 (3 / 2) else -1}.ncard : ℝ)) ∧
    (∀ (M : ℕ) (ns : Fin M → ℕ) (hns : ∀ t : Fin M, 3 ≤ ns t), ∏ t : Fin M, ((2 : ℝ) ^ (H * (ns t : ℝ)) / (32 * ((ns t + 1 : ℕ) : ℝ) ^ 2)) ≤
        ({w : List Bool | w.length = ∑ t : Fin M, ns t ∧ ∃ blocks : (t : Fin M) → Fin (ns t) → Bool,
            w = (List.ofFn fun t => List.ofFn (blocks t)).flatten ∧ ∀ t : Fin M,
              (Finset.univ.filter (fun i => blocks t i = true)).card = ⌈(ns t : ℝ) * Real.logb 3 2⌉₊ ∧ ∀ m ≤ ns t, 0 ≤ ∑ j ∈ Finset.range m,
                if blocks t ⟨j % ns t, Nat.mod_lt _ (Nat.lt_of_lt_of_le (Nat.zero_lt_succ 2) (hns t))⟩ then Real.logb 2 (3 / 2) else -1}.ncard : ℝ)) ∧
    (∀ (J : ℕ → ℕ), (∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k ≥ k0, (J (2 ^ (k + 1)) : ℝ) ≤ (k : ℝ) + ε * (k : ℝ)) → ∀ {h K : ℝ}, 1 - H < h → 0 < K →
        ∃ X Y : ℕ, 1 ≤ Y ∧ K * (X : ℝ) * (Y : ℝ) ^ (-h) < ({n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ j ≤ J X, Y < T3^[j] n}.ncard : ℝ)) := by sorry
theorem decimal_tilted_flow_to_words_and_deadline_wall (f0 f1 : Fin 5 → ℝ) (hf_pos : ∀ s : Fin 5, 0 < f0 s ∧ 0 < f1 s) (hf_sum : ∑ s : Fin 5, (f0 s + f1 s) = 1) (hf_bal : ∀ u : Fin 5, f0 u + f1 u = ∑ s : Fin 5, ((if decEvenChart s = u then f0 s else 0) + (if decOddChart s = u then f1 s else 0))) (hf_mean : ∑ s : Fin 5, (f0 s * (-1) + f1 s * Real.logb 2 ((decDigit s : ℝ) / 2)) = 0) :
    let H_f : ℝ := ∑ s : Fin 5, (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s))
    ∃ (B c : ℝ) (N0 : ℕ), 0 < c ∧ (∀ n : ℕ, N0 ≤ n → ∃ D_n : ℕ, c * ((n + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H_f * (n : ℝ)) ≤
          ({w : List Bool | w.length = n ∧ decWalkEnd 0 w = 0 ∧ decWordProd 0 w = D_n ∧
            (∀ j ≤ n, 0 ≤ decWordSurplus 0 (w.take j)) ∧ decWordSurplus 0 w ≤ B}.ncard : ℝ)) ∧ (∀ (M : ℕ) (ns : Fin M → ℕ), (∀ t : Fin M, N0 ≤ ns t) →
        ∏ t : Fin M, (c * ((ns t + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H_f * (ns t : ℝ))) ≤
          ({w : List Bool | w.length = ∑ t : Fin M, ns t ∧ decWalkEnd 0 w = 0 ∧ ∃ blocks : Fin M → List Bool, w = (List.ofFn blocks).flatten ∧
              ∀ t : Fin M, (blocks t).length = ns t ∧ decWalkEnd 0 (blocks t) = 0 ∧ (∀ j ≤ ns t, 0 ≤ decWordSurplus 0 ((blocks t).take j)) ∧
                decWordSurplus 0 (blocks t) ≤ B}.ncard : ℝ)) ∧ (∀ (J : ℕ → ℕ),
        (∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k ≥ k0, (J (5 * 2 ^ (k + 1)) : ℝ) ≤ (k : ℝ) + ε * (k : ℝ)) → ∀ {h K : ℝ}, 1 - H_f < h → 0 < K →
          ∃ X Y : ℕ, 1 ≤ Y ∧ K * (X : ℝ) * (Y : ℝ) ^ (-h) < ({n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ j ≤ J X, Y < T10^[j] n}.ncard : ℝ)) := by sorry
theorem decimal_unconditional_perron_deadline_wall : ∃ (t_star ρ : ℝ) (u v : Fin 5 → ℝ), 0 < t_star ∧ t_star < 1 ∧ 0 < ρ ∧ ρ < 1 ∧ (∀ s : Fin 5, 0 < u s) ∧ (∀ s : Fin 5, 0 < v s) ∧ (∑ s : Fin 5, u s * v s = 1) ∧ (∀ s : Fin 5, (1 / 2 : ℝ) * ((2 : ℝ) ^ (-t_star) * v (decEvenChart s) + ((decDigit s : ℝ) / 2) ^ t_star * v (decOddChart s)) = ρ * v s) ∧ (∀ s_out : Fin 5, ∑ s : Fin 5, ((if decEvenChart s = s_out then u s * (2 : ℝ) ^ (-t_star) / 2 else 0) + (if decOddChart s = s_out then u s * ((decDigit s : ℝ) / 2) ^ t_star / 2 else 0)) = ρ * u s_out) ∧ (∑ s : Fin 5, u s * ((2 : ℝ) ^ (-t_star) * (-1) * v (decEvenChart s) + ((decDigit s : ℝ) / 2) ^ t_star * Real.logb 2 ((decDigit s : ℝ) / 2) * v (decOddChart s)) = 0) ∧ (∀ (t R : ℝ) (w : Fin 5 → ℝ), 0 < R → (∀ s : Fin 5, 0 < w s) → (∀ s : Fin 5, (1 / 2 : ℝ) * ((2 : ℝ) ^ (-t) * w (decEvenChart s) + ((decDigit s : ℝ) / 2) ^ t * w (decOddChart s)) ≤ R * w s) → ρ ≤ R) ∧ (ρ ≤ (barrierRNum : ℝ) / (barrierRDen : ℝ) ∧ (517263 : ℝ) / 10 ^ 8 < -Real.logb 2 ρ ∧ (3 : ℝ) / 580 < -Real.logb 2 ρ) ∧
      (let f0 : Fin 5 → ℝ := fun s => u s * (2 : ℝ) ^ (-t_star) * v (decEvenChart s) / (2 * ρ)
       let f1 : Fin 5 → ℝ := fun s => u s * ((decDigit s : ℝ) / 2) ^ t_star * v (decOddChart s) / (2 * ρ)
       ∑ s : Fin 5, (f0 s + f1 s) * binaryEntropy (f0 s / (f0 s + f1 s)) = 1 + Real.logb 2 ρ) ∧
      (let H : ℝ := 1 + Real.logb 2 ρ
       ∃ (B c : ℝ) (N0 : ℕ), 0 < c ∧ (∀ n : ℕ, N0 ≤ n → ∃ D_n : ℕ, c * ((n + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H * (n : ℝ)) ≤
            ({w : List Bool | w.length = n ∧ decWalkEnd 0 w = 0 ∧ decWordProd 0 w = D_n ∧ (∀ j ≤ n, 0 ≤ decWordSurplus 0 (w.take j)) ∧ decWordSurplus 0 w ≤ B}.ncard : ℝ)) ∧
        (∀ (M : ℕ) (ns : Fin M → ℕ), (∀ t : Fin M, N0 ≤ ns t) → ∏ t : Fin M, (c * ((ns t + 1 : ℕ) : ℝ) ^ (-(10 : ℝ)) * (2 : ℝ) ^ (H * (ns t : ℝ))) ≤
            ({w : List Bool | w.length = ∑ t : Fin M, ns t ∧ decWalkEnd 0 w = 0 ∧ ∃ blocks : Fin M → List Bool, w = (List.ofFn blocks).flatten ∧
                ∀ t : Fin M, (blocks t).length = ns t ∧ decWalkEnd 0 (blocks t) = 0 ∧ (∀ j ≤ ns t, 0 ≤ decWordSurplus 0 ((blocks t).take j)) ∧ decWordSurplus 0 (blocks t) ≤ B}.ncard : ℝ)) ∧
        (∀ (J : ℕ → ℕ), (∀ ε : ℝ, 0 < ε → ∃ k0 : ℕ, ∀ k ≥ k0, (J (5 * 2 ^ (k + 1)) : ℝ) ≤ (k : ℝ) + ε * (k : ℝ)) → ∀ {h K : ℝ}, -Real.logb 2 ρ < h → 0 < K →
            ∃ X Y : ℕ, 1 ≤ Y ∧ K * (X : ℝ) * (Y : ℝ) ^ (-h) < ({n : ℕ | 1 ≤ n ∧ n ≤ X ∧ ∀ j ≤ J X, Y < T10^[j] n}.ncard : ℝ))) := by sorry
theorem thm1a_end_to_end_finite_scale_bound (T : ℤ → ℤ) (b L : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) (hbL : b ∣ L) (a c : ℤ → ℤ) (ha_ne : ∀ x : ℤ, a x ≠ 0) (ha_cop : ∀ x : ℤ, Nat.gcd (a x).natAbs b = 1) (ha_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y) (hc_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y) (hT_aff : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x) {C : ℝ} (hC : 0 ≤ C) (hc_bd : ∀ x : ℤ, |(c x : ℝ)| ≤ C) (r : ℕ) (P : Fin r → ℕ) (hP : ∀ s : Fin r, 2 ≤ P s) (Amax : ℕ) (hAmax : 2 ≤ Amax) (ha_bd : ∀ x : ℤ, (a x).natAbs ≤ Amax) (ha_supp : ∀ x : ℤ, ∃ e : Fin r → ℕ, (a x).natAbs = ∏ s : Fin r, (P s) ^ (e s)) {lam t σ R vmin vmax : ℝ} (hlam : 0 < lam) (hlam_lt : lam < Real.log (b : ℝ)) (ht : 0 < t) (hσ : 0 < σ) (hR : 0 < R) (hvmin : 0 < vmin) (hvmax : vmin ≤ vmax) (v : Fin L → ℝ) (hv_bd : ∀ q : Fin L, vmin ≤ v q ∧ v q ≤ vmax) (hMv : ∀ q : Fin L, ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b, ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) * v ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩ ≤ R * v q) (hSpec : Real.exp (t * lam) * R ≤ (b : ℝ) ^ (-σ)) :
    let H_lam : ℝ := (C / (b : ℝ)) / (1 - Real.exp (-lam))
    let S : ℤ → ℕ → ℝ := fun n j => ∑ i ∈ Finset.range j, Real.log (|(a (T^[i] n) : ℝ)| / (b : ℝ))
    let U : ℤ → ℕ → ℝ := fun n j => S n j + lam * (j : ℝ)
    let isRec : ℤ → ℕ → Prop := fun n j => ∀ i < j, U n j ≤ U n i
    let D : ℤ → ℕ → ℤ := fun n j => ∏ i ∈ Finset.range j, a (T^[i] n)
    let C_E : ℝ := 1 + lam⁻¹ * Real.logb 2 (Amax : ℝ) * (1 + Real.log 4)
    let C_1a : ℝ := 24 * (L : ℝ) * (vmax / vmin) * (8 * H_lam + 4) * C_E ^ r * ((b : ℝ) ^ σ / (1 - (b : ℝ) ^ (-σ)))
    let K_1a : ℝ := max C_1a (2 * (2 * H_lam + 2) ^ σ)
    (∀ ℓ : ℕ, (∀ m1 m2 : ℤ, m1 % ((L * b ^ ℓ : ℕ) : ℤ) = m2 % ((L * b ^ ℓ : ℕ) : ℤ) → ∀ i ≤ ℓ, U m1 i = U m2 i) ∧
      ((1 : ℝ) / ((L * b ^ ℓ : ℕ) : ℝ)) * ∑ x : Fin (L * b ^ ℓ), Real.exp (t * U (x.val : ℤ) ℓ) ≤ (vmax / vmin) * (b : ℝ) ^ (-σ * (ℓ : ℝ))) ∧
    (∀ (X : ℕ), 1 ≤ X → ∀ (m : ℤ), 2 * H_lam + 2 ≤ (|m| : ℝ) →
      let Shell : Finset ℤ := Finset.Ico (X : ℤ) (2 * (X : ℤ)) ∪ Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))
      let E_X : ℕ := ⌊lam⁻¹ * Real.log (4 * (X : ℝ)) * Real.logb 2 (Amax : ℝ)⌋₊
      (∀ n ∈ Shell, ∀ j : ℕ, isRec n j → T^[j] n = m → |(m : ℝ) - (n : ℝ) * ((D n j : ℝ) / (b : ℝ) ^ j)| ≤ H_lam ∧ (j : ℝ) ≤ lam⁻¹ * Real.log (4 * (X : ℝ) / (|m| : ℝ))) ∧
      (((@Finset.filter ℤ (fun n => ∃ j : ℕ, isRec n j ∧ T^[j] n = m) (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤ 12 * (8 * H_lam + 4) * ((E_X + 1 : ℕ) : ℝ) ^ r * (X : ℝ) / (|m| : ℝ)) ∧
    (∀ (X : ℕ), 1 ≤ X → ∀ (Y : ℝ), 2 * H_lam + 2 ≤ Y →
      let Shell : Finset ℤ := Finset.Ico (X : ℤ) (2 * (X : ℤ)) ∪ Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))
      (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊) (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤ C_1a * (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * Y ^ (-σ)) ∧
    (∀ (X : ℕ), 1 ≤ X → ∀ (Y : ℝ), 1 ≤ Y →
      let Shell : Finset ℤ := Finset.Ico (X : ℤ) (2 * (X : ℤ)) ∪ Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))
      (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊) (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤
        K_1a * (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * Y ^ (-σ)) := by sorry
theorem thm1b_complete_conditional_transport (T : ℤ → ℤ) (b L : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) (hbL : b ∣ L) (a c : ℤ → ℤ) (ha_ne : ∀ x : ℤ, a x ≠ 0) (ha_cop : ∀ x : ℤ, Nat.gcd (a x).natAbs b = 1) (ha_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y) (hc_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y) (hT_aff : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x) {C : ℝ} (hC : 0 ≤ C) (hc_bd : ∀ x : ℤ, |(c x : ℝ)| ≤ C) (r : ℕ) (P : Fin r → ℕ) (hP : ∀ s : Fin r, 2 ≤ P s) (Amax : ℕ) (hAmax : 2 ≤ Amax) (ha_bd : ∀ x : ℤ, (a x).natAbs ≤ Amax) (ha_supp : ∀ x : ℤ, ∃ e : Fin r → ℕ, (a x).natAbs = ∏ s : Fin r, (P s) ^ (e s)) {lam t σ R vmin vmax : ℝ} (hlam : 0 < lam) (hlam_lt : lam < Real.log (b : ℝ)) (ht : 0 < t) (hσ : 0 < σ) (hR : 0 < R) (hvmin : 0 < vmin) (hvmax : vmin ≤ vmax) (v : Fin L → ℝ) (hv_bd : ∀ q : Fin L, vmin ≤ v q ∧ v q ≤ vmax) (hMv : ∀ q : Fin L, ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b, ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) * v ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L, Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩ ≤ R * v q) (hSpec : Real.exp (t * lam) * R ≤ (b : ℝ) ^ (-σ)) {α D C_step C_TV C_late C_H C_w c_late δ η : ℝ} (hα : 1 < α) (hD : 0 < D) (hC_step : 0 < C_step) (hC_TV : 0 ≤ C_TV) (hC_late : 0 ≤ C_late) (hC_H : 1 ≤ C_H) (hC_w : 0 ≤ C_w) (hc_late : 0 < c_late) (hδ : 0 < δ) (hη : 0 < η) (hδ_gap : δ + (r : ℝ) * η ≤ σ) (hδD : δ ≤ η * D) (suppS : ℝ → Finset ℤ) (wS : ℝ → ℤ → ℝ) (hwS_nn : ∀ (z : ℝ) (n : ℤ), 0 ≤ wS z n) (hSuppS_range : ∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), u ^ α ≤ (|n| : ℝ) ∧ (|n| : ℝ) ≤ u ^ (α ^ (2 : ℕ))) (hwS_bound : ∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), wS (u ^ α) n ≤ C_w / ((|n| : ℝ) * Real.log u)) (hTV : ∀ v : ℝ, 2 ≤ v → ∀ E : Set (Option ℤ), pushforwardProb T ⌊v⌋ (suppS (v ^ (α ^ (2 : ℕ)))) (wS (v ^ (α ^ (2 : ℕ)))) E ≤ pushforwardProb T ⌊v⌋ (suppS (v ^ α)) (wS (v ^ α)) E + C_TV * (Real.log v) ^ (-D)) (hNarrowSigned : ∀ X' : ℕ, 2 ≤ X' → ∀ E : Set (Option ℤ),
      let x : ℝ := (X' : ℝ) ^ (1 / α)
      let Shell : Finset ℤ := Finset.Ico (X' : ℤ) (2 * (X' : ℤ)) ∪ Finset.Ioc (-(2 * (X' : ℤ))) (-(X' : ℤ))
      let wH : ℤ → ℝ := fun n => (1 / (|n| : ℝ)) / (∑ m ∈ Shell, (1 / (|m| : ℝ)))
      pushforwardProb T ⌊x⌋ Shell wH E ≤ C_H * pushforwardProb T ⌊x⌋ (suppS (x ^ α)) (wS (x ^ α)) E + C_TV * (Real.log x) ^ (-D)) (hLateS : ∀ v : ℝ, 2 ≤ v → ∑ n ∈ suppS (v ^ (α ^ (2 : ℕ))),
      @ite ℝ (staysAbove T ⌊v⌋ ⌈C_step * Real.log v⌉₊ n) (Classical.propDecidable _) (wS (v ^ (α ^ (2 : ℕ))) n) 0 ≤ C_late * v ^ (-c_late)) (hLateHSigned : ∀ X' : ℕ, 2 ≤ X' →
      let x : ℝ := (X' : ℝ) ^ (1 / α)
      let Shell : Finset ℤ := Finset.Ico (X' : ℤ) (2 * (X' : ℤ)) ∪ Finset.Ioc (-(2 * (X' : ℤ))) (-(X' : ℤ))
      let wH : ℤ → ℝ := fun n => (1 / (|n| : ℝ)) / (∑ m ∈ Shell, (1 / (|m| : ℝ)))
      ∑ n ∈ Shell, @ite ℝ (staysAbove T ⌊x⌋ ⌈C_step * Real.log x⌉₊ n) (Classical.propDecidable _) (wH n) 0 ≤ C_late * x ^ (-c_late)) :
    let C_dead : ℝ := max 2 (α ^ (2 : ℕ)) * lam⁻¹ + (Real.log 2)⁻¹ + (C_step + α) / (α - 1)
    ∃ K_δ : ℝ, 0 < K_δ ∧ (∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y → (((@Finset.filter ℤ (fun n => n ≠ 0 ∧ staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊ n)
          (Classical.decPred _) (Finset.Icc (-⌊X⌋) ⌊X⌋)).card : ℕ) : ℝ) ≤ K_δ * X * Y ^ (-δ)) ∧ (∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y →
        (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊) (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋)).card : ℕ) : ℝ) ≤ K_δ * X * Y ^ (-δ)) := by sorry
theorem thm1c_decimal_polylog_trajectory_and_clock {lam σ B K C_A : ℝ} (hlam : 0 < lam) (hlam_lt : lam < -((4 / 15 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 + (1 / 30 : ℝ) * Real.log 7 - Real.log 2)) (hσ : 0 < σ) (hB : 3 / (2 * σ) < B) (hK : 0 ≤ K) (hCA : 0 < C_A) (hSpec : Real.exp ((27 / 250 : ℝ) * lam) * ((barrierRNum : ℝ) / (barrierRDen : ℝ)) ≤ (2 : ℝ) ^ (-σ)) (hAzuma : ∀ (N_real : ℝ) (k : ℕ), 2 ≤ N_real → 1 ≤ k →
      let μ : ℝ := (4 / 15 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 + (1 / 30 : ℝ) * Real.log 7 - Real.log 2
      let S10 : ℕ → ℕ → ℝ := fun n i =>
        (T10PrimeExp 3 i n : ℝ) * Real.log 3 + (T10PrimeExp 5 i n : ℝ) * Real.log 5 + (T10PrimeExp 7 i n : ℝ) * Real.log 7 - (i : ℝ) * Real.log 2
      let Bad : Fin (5 * 2 ^ k) → Prop := fun r =>
        ∃ i ≤ k, C_A * Real.sqrt ((k : ℝ) * Real.log N_real) < |S10 r.val i - μ * (i : ℝ)| ∨
          C_A * Real.sqrt ((k : ℝ) * Real.log N_real) < |(T10PrimeExp 3 i r.val : ℝ) - (4 / 15 : ℝ) * (i : ℝ)| ∨
          C_A * Real.sqrt ((k : ℝ) * Real.log N_real) < |(T10PrimeExp 5 i r.val : ℝ) - (1 / 6 : ℝ) * (i : ℝ)| ∨
          C_A * Real.sqrt ((k : ℝ) * Real.log N_real) < |(T10PrimeExp 7 i r.val : ℝ) - (1 / 30 : ℝ) * (i : ℝ)|
      (((@Finset.filter (Fin (5 * 2 ^ k)) Bad (Classical.decPred _) Finset.univ).card : ℕ) : ℝ) / ((5 * 2 ^ k : ℕ) : ℝ) ≤ N_real ^ (-K)) :
    let μ : ℝ := (4 / 15 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 + (1 / 30 : ℝ) * Real.log 7 - Real.log 2
    let c0 : ℝ := (-μ - lam) / (2 * Real.log 2)
    let S10 : ℕ → ℕ → ℝ := fun n i =>
      (T10PrimeExp 3 i n : ℝ) * Real.log 3 + (T10PrimeExp 5 i n : ℝ) * Real.log 5 + (T10PrimeExp 7 i n : ℝ) * Real.log 7 - (i : ℝ) * Real.log 2
    let U10 : ℕ → ℕ → ℝ := fun n i => S10 n i + lam * (i : ℝ)
    ∃ (F C_exc1 C_exc2 C_traj C_clk X0 : ℝ), B ≤ F ∧ 0 < C_exc1 ∧ 0 < C_exc2 ∧ 0 < C_traj ∧ 0 < C_clk ∧ 16 ≤ X0 ∧ (∀ (X : ℕ), X0 ≤ (X : ℝ) →
        let N : ℝ := Real.log (X : ℝ)
        ∀ (m : ℕ), N ^ F ≤ (m : ℝ) →
          let ℓ : ℕ := Nat.log 2 m
          (∀ i ≤ ℓ, |S10 m i - μ * (i : ℝ)| ≤ C_A * Real.sqrt ((ℓ : ℝ) * Real.log N)) → ∃ i_star : ℕ, 1 ≤ i_star ∧ i_star ≤ ℓ ∧ (∀ i < i_star, U10 m i_star < U10 m i) ∧
            (∀ i ≤ ℓ, U10 m i_star ≤ U10 m i) ∧ Real.log ((T10^[i_star] m : ℕ) : ℝ) ≤ (1 - c0) * Real.log (m : ℝ)) ∧ (∀ (X : ℕ), X0 ≤ (X : ℝ) →
        let N : ℝ := Real.log (X : ℝ)
        let y : ℝ := N ^ B
        let Good : ℕ → Prop := fun n =>
          ∃ τ : ℕ, ((T10^[τ] n : ℕ) : ℝ) ≤ y ∧ y / 4 ≤ ((T10^[τ] n : ℕ) : ℝ) ∧ (∀ j < τ, y < ((T10^[j] n : ℕ) : ℝ)) ∧
            (∀ j ≤ τ, |Real.log ((T10^[j] n : ℕ) : ℝ) - (Real.log (n : ℝ) + μ * (j : ℝ))| ≤ C_traj * Real.sqrt (N * Real.log N)) ∧
            |(τ : ℝ) - (1 / (-μ)) * Real.log (n : ℝ)| ≤ C_clk * Real.sqrt (N * Real.log N)
        (((@Finset.filter ℕ (fun n => ¬ Good n) (Classical.decPred _) (Finset.Ico X (2 * X))).card : ℕ) : ℝ) ≤
          (C_exc1 * N ^ (4 - K) + C_exc2 * N ^ ((3 / 2 : ℝ) - B * σ) * (Real.log N) ^ ((3 / 2 : ℝ))) * (X : ℝ)) := by sorry
theorem thm5a_concrete_T3_T10_two_window_transfer (isDec : Bool) {ε β g' h η α D C_step C_TV C_late C_H C1 C_w c_late : ℝ} (hε : 0 < ε) (hβ0 : 0 ≤ β) (hβ : 1 + β ≤ ε⁻¹) (hg' : 0 < g') (hh : 0 < h) (hη : 0 < η) (hα : 1 < α) (hD : 0 < D) (hC_step : 0 < C_step) (hC_TV : 0 ≤ C_TV) (hC_late : 0 ≤ C_late) (hC_H : 1 ≤ C_H) (hC1 : 0 ≤ C1) (hC_w : 0 ≤ C_w) (hc_late : 0 < c_late) (hh_gap : h + (if isDec then (3 : ℝ) else 1) * η ≤ g') (hhD : h ≤ η * D) (k0 : ℕ) :
    let T : ℤ → ℤ := if isDec then T10Int else T3Int
    let a_step : ℤ → ℤ := fun x => if x % 2 = 0 then 1 else if isDec then x % 10 else 3
    let D_coc : ℕ → ℤ → ℝ := fun t m => ∏ i ∈ Finset.range t, (a_step (T^[i] m) : ℝ)
    let A12 : ℕ → Finset ℤ := fun ℓ => @Finset.filter ℤ
      (fun m => ∀ i ≤ ℓ + ⌊β * (ℓ : ℝ)⌋₊, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ D_coc i m) (Classical.decPred _) (Finset.Ico ((2 ^ ℓ : ℕ) : ℤ) (2 * ((2 ^ ℓ : ℕ) : ℤ)))
    let IsRec : ℤ → ℕ → Prop := fun n j =>
      ∀ t < j, Real.logb 2 (D_coc j n) - (1 - ε) * (j : ℝ) < Real.logb 2 (D_coc t n) - (1 - ε) * (t : ℝ)
    let Lmax : ℕ → ℕ := fun X' => Nat.log 2 (4 * X') + 1
    let r_real : ℝ := if isDec then 3 else 1
    let C_h : ℝ := max 2 (α ^ (2 : ℕ)) * ε⁻¹ / Real.log 2 + (Real.log 2)⁻¹ + (C_step + α) / (α - 1)
    (∃ (Y_rec F0 : ℝ), 1 ≤ Y_rec ∧ 0 ≤ F0 ∧ (∀ n : ℤ, IsRec n 0) ∧ (∀ (X' : ℕ), 1 ≤ X' → ∀ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), ∀ j : ℕ,
        IsRec n j → Y_rec < (|T^[j] n| : ℝ) → (∀ ℓ < Lmax X', T^[j] n ∉ A12 ℓ) → (j : ℝ) ≤ ε⁻¹ * Real.logb 2 (4 * (X' : ℝ) / (|T^[j] n| : ℝ)) ∧ ∃ j' : ℕ, j < j' ∧ IsRec n j' ∧
          (j' : ℝ) ≤ (j : ℝ) + (1 + β) * Real.logb 2 (|T^[j] n| : ℝ)) ∧ (∀ (X' : ℕ), 1 ≤ X' → ∀ ℓ < Lmax X', ∀ m ∈ A12 ℓ,
        (((@Finset.filter ℤ (fun n => ∃ j : ℕ, IsRec n j ∧ T^[j] n = m) (Classical.decPred _) (Finset.Ico (X' : ℤ) (2 * (X' : ℤ)))).card : ℕ) : ℝ) ≤
          F0 * (1 + Real.log (X' : ℝ)) ^ r_real * (X' : ℝ) / (2 : ℝ) ^ ℓ)) ∧ ((∀ ℓ : ℕ, k0 ≤ ℓ → ((A12 ℓ).card : ℝ) ≤ C1 * (2 : ℝ) ^ ((1 - g') * (ℓ : ℝ))) →
      ∀ (suppS : ℝ → Finset ℤ) (wS : ℝ → ℤ → ℝ), (∀ (z : ℝ) (n : ℤ), 0 ≤ wS z n) → (∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), u ^ α ≤ (n : ℝ) ∧ (n : ℝ) ≤ u ^ (α ^ (2 : ℕ))) →
        (∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), wS (u ^ α) n ≤ C_w / ((n : ℝ) * Real.log u)) → (∀ v : ℝ, 2 ≤ v → ∀ E : Set (Option ℤ),
          pushforwardProb T ⌊v⌋ (suppS (v ^ (α ^ (2 : ℕ)))) (wS (v ^ (α ^ (2 : ℕ)))) E ≤ pushforwardProb T ⌊v⌋ (suppS (v ^ α)) (wS (v ^ α)) E + C_TV * (Real.log v) ^ (-D)) →
        (∀ X' : ℕ, 2 ≤ X' → ∀ E : Set (Option ℤ),
          let x : ℝ := (X' : ℝ) ^ (1 / α)
          pushforwardProb T ⌊x⌋ (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) (harmonicShellWeight X') E ≤ C_H * pushforwardProb T ⌊x⌋ (suppS (x ^ α)) (wS (x ^ α)) E + C_TV * (Real.log x) ^ (-D)) →
        (∀ v : ℝ, 2 ≤ v → ∑ n ∈ suppS (v ^ (α ^ (2 : ℕ))), @ite ℝ (staysAbove T ⌊v⌋ ⌈C_step * Real.log v⌉₊ n) (Classical.propDecidable _)
              (wS (v ^ (α ^ (2 : ℕ))) n) 0 ≤ C_late * v ^ (-c_late)) → (∀ X' : ℕ, 2 ≤ X' →
          let x : ℝ := (X' : ℝ) ^ (1 / α)
          ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)), @ite ℝ (staysAbove T ⌊x⌋ ⌈C_step * Real.log x⌉₊ n) (Classical.propDecidable _) (harmonicShellWeight X' n) 0 ≤ C_late * x ^ (-c_late)) →
        ∃ K_h : ℝ, 0 < K_h ∧ ∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y → (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_h * Real.log (2 * X)⌉₊)
              (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋)).card : ℕ) : ℝ) ≤ K_h * X * Y ^ (-h)) := by sorry
theorem thm5b_classical_shell_and_cumulative_reduction : (∀ (k : ℕ) {ε β : ℝ}, 0 < ε → 0 ≤ β → Real.logb 2 (1 + 1 / (3 * (2 : ℝ) ^ k)) ≤ ε → (∀ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (∀ j : ℕ, 1 ≤ j → n ≤ T3^[j] n) → ∀ i : ℕ, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ (3 : ℝ) ^ (T3OddCount i n)) ∧ ((@Finset.filter ℕ (fun n => ∀ j : ℕ, 1 ≤ j → n ≤ T3^[j] n) (Classical.decPred _) (Finset.Ico (2 ^ k) (2 ^ (k + 1)))).card) ≤ ((@Finset.filter ℕ (fun n => ∀ i ≤ k + ⌊β * (k : ℝ)⌋₊, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ (3 : ℝ) ^ (T3OddCount i n)) (Classical.decPred _) (Finset.Ico (2 ^ k) (2 ^ (k + 1)))).card)) ∧ (∀ k : ℕ, 2 ^ 40 ≤ k → Real.logb 2 (1 + 1 / (3 * (2 : ℝ) ^ k)) ≤ (1 : ℝ) / 10 ^ 7) ∧ (∀ (k : ℕ), 1 ≤ k → ∀ {mx my mw1 mw0 mq mz2 : ℕ}, 1 ≤ mx → mx < 2 ^ 14 → 1 ≤ my → my < 2 ^ 14 → 1 ≤ mw1 → mw1 < 2 ^ 14 → 1 ≤ mw0 → mw0 < 2 ^ 14 → 1 ≤ mq → mq < 2 ^ 14 → 2 ^ 13 ≤ mz2 → mz2 < 2 ^ 14 →
        let x : ℝ := (mx : ℝ) / (2 ^ 14 : ℝ)
        let y : ℝ := (my : ℝ) / (2 ^ 14 : ℝ)
        let w1 : ℝ := (mw1 : ℝ) / (2 ^ 14 : ℝ)
        let w0 : ℝ := (mw0 : ℝ) / (2 ^ 14 : ℝ)
        let q : ℝ := (mq : ℝ) / (2 ^ 14 : ℝ)
        let z2 : ℝ := (mz2 : ℝ) / (2 ^ 14 : ℝ)
        ∀ {u vm p ε χ ρ ℓ A J t β m2 j L_rem s' : ℝ}, 0 ≤ u → u < 1 → 0 ≤ vm → vm < 1 → 0 < p → p < 1 → 0 < ε → ε < 1 → 0 < χ → χ < 1 →
          j ≤ J * (k : ℝ) → L_rem - j ≤ (ℓ - J) * (k : ℝ) → m2 * (k : ℝ) - p * (1 - ε) * vm ≤ s' →
          binaryTiltEnt (ρ * (k : ℝ) + u) (A * (k : ℝ) + p * u) x ≤ binaryTiltEnt ρ A x * (k : ℝ) + 14 ∧
          binaryTiltEnt (ℓ * (k : ℝ) - u) (J * (k : ℝ) - p * u) y ≤ binaryTiltEnt ℓ J y * (k : ℝ) ∧ binaryTiltEnt j (t * (k : ℝ)) w1 ≤ binaryTiltEnt J t w1 * (k : ℝ) ∧
          binaryTiltEnt (L_rem - j) (t * (k : ℝ)) w0 ≤ binaryTiltEnt (ℓ - J) t w0 * (k : ℝ) ∧ (2 * Real.sqrt (q * (1 - q))) ^ (χ * (ℓ * (k : ℝ) - u)) ≤
            (2 * Real.sqrt (q * (1 - q))) ^ (χ * ℓ * (k : ℝ)) * (2 : ℝ) ^ (7 : ℝ) ∧ binaryTiltEnt (β * (k : ℝ) - vm) s' z2 ≤ binaryTiltEnt β m2 z2 * (k : ℝ)) ∧
    (∀ {α β_menu : Type*} [DecidableEq β_menu] (A_slice : Finset α) (f : α → β_menu) (k : ℕ) {U N F M2 V : ℝ}, min U (max ((N + M2) / 2) ((F + M2) / 2)) ≤ V →
      (A_slice.card : ℝ) ≤ (2 : ℝ) ^ (U * (k : ℝ) + 56) → ((A_slice.image f).card : ℝ) ≤ (2 : ℝ) ^ (M2 * (k : ℝ) + 28) → (collisionCount A_slice f : ℝ) ≤
        13 * ((k + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (N * (k : ℝ) + 84) + (2 : ℝ) ^ (F * (k : ℝ) + 98) → (A_slice.card : ℝ) ≤ (2 : ℝ) ^ 64 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (V * (k : ℝ))) ∧
    (∀ (k : ℕ) (S S_tail : Finset ℕ) (Slice : ℕ → ℕ → Finset ℕ) {V a : ℝ}, (943928 : ℝ) / 10 ^ 6 ≤ V →
      S ⊆ S_tail ∪ (Finset.range (k + 1)).biUnion (fun s => (Finset.range (k + 1)).biUnion (fun sr => Slice s sr)) → (S_tail.card : ℝ) ≤ (2 : ℝ) ^ (((943928 : ℝ) / 10 ^ 6) * (k : ℝ)) →
      (∀ s ≤ k, ∀ sr ≤ k, ((Slice s sr).card : ℝ) ≤ (2 : ℝ) ^ 64 * ((k + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (V * (k : ℝ))) →
      (S.card : ℝ) ≤ (2 : ℝ) ^ 65 * ((k + 1 : ℕ) : ℝ) ^ 3 * (2 : ℝ) ^ (V * (k : ℝ)) ∧ (2 ^ 40 ≤ k → V + (4 : ℝ) / 10 ^ 9 ≤ a → (S.card : ℝ) ≤ (2 : ℝ) ^ (a * (k : ℝ)))) ∧
    (∀ (K : ℕ), 4 ≤ K → ∀ {a b1w : ℝ}, (7 / 8 : ℝ) ≤ a → (94476 : ℝ) / 10 ^ 5 ≤ a → a ≤ b1w → b1w ≤ (94995558 : ℝ) / 10 ^ 8 → ∀ (S : ℕ → ℕ) (Ks : Finset ℕ), (∀ k : ℕ, S k ≤ 2 ^ k) →
        (∀ k : ℕ, K ≤ k → (S k : ℝ) ≤ (2 : ℝ) ^ (b1w * (k : ℝ))) → (∀ k : ℕ, K ≤ k → (∀ Ki ∈ Ks, k < Ki ∨ (150801 / 49597 : ℝ) * (Ki : ℝ) < (k : ℝ)) → (S k : ℝ) ≤ (2 : ℝ) ^ (a * (k : ℝ))) →
        ∀ (X : ℝ), (2 : ℝ) ^ (2 * K) ≤ X → (∀ Ki ∈ Ks, X < (2 : ℝ) ^ Ki ∨ (2 : ℝ) ^ ((306 / 100 : ℝ) * (Ki : ℝ)) < X) →
          ∑ k ∈ Finset.range (Nat.log 2 ⌊X⌋₊ + 1), (S k : ℝ) < 5 * X ^ a) := by sorry
theorem decimal_tree_count_from_row_inequalities {Q : ℕ} (hQ : 35 ∣ Q) (hQ_pos : 0 < Q) {s : ℝ} (hs : 0 < s) (W : Bool → Fin 9 → Fin Q → ℝ) {w0 S : ℝ} (hw0 : 0 < w0) (hS : 0 < S) (hW_bounds : ∀ (ty : Bool) (h : Fin 9) (r : Fin Q), 0 ≤ W ty h r ∧ W ty h r ≤ S) (hW_h0 : ∀ (r : Fin Q), r.val % 5 = 1 → w0 ≤ W false (0 : Fin 9) r) (hW_row : ∀ (ty : Bool) (h : Fin 9) (x : ℕ), x % 2 = 1 → x % 5 = (if ty then 2 else 1) → W ty h ⟨x % Q, Nat.mod_lt _ hQ_pos⟩ ≤ (∑ k ∈ Finset.range 10,
          let v : ℕ := (if ty then 4 else 1) + 4 * k
          ((2 : ℝ) ^ v) ^ (-s) * W false ⟨min 8 (h.val + 2 * v - 1), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩ ⟨(2 ^ v * x - 1) % Q, Nat.mod_lt _ hQ_pos⟩) +
        (∑ k ∈ Finset.range 11, ∑ w ∈ Finset.Icc 1 32,
          let v : ℕ := (if ty then 3 else 4) + 4 * k
          if (2 ^ v * x - 1) % 25 = 0 ∧ (2 ^ w * ((2 ^ v * x - 1) / 5) - 1) % 7 = 0 ∧ 11 ≤ h.val + 2 * (v + w) then ((2 : ℝ) ^ (v + w) / 35) ^ (-s) *
              W true ⟨min 8 (h.val + 2 * (v + w) - 11), Nat.lt_succ_of_le (Nat.min_le_left 8 _)⟩ ⟨((2 ^ w * ((2 ^ v * x - 1) / 5) - 1) / 7) % Q, Nat.mod_lt _ hQ_pos⟩ else 0)) :
    (∀ (M a : ℕ) (X : ℝ), 8 ≤ M → 1 ≤ a → a ≤ M → a % 2 = 1 → a % 5 ≠ 0 → 288 * (M : ℝ) ≤ X → ∃ T : Finset ℕ, (∀ n ∈ T, 1 ≤ n ∧ (n : ℝ) ≤ X ∧ n % 2 = 1 ∧
          (∃ d : ℕ, 1 ≤ d ∧ decOddAccel^[d] n = a ∧ ∀ i < d, M < decOddAccel^[i] n) ∧ (∃ t : ℕ, T10^[t] n = a ∧ ∀ j < t, a ≤ T10^[j] n)) ∧
        (w0 / (400 * S * (288 : ℝ) ^ s)) * (X / (M : ℝ)) ^ s ≤ (T.card : ℝ) ∧ (s = (1247 : ℝ) / 2500 → (88520681 : ℝ) ≤ w0 → S ≤ (10 ^ 9 : ℝ) →
          ((1 : ℝ) / 80000) * (X / (M : ℝ)) ^ s ≤ (T.card : ℝ))) ∧ ((∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → orbitMin T10 n ≤ B) ↔ ∃ (B : ℕ) (C : ℝ), ∀ X0 : ℕ, ∃ X : ℕ, X0 ≤ X ∧ 1 ≤ X ∧
        (X : ℝ) ^ (-s) * ∑ n ∈ Finset.Icc 1 X, (((orbitMin T10 n - B : ℕ) : ℝ)) ^ s ≤ C) := by sorry
theorem thm1a_resolvent_finite_scale_bound (T : ℤ → ℤ) (b L : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) (hbL : b ∣ L) (a c : ℤ → ℤ) (ha_ne : ∀ x : ℤ, a x ≠ 0) (ha_cop : ∀ x : ℤ, Nat.gcd (a x).natAbs b = 1) (ha_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y) (hc_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y) (hT_aff : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x) {C : ℝ} (hC : 0 ≤ C) (hc_bd : ∀ x : ℤ, |(c x : ℝ)| ≤ C) (r : ℕ) (P : Fin r → ℕ) (hP : ∀ s : Fin r, 2 ≤ P s) (Amax : ℕ) (hAmax : 2 ≤ Amax) (ha_bd : ∀ x : ℤ, (a x).natAbs ≤ Amax) (ha_supp : ∀ x : ℤ, ∃ e : Fin r → ℕ, (a x).natAbs = ∏ s : Fin r, (P s) ^ (e s)) {lam t σ R : ℝ} (hlam : 0 < lam) (hlam_lt : lam < Real.log (b : ℝ)) (ht : 0 < t) (hσ : 0 < σ) (hR : 0 < R) (hContr :
      let M_t : (Fin L → ℝ) → (Fin L → ℝ) := fun w q =>
        ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
          ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
            w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
              Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩
      ∃ j0 : ℕ, 1 ≤ j0 ∧ ∀ q : Fin L, (M_t^[j0] (fun _ => (1 : ℝ))) q < R ^ j0)
    (hSpec : Real.exp (t * lam) * R ≤ (b : ℝ) ^ (-σ)) :
    let H_lam : ℝ := (C / (b : ℝ)) / (1 - Real.exp (-lam))
    let S : ℤ → ℕ → ℝ := fun n j => ∑ i ∈ Finset.range j, Real.log (|(a (T^[i] n) : ℝ)| / (b : ℝ))
    let U : ℤ → ℕ → ℝ := fun n j => S n j + lam * (j : ℝ)
    let isRec : ℤ → ℕ → Prop := fun n j => ∀ i < j, U n j ≤ U n i
    let D : ℤ → ℕ → ℤ := fun n j => ∏ i ∈ Finset.range j, a (T^[i] n)
    ∃ (C_M C_1a K_1a : ℝ), 1 ≤ C_M ∧ 0 < C_1a ∧ 0 < K_1a ∧
      (∀ ℓ : ℕ,
        (∀ m1 m2 : ℤ, m1 % ((L * b ^ ℓ : ℕ) : ℤ) = m2 % ((L * b ^ ℓ : ℕ) : ℤ) → ∀ i ≤ ℓ, U m1 i = U m2 i) ∧
        ((1 : ℝ) / ((L * b ^ ℓ : ℕ) : ℝ)) * ∑ x : Fin (L * b ^ ℓ), Real.exp (t * U (x.val : ℤ) ℓ) ≤
          C_M * (b : ℝ) ^ (-σ * (ℓ : ℝ))) ∧
      (∀ (X : ℕ), 1 ≤ X → ∀ (m : ℤ), 2 * H_lam + 2 ≤ (|m| : ℝ) →
        let Shell : Finset ℤ := Finset.Ico (X : ℤ) (2 * (X : ℤ)) ∪ Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))
        let E_X : ℕ := ⌊lam⁻¹ * Real.log (4 * (X : ℝ)) * Real.logb 2 (Amax : ℝ)⌋₊
        (∀ n ∈ Shell, ∀ j : ℕ, isRec n j → T^[j] n = m →
          |(m : ℝ) - (n : ℝ) * ((D n j : ℝ) / (b : ℝ) ^ j)| ≤ H_lam ∧
          (j : ℝ) ≤ lam⁻¹ * Real.log (4 * (X : ℝ) / (|m| : ℝ))) ∧
        (((@Finset.filter ℤ (fun n => ∃ j : ℕ, isRec n j ∧ T^[j] n = m) (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤
          12 * (8 * H_lam + 4) * ((E_X + 1 : ℕ) : ℝ) ^ r * (X : ℝ) / (|m| : ℝ)) ∧
      (∀ (X : ℕ), 1 ≤ X → ∀ (Y : ℝ), 1 ≤ Y →
        let Shell : Finset ℤ := Finset.Ico (X : ℤ) (2 * (X : ℤ)) ∪ Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))
        (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊) (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤
          K_1a * (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * Y ^ (-σ)) ∧
      (∀ (X : ℕ), 1 ≤ X → ∀ (Y : ℝ), 1 ≤ Y →
        (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊) (Classical.decPred _)
          (Finset.Ico (X : ℤ) (2 * (X : ℤ)))).card : ℕ) : ℝ) ≤
          K_1a * (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * Y ^ (-σ)) := by sorry
theorem thm1b_positive_shell_conditional_transport (T : ℤ → ℤ) (b L : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) (hbL : b ∣ L) (a c : ℤ → ℤ) (ha_ne : ∀ x : ℤ, a x ≠ 0) (ha_cop : ∀ x : ℤ, Nat.gcd (a x).natAbs b = 1) (ha_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y) (hc_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y) (hT_aff : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x) {C : ℝ} (hC : 0 ≤ C) (hc_bd : ∀ x : ℤ, |(c x : ℝ)| ≤ C) (r : ℕ) (P : Fin r → ℕ) (hP : ∀ s : Fin r, 2 ≤ P s) (Amax : ℕ) (hAmax : 2 ≤ Amax) (ha_bd : ∀ x : ℤ, (a x).natAbs ≤ Amax) (ha_supp : ∀ x : ℤ, ∃ e : Fin r → ℕ, (a x).natAbs = ∏ s : Fin r, (P s) ^ (e s)) {lam t σ R : ℝ} (hlam : 0 < lam) (hlam_lt : lam < Real.log (b : ℝ)) (ht : 0 < t) (hσ : 0 < σ) (hR : 0 < R) (hContr :
      let M_t : (Fin L → ℝ) → (Fin L → ℝ) := fun w q =>
        ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
          ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
            w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
              Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩
      ∃ j0 : ℕ, 1 ≤ j0 ∧ ∀ q : Fin L, (M_t^[j0] (fun _ => (1 : ℝ))) q < R ^ j0)
    (hSpec : Real.exp (t * lam) * R ≤ (b : ℝ) ^ (-σ))
    {α D C_step C_TV C_late C_H C_w c_late δ η : ℝ}
    (hα : 1 < α) (hD : 0 < D) (hC_step : 0 < C_step) (hC_TV : 0 ≤ C_TV) (hC_late : 0 ≤ C_late)
    (hC_H : 1 ≤ C_H) (hC_w : 0 ≤ C_w) (hc_late : 0 < c_late) (hδ : 0 < δ) (hη : 0 < η)
    (hδ_gap : δ + (r : ℝ) * η ≤ σ) (hδD : δ ≤ η * D)
    (suppS : ℝ → Finset ℤ) (wS : ℝ → ℤ → ℝ) (hwS_nn : ∀ (z : ℝ) (n : ℤ), 0 ≤ wS z n)
    (hSuppS_pos : ∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), u ^ α ≤ (n : ℝ) ∧ (n : ℝ) ≤ u ^ (α ^ (2 : ℕ)))
    (hwS_bound : ∀ u : ℝ, 1 < u → ∀ n ∈ suppS (u ^ α), wS (u ^ α) n ≤ C_w / ((n : ℝ) * Real.log u))
    (hTV : ∀ v : ℝ, 2 ≤ v → ∀ E : Set (Option ℤ),
      pushforwardProb T ⌊v⌋ (suppS (v ^ (α ^ (2 : ℕ)))) (wS (v ^ (α ^ (2 : ℕ)))) E ≤
        pushforwardProb T ⌊v⌋ (suppS (v ^ α)) (wS (v ^ α)) E + C_TV * (Real.log v) ^ (-D))
    (hNarrowPos : ∀ X' : ℕ, 2 ≤ X' → ∀ E : Set (Option ℤ),
      let x : ℝ := (X' : ℝ) ^ (1 / α)
      pushforwardProb T ⌊x⌋ (Finset.Ico (X' : ℤ) (2 * (X' : ℤ))) (harmonicShellWeight X') E ≤
        C_H * pushforwardProb T ⌊x⌋ (suppS (x ^ α)) (wS (x ^ α)) E + C_TV * (Real.log x) ^ (-D))
    (hLateS : ∀ v : ℝ, 2 ≤ v → ∑ n ∈ suppS (v ^ (α ^ (2 : ℕ))),
      @ite ℝ (staysAbove T ⌊v⌋ ⌈C_step * Real.log v⌉₊ n) (Classical.propDecidable _)
        (wS (v ^ (α ^ (2 : ℕ))) n) 0 ≤ C_late * v ^ (-c_late))
    (hLateHPos : ∀ X' : ℕ, 2 ≤ X' →
      let x : ℝ := (X' : ℝ) ^ (1 / α)
      ∑ n ∈ Finset.Ico (X' : ℤ) (2 * (X' : ℤ)),
        @ite ℝ (staysAbove T ⌊x⌋ ⌈C_step * Real.log x⌉₊ n) (Classical.propDecidable _)
          (harmonicShellWeight X' n) 0 ≤ C_late * x ^ (-c_late)) :
    let C_dead : ℝ := max 2 (α ^ (2 : ℕ)) * lam⁻¹ + (Real.log 2)⁻¹ + (C_step + α) / (α - 1)
    ∃ K_δ : ℝ, 0 < K_δ ∧ ∀ (X Y : ℝ), 1 ≤ X → 1 ≤ Y →
      (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌈C_dead * Real.log (2 * X)⌉₊)
        (Classical.decPred _) (Finset.Icc (1 : ℤ) ⌊X⌋)).card : ℕ) : ℝ) ≤ K_δ * X * Y ^ (-δ) := by sorry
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
          C_exc * (X : ℝ) / N ^ d := by sorry
theorem thm1_complete_transport (T : ℤ → ℤ) (b L : ℕ) (hb : 2 ≤ b) (hL : 1 ≤ L) (hbL : b ∣ L) (a c : ℤ → ℤ) (ha_ne : ∀ x : ℤ, a x ≠ 0) (ha_cop : ∀ x : ℤ, Nat.gcd (a x).natAbs b = 1) (ha_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → a x = a y) (hc_per : ∀ x y : ℤ, x % (L : ℤ) = y % (L : ℤ) → c x = c y) (hT_aff : ∀ x : ℤ, T x * (b : ℤ) = a x * x + c x) {C : ℝ} (hC : 0 ≤ C) (hc_bd : ∀ x : ℤ, |(c x : ℝ)| ≤ C) (r : ℕ) (P : Fin r → ℕ) (hP : ∀ s : Fin r, 2 ≤ P s) (Amax : ℕ) (hAmax : 2 ≤ Amax) (ha_bd : ∀ x : ℤ, (a x).natAbs ≤ Amax) (ha_supp : ∀ x : ℤ, ∃ e : Fin r → ℕ, (a x).natAbs = ∏ s : Fin r, (P s) ^ (e s)) {lam t σ R : ℝ} (hlam : 0 < lam) (hlam_lt : lam < Real.log (b : ℝ)) (ht : 0 < t) (hσ : 0 < σ) (hR : 0 < R) (hContr :
      let M_t : (Fin L → ℝ) → (Fin L → ℝ) := fun w q =>
        ((1 : ℝ) / (b : ℝ)) * ∑ k : Fin b,
          ((|(a (q.val : ℤ) : ℝ)| / (b : ℝ)) ^ t) *
            w ⟨(T ((q.val : ℤ) + (k.val : ℤ) * (L : ℤ)) % (L : ℤ)).toNat % L,
              Nat.mod_lt _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hL)⟩
      ∃ j0 : ℕ, 1 ≤ j0 ∧ ∀ q : Fin L, (M_t^[j0] (fun _ => (1 : ℝ))) q < R ^ j0)
    (hSpec : Real.exp (t * lam) * R ≤ (b : ℝ) ^ (-σ)) :
    let μ10 : ℝ := (4 / 15 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 + (1 / 30 : ℝ) * Real.log 7 - Real.log 2
    (∃ K_1a : ℝ, 0 < K_1a ∧
      (∀ (X : ℕ), 1 ≤ X → ∀ (Y : ℝ), 1 ≤ Y →
        let Shell : Finset ℤ := Finset.Ico (X : ℤ) (2 * (X : ℤ)) ∪ Finset.Ioc (-(2 * (X : ℤ))) (-(X : ℤ))
        (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊) (Classical.decPred _) Shell).card : ℕ) : ℝ) ≤
          K_1a * (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * Y ^ (-σ)) ∧
      (∀ (X : ℕ), 1 ≤ X → ∀ (Y : ℝ), 1 ≤ Y →
        (((@Finset.filter ℤ (staysAbove T ⌊Y⌋ ⌊lam⁻¹ * Real.log (4 * (X : ℝ))⌋₊) (Classical.decPred _)
          (Finset.Ico (X : ℤ) (2 * (X : ℤ)))).card : ℕ) : ℝ) ≤
          K_1a * (1 + Real.log (X : ℝ)) ^ r * (X : ℝ) * Y ^ (-σ))) ∧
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
          C_exc * (X : ℝ) / N ^ d) := by sorry
theorem thm5b_concrete_slice_to_cumulative_composition {σ V a : ℝ} (hσ0 : 0 < σ) (hσ_le : σ ≤ (1 : ℝ) / 1000) (hV_tail : (943928 : ℝ) / 10 ^ 6 ≤ V) (ha_V : V + (4 : ℝ) / 10 ^ 9 ≤ a) (ha78 : (7 / 8 : ℝ) ≤ a) (ha944 : (94476 : ℝ) / 10 ^ 5 ≤ a) (ha_b1w : a ≤ (94995558 : ℝ) / 10 ^ 8) :
    let ε : ℝ := (1 : ℝ) / 10 ^ 7
    let τ : ℝ := (492 : ℝ) / 1000
    let β : ℝ := (508 : ℝ) / 1000
    let p : ℝ := Real.logb 3 2
    let S_diag : ℕ → Finset ℕ := fun k =>
      @Finset.filter ℕ (fun n => ∀ j : ℕ, 1 ≤ j → n ≤ T3^[j] n) (Classical.decPred _)
        (Finset.Ico (2 ^ k) (2 ^ (k + 1)))
    let S_tail : ℕ → Finset ℕ := fun k =>
      @Finset.filter ℕ (fun n => (1012 / 1000 : ℝ) * p * (k : ℝ) ≤ (T3OddCount k n : ℝ))
        (Classical.decPred _) (Finset.Ico (2 ^ k) (2 ^ (k + 1)))
    (∀ k : ℕ, ((S_tail k).card : ℝ) ≤ (2 : ℝ) ^ (((943928 : ℝ) / 10 ^ 6) * (k : ℝ))) ∧
    (∀ k : ℕ, 2 ^ 40 ≤ k → ((S_diag k).card : ℝ) ≤ (2 : ℝ) ^ (((94995558 : ℝ) / 10 ^ 8) * (k : ℝ))) ∧
    (∀ k : ℕ, 2 ^ 40 ≤ k →
      let m_k : ℕ := ⌊β * (k : ℝ)⌋₊
      let vm : ℝ := β * (k : ℝ) - (m_k : ℝ)
      let A12 : Finset ℕ :=
        @Finset.filter ℕ (fun n => ∀ i ≤ k + m_k, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ (3 : ℝ) ^ (T3OddCount i n))
          (Classical.decPred _) (Finset.Ico (2 ^ k) (2 ^ (k + 1)))
      let Slice : ℕ → ℕ → Finset ℕ := fun s sr =>
        let r_k : ℕ := ⌈(τ + ((s : ℝ) / (p * (k : ℝ)) - 1) + 3 * ε + σ) * (k : ℝ)⌉₊
        @Finset.filter ℕ (fun n => T3OddCount k n = s ∧ T3OddCount r_k n = sr)
          (Classical.decPred _) A12
      let f_k : ℕ → (Fin m_k → Bool) := fun n idx => decide (T3^[k + idx.val] n % 2 = 1)
      S_diag k ⊆ A12 ∧
      A12 ⊆ S_tail k ∪ (Finset.range (k + 1)).biUnion (fun s => (Finset.range (k + 1)).biUnion (fun sr => Slice s sr)) ∧
      (∀ s ≤ k, ∀ sr ≤ k, (s : ℝ) < (1012 / 1000 : ℝ) * p * (k : ℝ) → (Slice s sr).Nonempty →
        let d : ℝ := (s : ℝ) / (p * (k : ℝ)) - 1
        let ρ : ℝ := τ + d + 3 * ε + σ
        let r_k : ℕ := ⌈ρ * (k : ℝ)⌉₊
        let e : ℝ := (sr : ℝ) / (p * (k : ℝ)) - (r_k : ℝ) / (k : ℝ)
        let m2 : ℝ := p * (β - d - ε * (1 + β))
        (-ε ≤ d) ∧ d ≤ (12 : ℝ) / 1000 ∧ -ε ≤ e ∧ e ≤ 1 ∧
        (∀ n ∈ Slice s sr, m2 * (k : ℝ) - p * (1 - ε) * vm ≤ (T3OddCount m_k (T3^[k] n) : ℝ)) ∧
        (∀ x y : ℝ, 0 < x → x < 1 → 0 < y → y < 1 →
          ((Slice s sr).card : ℝ) ≤ (2 : ℝ) ^ (binaryTiltEnt (r_k : ℝ) (sr : ℝ) x +
            binaryTiltEnt ((k : ℝ) - (r_k : ℝ)) ((s : ℝ) - (sr : ℝ)) y)) ∧
        (∀ z2 : ℝ, (1 / 2 : ℝ) ≤ z2 → z2 < 1 →
          (((Slice s sr).image f_k).card : ℝ) ≤ (2 : ℝ) ^ binaryTiltEnt (m_k : ℝ) (m2 * (k : ℝ) - p * (1 - ε) * vm) z2))) ∧
    (∀ {ι : Type*} (Rects : Finset ι) (d0 d1 e0 e1 p0 p1 χ_r : ι → ℝ)
      (mx_r my_r mw1_r mw0_r mq_r mz2_r : ι → ℕ) (Ks : Finset ℕ),
      (∀ idx ∈ Rects,
        1 ≤ mx_r idx ∧ mx_r idx < 2 ^ 14 ∧
        1 ≤ my_r idx ∧ my_r idx < 2 ^ 14 ∧
        1 ≤ mw1_r idx ∧ mw1_r idx < 2 ^ 14 ∧
        1 ≤ mw0_r idx ∧ mw0_r idx < 2 ^ 14 ∧
        1 ≤ mq_r idx ∧ mq_r idx < 2 ^ 14 ∧
        2 ^ 13 ≤ mz2_r idx ∧ mz2_r idx < 2 ^ 14 ∧
        0 < χ_r idx ∧ χ_r idx < 1) →
      (∀ d e p' : ℝ,
        -ε ≤ d → d ≤ (12 : ℝ) / 1000 →
        -ε ≤ e → e ≤ 1 →
        (63092975 : ℝ) / 10 ^ 8 ≤ p' → p' ≤ (63092976 : ℝ) / 10 ^ 8 →
        ∃ idx ∈ Rects, d0 idx ≤ d ∧ d ≤ d1 idx ∧ e0 idx ≤ e ∧ e ≤ e1 idx ∧ p0 idx ≤ p' ∧ p' ≤ p1 idx) →
      (∀ idx ∈ Rects,
        let x : ℝ := (mx_r idx : ℝ) / (2 ^ 14 : ℝ)
        let y : ℝ := (my_r idx : ℝ) / (2 ^ 14 : ℝ)
        let w1 : ℝ := (mw1_r idx : ℝ) / (2 ^ 14 : ℝ)
        let w0 : ℝ := (mw0_r idx : ℝ) / (2 ^ 14 : ℝ)
        let q : ℝ := (mq_r idx : ℝ) / (2 ^ 14 : ℝ)
        let z2 : ℝ := (mz2_r idx : ℝ) / (2 ^ 14 : ℝ)
        let χ : ℝ := χ_r idx
        let U_fn : ℝ → ℝ → ℝ → ℝ := fun d e p' =>
          let ρ := τ + d + 3 * ε + σ
          let ℓ := 1 - ρ
          let A := p' * (ρ + e)
          let J := p' * (1 + d) - A
          binaryTiltEnt ρ A x + binaryTiltEnt ℓ J y
        let N_fn : ℝ → ℝ → ℝ → ℝ := fun d e p' =>
          let ρ := τ + d + 3 * ε + σ
          let ℓ := 1 - ρ
          let A := p' * (ρ + e)
          let J := p' * (1 + d) - A
          let t := χ * ℓ / 2
          U_fn d e p' + binaryTiltEnt J t w1 + binaryTiltEnt (ℓ - J) t w0 + max 0 (ρ + e - β) + ε
        let F_fn : ℝ → ℝ → ℝ → ℝ := fun d e p' =>
          let ρ := τ + d + 3 * ε + σ
          let ℓ := 1 - ρ
          let A := p' * (ρ + e)
          let J := p' * (1 + d) - A
          let t := χ * ℓ / 2
          2 * binaryTiltEnt ρ A x + 2 * t + binaryTiltEnt (ℓ - 2 * t) (J - t) q
        let M2_fn : ℝ → ℝ → ℝ → ℝ := fun d _e p' =>
          binaryTiltEnt β (p' * (β - d - ε * (1 + β))) z2
        (∀ (bd be bp : Bool),
          U_fn (if bd then d1 idx else d0 idx) (if be then e1 idx else e0 idx) (if bp then p1 idx else p0 idx) ≤ V) ∨
        (∀ (bd be bp : Bool),
          let dc := if bd then d1 idx else d0 idx
          let ec := if be then e1 idx else e0 idx
          let pc := if bp then p1 idx else p0 idx
          (N_fn dc ec pc + M2_fn dc ec pc) / 2 ≤ V ∧ (F_fn dc ec pc + M2_fn dc ec pc) / 2 ≤ V)) →
      (∀ (k : ℕ), 2 ^ 40 ≤ k →
        (∀ Ki ∈ Ks, k < Ki ∨ (150801 / 49597 : ℝ) * (Ki : ℝ) < (k : ℝ)) →
        ∀ (s sr : ℕ), s ≤ k → sr ≤ k → (s : ℝ) < (1012 / 1000 : ℝ) * p * (k : ℝ) →
        let m_k : ℕ := ⌊β * (k : ℝ)⌋₊
        let d : ℝ := (s : ℝ) / (p * (k : ℝ)) - 1
        let ρ : ℝ := τ + d + 3 * ε + σ
        let r_k : ℕ := ⌈ρ * (k : ℝ)⌉₊
        let e : ℝ := (sr : ℝ) / (p * (k : ℝ)) - (r_k : ℝ) / (k : ℝ)
        let L_k : ℝ := (k : ℝ) - (r_k : ℝ)
        let j_k : ℝ := (s : ℝ) - (sr : ℝ)
        let A12 : Finset ℕ :=
          @Finset.filter ℕ (fun n => ∀ i ≤ k + m_k, (2 : ℝ) ^ ((1 - ε) * (i : ℝ)) ≤ (3 : ℝ) ^ (T3OddCount i n))
            (Classical.decPred _) (Finset.Ico (2 ^ k) (2 ^ (k + 1)))
        let Slice : Finset ℕ :=
          @Finset.filter ℕ (fun n => T3OddCount k n = s ∧ T3OddCount r_k n = sr)
            (Classical.decPred _) A12
        let f_k : ℕ → (Fin m_k → Bool) := fun n idx => decide (T3^[k + idx.val] n % 2 = 1)
        ∀ idx ∈ Rects,
          d0 idx ≤ d → d ≤ d1 idx → e0 idx ≤ e → e ≤ e1 idx → p0 idx ≤ p → p ≤ p1 idx →
          let x : ℝ := (mx_r idx : ℝ) / (2 ^ 14 : ℝ)
          let y : ℝ := (my_r idx : ℝ) / (2 ^ 14 : ℝ)
          let w1 : ℝ := (mw1_r idx : ℝ) / (2 ^ 14 : ℝ)
          let w0 : ℝ := (mw0_r idx : ℝ) / (2 ^ 14 : ℝ)
          let q : ℝ := (mq_r idx : ℝ) / (2 ^ 14 : ℝ)
          let χ : ℝ := χ_r idx
          let t : ℝ := χ * (1 - ρ) / 2
          (collisionCount Slice f_k : ℝ) ≤
            13 * ((k + 1 : ℕ) : ℝ) ^ 2 *
              (2 : ℝ) ^ (binaryTiltEnt (r_k : ℝ) (sr : ℝ) x + binaryTiltEnt L_k j_k y +
                binaryTiltEnt j_k (t * (k : ℝ)) w1 + binaryTiltEnt (L_k - j_k) (t * (k : ℝ)) w0 +
                (max 0 (ρ + e - β) + ε) * (k : ℝ) + 70) +
            (2 : ℝ) ^ (2 * binaryTiltEnt (r_k : ℝ) (sr : ℝ) x + binaryTiltEnt L_k j_k q + 63) *
              (2 * Real.sqrt (q * (1 - q))) ^ (χ * L_k)) →
      (∀ k : ℕ, 2 ^ 40 ≤ k →
        (∀ Ki ∈ Ks, k < Ki ∨ (150801 / 49597 : ℝ) * (Ki : ℝ) < (k : ℝ)) →
        ((S_diag k).card : ℝ) ≤ (2 : ℝ) ^ (a * (k : ℝ))) ∧
      (∀ X : ℝ, (2 : ℝ) ^ (2 * 2 ^ 40) ≤ X →
        (∀ Ki ∈ Ks, X < (2 : ℝ) ^ Ki ∨ (2 : ℝ) ^ ((306 / 100 : ℝ) * (Ki : ℝ)) < X) →
        (((@Finset.filter ℕ (fun n => ∀ j : ℕ, 1 ≤ j → n ≤ T3^[j] n) (Classical.decPred _)
          (Finset.Icc 1 ⌊X⌋₊)).card : ℕ) : ℝ) < 5 * X ^ a)) := by sorry
end CollatzBarriers

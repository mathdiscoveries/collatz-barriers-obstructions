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
# Unified Core Definitions for `CollatzBarriers`

Parallel definition module mirroring the imports, section scope, and all 77 public definitions
and inductives of `Challenge.lean` in the same order (matching `Challenge.lean`'s definition
blocks after comments and whitespace are removed, and checked for kernel-`Expr` agreement across
110 definition comparisons in `CollatzBarriers/receipt.json`) for Palomar Comparator verification.

Generated and checked by AI systems.
-/

@[expose] public section

namespace CollatzBarriers

/-! ## Core Definitions -/

/-- Binary entropy function `H_2(p) = -p log_2 p - (1 - p) log_2 (1 - p)`. -/
noncomputable def binaryEntropy (p : ℝ) : ℝ :=
  -(p * Real.logb 2 p + (1 - p) * Real.logb 2 (1 - p))

/-- Odd digits `(5, 1, 7, 3, 9)` indexed by residue modulo 5. -/
def decDigit (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 5 | 1 => 1 | 2 => 7 | 3 => 3 | _ => 9

/-- Even 5-chart decimal transition `c ↦ 3c mod 5`. -/
def decEvenChart (c : Fin 5) : Fin 5 := ⟨(3 * c.val) % 5, Nat.mod_lt _ (Nat.zero_lt_succ 4)⟩

/-- Odd 5-chart decimal transition `c ↦ 3(d_c c + 1) mod 5`. -/
def decOddChart (c : Fin 5) : Fin 5 := ⟨(3 * (decDigit c * c.val + 1)) % 5, Nat.mod_lt _ (Nat.zero_lt_succ 4)⟩

/-- Positive integer test vector (scaled by `10^10`) at `t = 27 / 250`: each of its 5 chart row ratios is at most `R = barrierRNum / barrierRDen`; it is not an exact Perron eigenvector. -/
def barrierVec (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 10000000000
  | 1 => 8404487576
  | 2 => 9658108510
  | 3 => 9646266837
  | _ => 9458029208

/-- Exact `10^{10}`-scaled ceilings of `(d_c / 2)^{27 / 250}`. -/
def barrierCeil10 (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 11040214744
  | 1 => 9278734765
  | 2 => 11448783658
  | 3 => 10447631737
  | _ => 11763781559

/-- Numerator of `R`, a certified upper bound on every 5-chart row ratio of `barrierVec`. -/
def barrierRNum : ℕ := 4811771190836044491

/-- Denominator of `R`, a certified upper bound on every 5-chart row ratio of `barrierVec`. -/
def barrierRDen : ℕ := 4829054255000000000

/-- Stationary 5-chart weights `π_c · 15 = (5, 3, 1, 4, 2)` for the decimal Markov chain. -/
def decStationaryNum (c : Fin 5) : ℕ :=
  match c.val with
  | 0 => 5 | 1 => 3 | 2 => 1 | 3 => 4 | _ => 2

/-- Edge-supported 5-chart reverse transition kernel `P^*(u, s)`: equals `π_s / (2 π_u)`
when `s` transitions to `u` under `decEvenChart` or `decOddChart`, and `0` on non-edges. -/
def decReverseKernel (u s : Fin 5) : ℚ :=
  if decEvenChart s = u ∨ decOddChart s = u then
    (decStationaryNum s : ℚ) / (2 * (decStationaryNum u : ℚ))
  else 0

/-- Admissibility of a length-`n` reverse chart path `u : Fin (n + 1) → Fin 5`: every step
`u_i → u_{i+1}` reverses an actual edge of the 5-chart decimal Markov chain. -/
def decReversePathAdmissible (n : ℕ) (u : Fin (n + 1) → Fin 5) : Prop :=
  ∀ i : Fin n, decEvenChart (u i.succ) = u i.castSucc ∨ decOddChart (u i.succ) = u i.castSucc

/-- Fiber of `A` over residue `s` under `f`. -/
def fiberOf {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) (s : β) : Finset α :=
  A.filter (fun x => f x = s)

/-- Ordered collision count `C_2(A, f) = ∑_{s ∈ image f A} |fiber(s)|^2`. -/
def collisionCount {α β : Type*} [DecidableEq β] (A : Finset α) (f : α → β) : ℕ :=
  ∑ s ∈ A.image f, (fiberOf A f s).card ^ 2

/-- Classical Collatz shortcut map `T_3`. -/
def T3 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Decimal Ouroboros shortcut map `T_10`. -/
def T10 (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else ((n % 10) * n + 1) / 2

/-- Recursive spine index `t_{j+1} = ⌊3 t_j / 2⌋` starting from `t_0`. -/
def spineT (t0 : ℕ) : ℕ → ℕ
  | 0 => t0
  | j + 1 => (3 * spineT t0 j) / 2

/-- Explicit sparse-edit escape spine `s_j = 1680 · t_j + 1365`. -/
def spineS (t0 j : ℕ) : ℕ :=
  1680 * spineT t0 j + 1365

/-- One affine-word transition step on `(chart, multiplier_product, additive_numerator)`. -/
def decAffineStep (st : Fin 5 × ℕ × ℕ) (bit : Bool) (j : ℕ) : Fin 5 × ℕ × ℕ :=
  if bit then
    (decOddChart st.1, st.2.1 * decDigit st.1, decDigit st.1 * st.2.2 + 2 ^ j)
  else
    (decEvenChart st.1, st.2.1, st.2.2)

/-- Recursive evaluator for `decAffineWord` starting at bit index `j`. -/
def decAffineWordAux (j : ℕ) (st : Fin 5 × ℕ × ℕ) : List Bool → Fin 5 × ℕ × ℕ
  | [] => st
  | b :: bs => decAffineWordAux (j + 1) (decAffineStep st b j) bs

/-- Exact `(end_chart, multiplier_product, additive_numerator)` of a bit word from chart `s0`. -/
def decAffineWord (s0 : Fin 5) (w : List Bool) : Fin 5 × ℕ × ℕ :=
  decAffineWordAux 0 (s0, 1, 0) w

/-- First 9-step non-alignment loop word (`...011...`) for each decimal chart `s ∈ Fin 5`. -/
def decLoopWordA (s : Fin 5) : List Bool :=
  match s.val with
  | 0 => [false, false, false, false, false, false, false, true, true]
  | 1 => [false, true, false, true, true, true, false, false, false]
  | 2 => [true, false, false, false, true, true, true, false, false]
  | 3 => [true, false, false, false, false, false, true, true, true]
  | _ => [false, true, false, false, false, true, true, true, false]

/-- Second 9-step non-alignment loop word (`...110...`) for each decimal chart `s ∈ Fin 5`. -/
def decLoopWordB (s : Fin 5) : List Bool :=
  match s.val with
  | 0 => [false, false, false, false, false, false, true, true, false]
  | 1 => [false, true, true, true, false, true, false, false, false]
  | 2 => [true, false, false, true, true, false, true, false, false]
  | 3 => [true, false, false, false, false, true, true, false, true]
  | _ => [false, true, false, false, true, true, false, true, false]

/-- Baseline 9-step loop word (`...000...`) for each chart `s ∈ Fin 5`; words A and B have 15 times its product. -/
def decLoopWord0 (s : Fin 5) : List Bool :=
  match s.val with
  | 0 => [false, false, false, false, false, false, false, false, false]
  | 1 => [false, true, false, false, false, true, false, false, false]
  | 2 => [true, false, false, false, false, false, true, false, false]
  | 3 => [true, false, false, false, false, false, false, false, true]
  | _ => [false, true, false, false, false, false, false, true, false]

/-- Common multiplier product `(15, 225, 525, 225, 525)` of the 9-step loop words A and B. -/
def decLoopProd (s : Fin 5) : ℕ :=
  match s.val with
  | 0 => 15 | 1 => 225 | 2 => 525 | 3 => 225 | _ => 525

/-- Additive difference `Δ_s = (320, 100, 200, 800, 400)`, word A minus word B, of the 9-step loops. -/
def decLoopDelta (s : Fin 5) : ℕ :=
  match s.val with
  | 0 => 320 | 1 => 100 | 2 => 200 | 3 => 800 | _ => 400

/-- First retained valuation `v ≥ 1` satisfying `h + 4v - 7 ≥ 0`. -/
def cap24FirstV (h : Fin 25) : ℕ := max 1 ((10 - h.val) / 4)

/-- Updated height reserve `h' = min(24, max(0, h + 4v - 7))` as an element of `Fin 25`. -/
def cap24NextH (h : Fin 25) (v : ℕ) : Fin 25 :=
  ⟨min 24 (h.val + 4 * v - 7), Nat.lt_succ_of_le (Nat.min_le_left 24 _)⟩

/-- Symmetric Dirichlet kernel `D_N(z) = ∑_{a = -N}^N exp(2 π i a z)`. -/
noncomputable def dirichletKernel (N : ℕ) (z : ℝ) : ℂ :=
  ∑ a ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
    Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I)

/-- Nonnegative Fejér kernel `F_M(z) = (1 / M) ‖∑_{a < M} exp(2 π i a z)‖^2`. -/
noncomputable def fejerKernel (M : ℕ) (z : ℝ) : ℝ :=
  (1 / (M : ℝ)) *
    ‖∑ a ∈ Finset.range M, Complex.exp (2 * Real.pi * (a : ℂ) * (z : ℂ) * Complex.I)‖ ^ 2

/-- Finite discrete Fourier transform on `Fin m`:
`finDFT m g ξ = ∑ x : Fin m, g(x) · exp(-2 π i x ξ / m)`. -/
noncomputable def finDFT (m : ℕ) (g : Fin m → ℝ) (ξ : Fin m) : ℂ :=
  ∑ x : Fin m, (g x : ℂ) *
    Complex.exp (-(2 * Real.pi * ((x.val * ξ.val : ℕ) : ℂ) / (m : ℂ) * Complex.I))

/-- Dyadic triangular Fejér coefficients
`c_N(a) = 10 ∑_{j = 0}^{⌊log_2(N+1)⌋} max(0, 1 - |a| / 2^j)` on `a : ℤ`. -/
noncomputable def dyadicFejerCoeff (N : ℕ) (a : ℤ) : ℝ :=
  10 * ∑ j ∈ Finset.range (Nat.log 2 (N + 1) + 1),
    max 0 (1 - ((|a| : ℤ) : ℝ) / ((2 : ℝ) ^ j))

/-- Rational-shift overlap weight on `ℤ / 2^k ℤ` (Paper 4, Thm 14(c)):
`W(h) = #{(t, n) ∈ ℤ² : |t| ≤ T, t P / D - R ≤ n ≤ t P / D + R, n ≡ h (mod 2^k)}`. -/
noncomputable def rationalShiftWeight (k : ℕ) (P : ℤ) (D T : ℕ) (R : ℝ)
    (h : Fin (2 ^ k)) : ℝ :=
  ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ),
    ((Finset.filter (fun n : ℤ => n % (2 : ℤ) ^ k = (h.val : ℤ))
      (Finset.Icc ⌈((P * t : ℤ) : ℝ) / (D : ℝ) - R⌉
        ⌊((P * t : ℤ) : ℝ) / (D : ℝ) + R⌋)).card : ℝ)

/-- Dyadic Fejér majorant weight of `rationalShiftWeight`: with `v = D n - P t`,
`W'(h) = ∑_{|t| ≤ T} ∑_{|v| ≤ V} [D ∣ v + P t, (v + P t) / D ≡ h (mod 2^k)] c_T(t) c_V(v)`. -/
noncomputable def rationalShiftMajorant (k : ℕ) (P : ℤ) (D T V : ℕ)
    (h : Fin (2 ^ k)) : ℝ :=
  ∑ t ∈ Finset.Icc (-(T : ℤ)) (T : ℤ), ∑ v ∈ Finset.Icc (-(V : ℤ)) (V : ℤ),
    if (D : ℤ) ∣ v + P * t ∧ ((v + P * t) / (D : ℤ)) % (2 : ℤ) ^ k = (h.val : ℤ) then
      dyadicFejerCoeff T t * dyadicFejerCoeff V v
    else 0

/-- Seven-letter ASCII alphabet `{a, b, c, d, e, f, g}` of the avoid-five mixed binary-ternary SRS `AF`. -/
inductive AFSym : Type
  | a | b | c | d | e | f | g

/-- Mixed-radix digit action of a single symbol in `AF`. -/
def afStepVal (v : ℕ) : AFSym → ℕ
  | .a => 2 * v
  | .b => 2 * v + 1
  | .e => 3 * v
  | .f => 3 * v + 1
  | .g => 3 * v + 2
  | .c => v
  | .d => v

/-- Mixed-radix integer denotation of a symbol list starting from accumulator `v`. -/
def afDecodeBody (v : ℕ) : List AFSym → ℕ
  | [] => v
  | s :: rest => afDecodeBody (afStepVal v s) rest

/-- Partial avoid-five decimal Ouroboros integer map `f_AF`. -/
def afMap (z : ℕ) : Option ℕ :=
  if z = 0 then some 0
  else if z % 2 = 0 then some (z / 2)
  else if z % 8 = 7 then some ((9 * z + 1) / 8)
  else if z % 16 = 3 then some ((z - 3) / 16)
  else none

/-- Binary-digit predicate (`a` or `b`). -/
def afIsBin : AFSym → Bool
  | .a => true
  | .b => true
  | _ => false

/-- Ternary-digit predicate (`e`, `f`, or `g`). -/
def afIsTern : AFSym → Bool
  | .e => true
  | .f => true
  | .g => true
  | _ => false

/-- Count of binary symbols (`a, b`) in a word. -/
def afCountBin : List AFSym → ℕ
  | [] => 0
  | s :: rest => (if afIsBin s then 1 else 0) + afCountBin rest

/-- Count of ternary symbols (`e, f, g`) in a word. -/
def afCountTern : List AFSym → ℕ
  | [] => 0
  | s :: rest => (if afIsTern s then 1 else 0) + afCountTern rest

/-- Number of `(binary before ternary)` symbol inversions in a word. -/
def afBinTernInversions : List AFSym → ℕ
  | [] => 0
  | s :: rest => (if afIsBin s then afCountTern rest else 0) + afBinTernInversions rest

/-- Auxiliary mixed-radix carry rules 4–9 of `AF`. -/
def afCarryRules : List (List AFSym × List AFSym) :=
  [ ([.a, .e], [.e, .a]),
    ([.a, .f], [.e, .b]),
    ([.a, .g], [.f, .a]),
    ([.b, .e], [.f, .b]),
    ([.b, .f], [.g, .a]),
    ([.b, .g], [.g, .b]) ]

/-- Leading ternary normalization rules 10–12 of `AF`. -/
def afLeadRules : List (List AFSym × List AFSym) :=
  [ ([.c, .e], [.c, .b]),
    ([.c, .f], [.c, .a, .a]),
    ([.c, .g], [.c, .a, .b]) ]

/-- Bounded search for a spine index `j ≤ bound` with `spineS t0 j = n`. -/
def findSpineIndexAux (t0 n : ℕ) : ℕ → Option ℕ
  | 0 => if spineS t0 0 = n then some 0 else none
  | j + 1 => if spineS t0 (j + 1) = n then some (j + 1) else findSpineIndexAux t0 n j

/-- Explicit exponent-1 comparison map (Paper 4, Thm. 8): advances each spine point
`spineS t0 j ↦ spineS t0 (j + 1)`, halves even integers, and sends all other odd integers to `1`. -/
def spineComparisonMap (t0 n : ℕ) : ℕ :=
  match findSpineIndexAux t0 n n with
  | some j => spineS t0 (j + 1)
  | none => if n % 2 = 0 then n / 2 else 1

/-- Child residue modulo `3^k` of a lift `x : Fin (3 * 3^k)` at valuation `v`. -/
def cap24LiftChild (k v : ℕ) (x : Fin (3 * 3 ^ k)) : Fin (3 ^ k) :=
  ⟨((2 ^ v * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩

/-- Eligibility of lift `x : Fin (3 * 3^k)` at valuation `v`: `2^v x ≡ 1 (mod 3)` and
`(2^v x - 1) / 3` is a unit modulo `3`. -/
def cap24LiftEligible (k v : ℕ) (x : Fin (3 * 3 ^ k)) : Bool :=
  (2 ^ v * x.val) % 3 == 1 && ((2 ^ v * x.val - 1) / 3) % 3 != 0

/-- One step in the 5-chart decimal Markov chain: `false` takes `decEvenChart`, `true` takes `decOddChart`. -/
def decStepChart (s : Fin 5) (b : Bool) : Fin 5 :=
  if b then decOddChart s else decEvenChart s

/-- Ending chart of a bit word starting from chart `s` in the 5-chart decimal chain. -/
def decWalkEnd (s : Fin 5) : List Bool → Fin 5
  | [] => s
  | b :: bs => decWalkEnd (decStepChart s b) bs

/-- Number of times a bit word starting from chart `s` traverses the directed edge `(u, b)`. -/
def decWalkEdgeCount (s u : Fin 5) (b : Bool) : List Bool → ℕ
  | [] => 0
  | b' :: bs =>
      (if s = u ∧ b' = b then 1 else 0) + decWalkEdgeCount (decStepChart s b') u b bs

/-- Fixed spanning in-tree exit bit to chart `0` on `Fin 5`: `4 → 2 → 1 → 3 → 0`
(even edges at `4, 2, 1`, odd edge at `3`). -/
def decTreeBit (s : Fin 5) : Bool :=
  if s.val = 3 then true else false

/-- Dynamic rules 1–3 of the avoid-five SRS `AF`. -/
def afDynRules : List (List AFSym × List AFSym) :=
  [ ([.a, .d], [.d]),
    ([.b, .b, .b, .d], [.g, .g, .d]),
    ([.a, .a, .b, .b, .d], [.d]) ]

/-- Complete 12-rule avoid-five SRS `AF` (rules 1–3 dynamic, 4–9 carry, 10–12 leading). -/
def afAllRules : List (List AFSym × List AFSym) :=
  afDynRules ++ afCarryRules ++ afLeadRules

/-- One-step string rewriting relation under rule list `rules`. -/
def afStepBy (rules : List (List AFSym × List AFSym)) (w₁ w₂ : List AFSym) : Prop :=
  ∃ r ∈ rules, ∃ pre suf : List AFSym, w₁ = pre ++ r.1 ++ suf ∧ w₂ = pre ++ r.2 ++ suf

/-- Digit predicate (`a, b, e, f, g` are digits; `c, d` are boundary markers). -/
def afIsDigit : AFSym → Bool
  | .c => false
  | .d => false
  | _ => true

/-- Well-formed word of `AF`: `c · body · d` where `body` consists solely of digits. -/
def afWellFormed (w : List AFSym) : Prop :=
  ∃ body : List AFSym, (∀ s ∈ body, afIsDigit s = true) ∧ w = .c :: body ++ [.d]

/-- Structural fuel helper building the canonical binary digit body of `z ≥ 1`. -/
def afBinDigitsAux : ℕ → ℕ → List AFSym
  | 0, _ => []
  | fuel + 1, z =>
      if z ≤ 1 then []
      else afBinDigitsAux fuel (z / 2) ++ [if z % 2 = 0 then .a else .b]

/-- Canonical binary digit body of `z ≥ 1` (`afDecodeBody 1 (afBinDigits z) = z`). -/
def afBinDigits (z : ℕ) : List AFSym :=
  afBinDigitsAux z z

/-- Canonical binary well-formed word `c · bin(z) · d` of `z ≥ 1` in `AF`. -/
def afBinWord (z : ℕ) : List AFSym :=
  .c :: afBinDigits z ++ [.d]

/-- First-landing map `H_x(n)` into `([-x, x] ∩ ℤ) ∪ {∂}` (`none` is the cemetery `∂`):
returns `some (T^[j] n)` at the least `j` with `|T^[j] n| ≤ x`, or `none` if none exists. -/
noncomputable def firstLanding (T : ℤ → ℤ) (x : ℤ) (n : ℤ) : Option ℤ :=
  @dite (Option ℤ) (∃ j : ℕ, |T^[j] n| ≤ x) (Classical.propDecidable _)
    (fun h => some (T^[@Nat.find (fun j : ℕ => |T^[j] n| ≤ x) (Classical.decPred _) h] n))
    (fun _ => none)

/-- Pushforward mass `(H_x μ)(E)` of a finitely supported weight `w` on `supp : Finset ℤ` under `firstLanding T x`,
for any endpoint set `E : Set (Option ℤ)` (may contain `none`); a probability when `w ≥ 0` has total mass one. -/
noncomputable def pushforwardProb (T : ℤ → ℤ) (x : ℤ) (supp : Finset ℤ) (w : ℤ → ℝ)
    (E : Set (Option ℤ)) : ℝ :=
  ∑ n ∈ supp, @ite ℝ (firstLanding T x n ∈ E) (Classical.propDecidable _) (w n) 0

/-- Orbit staying strictly above height `Y` through step `t`: `∀ j ≤ t, Y < |T^[j] n|`. -/
def staysAbove (T : ℤ → ℤ) (Y : ℤ) (t : ℕ) (n : ℤ) : Prop :=
  ∀ j ≤ t, Y < |T^[j] n|

/-- Normalized harmonic shell weight proportional to `1 / n` on `[X, 2X)`. -/
noncomputable def harmonicShellWeight (X : ℕ) (n : ℤ) : ℝ :=
  (1 / (n : ℝ)) / (∑ m ∈ Finset.Ico (X : ℤ) (2 * (X : ℤ)), (1 / (m : ℝ)))

/-- Fuel-bounded odd-part helper dividing out factors of `2`. -/
def oddPartAux : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n => if n % 2 = 0 then oddPartAux fuel (n / 2) else n

/-- Odd part of a natural number `n` (`oddPart 0 = 0`, `oddPart (2^v * x) = x` for odd `x`). -/
def oddPart (n : ℕ) : ℕ :=
  oddPartAux n n

/-- Odd-accelerated Collatz map `U(x) = oddPart (3x + 1)`. -/
def collatzOddAccel (x : ℕ) : ℕ :=
  oddPart (3 * x + 1)

/-- Reserve-free inverse transfer operator `(P_s W)(x)` on `Fin (3 * 3^k)`:
`∑_{v ≥ 1, 2^v x ≡ 1 (mod 3)} (3 / 2^v)^s W((2^v x - 1)/3 mod 3^k)`. -/
noncomputable def unrestrictedOp (k : ℕ) (s : ℝ) (W : Fin (3 ^ k) → ℝ)
    (x : Fin (3 * 3 ^ k)) : ℝ :=
  ∑' j : ℕ,
    let v := j + 1
    if (2 ^ v * x.val) % 3 = 1 then
      ((3 : ℝ) / (2 : ℝ) ^ v) ^ s *
        W ⟨((2 ^ v * x.val - 1) / 3) % 3 ^ k, Nat.mod_lt _ (Nat.pow_pos (Nat.zero_lt_succ 2))⟩
    else 0

/-- Minimum attained value `m(n) = min_{k ≥ 0} T^[k] n` along a `ℕ`-valued orbit. -/
noncomputable def orbitMin (T : ℕ → ℕ) (n : ℕ) : ℕ :=
  @Nat.find (fun m : ℕ => ∃ k : ℕ, T^[k] n = m) (Classical.decPred _) ⟨n, 0, rfl⟩

/-- Cumulative log-base-2 multiplier surplus `S_n = ∑ log_2(m_i / 2)` along a 5-chart
decimal parity word starting from chart `s`. -/
noncomputable def decWordSurplus (s : Fin 5) : List Bool → ℝ
  | [] => 0
  | b :: bs =>
      (if b then Real.logb 2 ((decDigit s : ℝ) / 2) else -1) +
        decWordSurplus (decStepChart s b) bs

/-- Exact numerator multiplier product `D_n = ∏_{b_i = true} d_{s_i}` along a 5-chart
decimal parity word starting from chart `s`. -/
def decWordProd (s : Fin 5) : List Bool → ℕ
  | [] => 1
  | b :: bs =>
      (if b then decDigit s else 1) * decWordProd (decStepChart s b) bs

/-- Odd-accelerated decimal Ouroboros map `U_10(x) = oddPart ((x % 10) * x + 1)`. -/
def decOddAccel (x : ℕ) : ℕ :=
  oddPart ((x % 10) * x + 1)

/-- Signed integer lift of the classical Collatz shortcut map `T_3`:
`n / 2` for even `n`, `(3 n + 1) / 2` for odd `n` (agrees with `T3` on `ℕ`). -/
def T3Int (n : ℤ) : ℤ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- Signed integer lift of the decimal Ouroboros shortcut map `T_10`:
`n / 2` for even `n`, `((n % 10) * n + 1) / 2` for odd `n` (agrees with `T10` on `ℕ`). -/
def T10Int (n : ℤ) : ℤ :=
  if n % 2 = 0 then n / 2 else ((n % 10) * n + 1) / 2

/-- Affine binary tilt entropy `B(a, j; z) = -j log_2 z - (a - j) log_2 (1 - z)`
used in the classical two-window shell-rounding audit (Paper 4, Theorem 5(b)). -/
noncomputable def binaryTiltEnt (a j z : ℝ) : ℝ :=
  -j * Real.logb 2 z - (a - j) * Real.logb 2 (1 - z)

/-- Number of odd steps `s_i(n) = #{t < i : T_3^[t](n) is odd}` along the first `i`
iterates of `T_3` starting from `n` (Paper 4, Theorem 5(b)). -/
def T3OddCount (i n : ℕ) : ℕ :=
  ((Finset.range i).filter (fun t => T3^[t] n % 2 = 1)).card

/-- Exponent `u_p(i)` of `p` in the `i`-step decimal multiplier product `D_i(n)` along `T_10`:
counts steps `t < i` with odd `x = T_10^[t](n)` weighted by `v_p(x % 10)`
(`2` at digit `9` for `p = 3`, `1` at digit `p` for `p ∈ {3, 5, 7}`, `0` otherwise). -/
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

end CollatzBarriers

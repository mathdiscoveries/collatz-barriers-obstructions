/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import CollatzBarriers

/-!
# Palomar Solution: Collatz & Ouroboros Transport, Band Transfer, and Structural Barriers

Re-exports `CollatzBarriers`: its 99 public pure-kernel declarations, of which the 79 compared
declarations (63 core, 12 aux, 4 numeric in `comparator-roles.json`, separating theorem claims
from numerical checks) match `Challenge.lean` and 20 are library-only declarations not in
`Challenge.lean` (10 unnumbered numerical checks, 3 companion arithmetic/witness lemmas,
`decimal_perron_tilt_to_words_and_deadline_wall` superseded in `Challenge.lean` by the
unconditional `decimal_unconditional_perron_deadline_wall`, and 6 supporting library-only
theorems from `Thm1Resolvent`, `Thm1AzumaClock`, and `Thm5ConcreteSlices`).
Generated and checked by AI systems. No human mathematician has yet refereed the proof.
-/

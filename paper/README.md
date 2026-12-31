# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact-arithmetic verifier and emitter for Paper 4 (Draft 8). | Sections 1, 4, 7 | 1 s |
| `paper/ouropen_emit.py` | Record computed values for the paper. | not named in the text | used by `compute.py` |
| `paper/recompute.py` | Standalone exact-arithmetic verifier for Paper 4 (Draft 8). | Sections 1, 3, 4, 7 | not run for this page |
| `paper/verify_transport.c` | verify_transport.c | Sections 1, 3, 4, 7 | not run for this page |

## What rests on a program

Programs may also serve as cross-checks. A cross-check repeats a result established independently.

| Statement | Proof and assumptions | Program and role |
| --- | --- | --- |
| Thm. 1: (a) unconditional resolvent finite-scale descent on signed and positive shells for integer X >= 1, real Y >= 1; (b) conditional on one-sided positive-shell or signed-shell (T), uniform fixed-height bound <= K_delta X Y^{-delta} for real X, Y >= 1; (c) unconditional decimal T_10 natural-density descent on (X, 2X] to moving target y = (log n)^290 with overshoot [y/4, y], O(sqrt(N log N)) trajectory, and centered clock (log n - 290 log log n)/\|mu\| | Lean proof assuming Smooth first-landing transport (T) in Part (b) Lean 4 pure kernel + Mathlib v4.35.0; Parts (a) and (c) are unconditional (no manual test vector v and no external hAzuma hypothesis); Part (b) is conditional only on its respective positive-shell or signed-shell one-sided (T) input (U1). Intermediate record-fiber bounds are proved in C75 (thm1a_resolvent_finite_scale_bound) and C4-C6, and global spectral pressure minimization sigma_10 = -log_2 rho >= -log_2 R > 0.00517263 is proved unconditionally in C68 (decimal_unconditional_perron_deadline_wall). | none named |
| Thm. 5: (a) conditional on input (T) and the inherited shell input \|A12(k)\| <= 2^{(1-g)k+o(k)} with g > h > 0, #{n <= X : tau_Y(n) > ceil(C_h log 2X)} <= K_h X Y^{-h} for h in {0.055, 0.05524, 0.0052334}, effective C_h and ineffective K_h; (b) 128-bit C11 shell-rounding audit (165 wide, 1,171 tight rectangles) giving N_T <= 5 X^a for X >= 2^(2^41) outside the exceptional bands | Written proof. Partial Lean result: `CollatzBarriers.thm5a_concrete_T3_T10_two_window_transfer, CollatzBarriers.thm5b_concrete_slice_to_cumulative_composition, CollatzBarriers.thm5b_classical_shell_and_cumulative_reduction`. Part (a) is proved in Lean 4 concretely for T_3 and T_10 conditional on the atomic Subspace shell input \|A_12(l)\| <= C_1 2^((1-g')l) (U2, ineffective k_0) and one-sided (T) + smooth-source bounds (U1). Part (b) proves the concrete high-product tail, one-window bad-shell bound, (s, s_r) slice construction/coverage, menu cutoff transfer, direct/menu tilt caps, 8-corner reduction, and direct S(k) = \|S_diag(k)\| cumulative assembly to N_T(X) < 5 X^a in pure-kernel Lean 4 (C79), leaving only the 128-bit C11 1,336-rectangle cover and Paper 1's finite-sample collision bound outside Lean (U3); recompute.py replays closed arithmetic only. | `paper/recompute.py`, not run for this page; `recompute.out` is what it printed in an earlier run (Exact-arithmetic replay of the closed arithmetic behind Theorems 1, 5, 11 and 14; not a certificate for their heavy computations.) |
| Thm. 11: Q = 3^14 height-reserve certificate (cap 24) for s = 7/8 and the first-value count for M >= 10, X >= 16M+5; cap-24 ceiling 135/139 and unrestricted ceiling 1 - 1/(48 k 3^k), both on the certificate method; decimal 93/80 bound and the s = 1247/2500 criterion | Written proof. Partial Lean result: `CollatzBarriers.cap24_tree_count_from_row_inequalities, CollatzBarriers.classical_reserve_first_entry_and_dyadic_moment_iff, CollatzBarriers.cap24_shared_lift_projection_forces_zero_135_139, CollatzBarriers.unrestricted_operator_ceiling, CollatzBarriers.decimal_escape_first_moment_ge_93_80, CollatzBarriers.decimal_tree_count_from_row_inequalities`. The numerical specializations assume the two exact integer height-reserve tables (79,716,150-state classical and 771,750-state decimal, U4). Lean 4 proves the conditional first-entry bounds and moment criteria, both unconditional ceilings (cap-24 135/139 and reserve-free 1 - 1/(48 k 3^k) for s > 0), and the unconditional decimal 93/80 truncated-excess first moment bound. The decimal criterion in Lean concerns uniformly bounded orbit minima. The step to finitely many attracting cycles is written. | `paper/recompute.py`, not run for this page; `recompute.out` is what it printed in an earlier run (Exact-arithmetic replay of the closed arithmetic behind Theorems 1, 5, 11 and 14; not a certificate for their heavy computations.) |
| Thm. 14: (a) symbolic window entropy and the deadline wall; (b) conditioning budget d > 1.3293 / 1.4027, a budget, not a necessity theorem; (c) dyadic Fejer equivalence S <= A <= 100 J_T J_V S (full Lean 4); (d) on well-formed words AF terminates iff every positive integer reaches 1 or an odd multiple of 5 under T_10 (finite rewriting semantics proved in Lean 4), paired with 114 CaDiCaL 1.9.5 solver-reported UNSAT cells | Written proof. Partial Lean result: `CollatzBarriers.classical_symbolic_entropy_and_deadline_wall, CollatzBarriers.decimal_unconditional_perron_deadline_wall, CollatzBarriers.failed_stage_division_budget, CollatzBarriers.af_simulation_normalization_and_termination`. Parts (a) (both classical and decimal unconditionally), (b) (under eta >= 0, sum wE = 1, and q-copy guards H < 1, q > 0, d <= 1, 0 < delta < 1/(q + log_2 3)), (c), and all AF rewriting/redex-uniqueness/global T_10 termination equivalence in Part (d) are proved unconditionally in pure-kernel Lean 4; only Part (d)'s 114 CaDiCaL 1.9.5 UNSAT solver reports (no DRAT/LRAT refutation logged, U5) sit outside Lean. | `paper/recompute.py`, not run for this page; `recompute.out` is what it printed in an earlier run (Exact-arithmetic replay of the closed arithmetic behind Theorems 1, 5, 11 and 14; not a certificate for their heavy computations.) |

The paper lists these external checks.

- `paper/recompute.py`, not run for this page; `recompute.out` is what it printed in an earlier run checks the hypothesis Exact stdlib Fraction/integer replay of the Section 1 box, 5-chart loops, a cubic Poisson example, the t=27/250 Perron constants and outward brackets for mu and 1/\|mu\|, bridge slacks, 14-bit shell rounding and K=2^40 absorption, the sparse spine, the reserve constants taken as inputs, a 25-row 135/139 ceiling witness, the decimal 93/80 series, conditioning budgets, (22/7)^2 < 10, AF rewrites versus the partial map on 1..500, and a count of the reported grid outcomes. It does not check the reserve weights, the decimal tree, the SAT instances or refutations, or the C11 cover.

## How to run

Start Python programs with `python3` from the directory containing the program.
The timed programs ran in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte.
These records are from earlier runs that were not repeated for this page: `recompute.out`.
The timed runs used Python 3.11.2.
The Python import scan found no third-party imports.
The programs in C need a C compiler.

`compute.py` looks for the Lean files in a folder `lean`. Before you start it, run `ln -s .. lean` in `paper/`.

These files belong to the edition 2026-12-31-v5 of the paper.
<!-- One edition, two numbers: readers count the editions that were published, the folder below is numbered by draft. -->
<!-- edition folder 2026-12-31-v8 -->

## Checksums

`SHA256SUMS` covers the files in this folder and its subfolders except this `README.md` and `SHA256SUMS` itself. Check them here with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `d49543c49692a5fdf4a3cf3ebb3ebb731a6d98798f368dc03dc3b15c6410fd69`; of this copy: `0cd176b38ffeeaa2e3b793799a2e670a32306da2823c61cb5306eef7694963ca`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. Also, the description explains local file access. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `e46084afd6a7709245362cf87a8d4a1d521dc233348d2c63a7a5fe151cdf1d5c`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `f915a9d38d36ca656044e8f1c5d058bfd4515e5b532f13ea5ddb2cc59642d636`; of this copy: `e982d5618e2f9c5d71659257d4937a0228a98054b5f4f6f38d53928e3b89c615`.

# Programs of the paper

These are the programs of the paper, with the files they read and write. The Lean proofs are in the folder above and do not use them.

| Program | What it does | Named in | Time |
| --- | --- | --- | --- |
| `paper/compute.py` | Hermetic exact-arithmetic verifier and emitter for Paper 4 (Draft 4). | Sections 1, 4, 7 | 1 s |
| `paper/figures/make_discovery_architecture.py` | Generate Figure 1 (discovery_architecture.png) for Paper 4 Draft 2 at 300 DPI. | not named in the text | 3 s |
| `paper/figures/make_hero_collatz_barriers_obstructions.py` | Generate Page-1 Wide-Banner Hero Graphic (hero_collatz_barriers_obstructions.png). | not named in the text | 2 s |
| `paper/figures/make_obstructions_and_termination.py` | Generate Figure 4 (obstructions_and_termination.png) for Paper 4 Draft 2 at 300 DPI. | not named in the text | 2 s |
| `paper/figures/make_transport_and_constants.py` | Generate Figure 2 (transport_and_constants.png) for Paper 4 Draft 4 at 300 DPI. | not named in the text | 3 s |
| `paper/figures/make_wall_and_reserves.py` | Generate Figure 3 (wall_and_reserves.png) for Paper 4 Draft 2 at 300 DPI. | not named in the text | 2 s |
| `paper/height-reserve/check.py` | Verify height-reserve certificates for the classical odd Collatz map. | not named in the text | not run for this page |
| `paper/height-reserve/check_height_reserve.py` | Check the decimal inverse-tree certificate at exponent 1247/2500. | not named in the text | not run for this page |
| `paper/ouropen_emit.py` | Zero-dependency value emitter for hermetic `compute.py` scripts. | not named in the text | used by `compute.py` |
| `paper/recompute.py` | Standalone exact-arithmetic verifier for Paper 4 (Draft 4). | Sections 1, 3, 4, 7 | not run for this page |
| `paper/verify_transport.c` | verify_transport.c | Sections 1, 3, 4, 7 | not run for this page |

## What rests on a program

| Statement | Proof | Program |
| --- | --- | --- |
| Thm. 5: (a) conditional on input (T) and the inherited shell input \|A12(k)\| <= 2^{(1-g)k+o(k)} with g > h > 0, #{n <= X : tau_Y(n) > ceil(C_h log 2X)} <= K_h X Y^{-h} for h in {0.055, 0.05524, 0.0052334}, effective C_h and ineffective K_h; (b) 128-bit C11 shell-rounding audit (165 wide, 1,171 tight rectangles) giving N_T <= 5 X^a for X >= 2^(2^41) outside the exceptional bands | written proof, not in Lean | `paper/recompute.py`, not run for this page; `recompute.out` is what it printed in an earlier run |
| Thm. 11: Q = 3^14 height-reserve certificate (cap 24) for s = 7/8 and the first-value count for M >= 10, X >= 16M+5; cap-24 ceiling 135/139 and unrestricted ceiling 1 - 1/(48 k 3^k), both on the certificate method; decimal 93/80 bound and the s = 1247/2500 criterion | written proof, not in Lean | `paper/recompute.py`, not run for this page; `recompute.out` is what it printed in an earlier run |
| Thm. 14: (a) symbolic window entropy and the deadline wall; (b) conditioning budget d > 1.3293 / 1.4027, a budget, not a necessity theorem; (c) dyadic Fejer equivalence S <= A <= 100 J_T J_V S (full Lean 4); (d) on well-formed words AF terminates iff every positive integer reaches 1 or an odd multiple of 5 under T_10 (finite rewriting semantics proved in Lean 4), paired with 114 CaDiCaL 1.9.5 solver-reported UNSAT cells | written proof, not in Lean | `paper/recompute.py`, not run for this page; `recompute.out` is what it printed in an earlier run |

## How to run

Go to the folder of a program and start it there with `python3`. The programs with a time were run so, in a fresh copy without their recorded output. They ended without an error and gave the recorded text files here again byte for byte. Pictures were not compared: they, their file sizes and their checksums depend on the drawing library.
These records are from earlier runs that were not repeated for this page: `recompute.out`.
They need Python 3 and matplotlib, numpy.
The programs in C need a C compiler.

`compute.py` looks for the Lean files in a folder `lean`. Before you start it, run `ln -s .. lean` in `paper/`.

These files belong to the edition 2026-12-21-v4 of the paper.

## Checksums

`SHA256SUMS` lists every file here; check with `shasum -a 256 -c SHA256SUMS`. These files are copies that differ from the originals the paper was built with:

- `numbers.json`: the name of the file format is neutral and notes of the build are left out. SHA-256 of the original: `d49543c49692a5fdf4a3cf3ebb3ebb731a6d98798f368dc03dc3b15c6410fd69`; of this copy: `0cd176b38ffeeaa2e3b793799a2e670a32306da2823c61cb5306eef7694963ca`.
- `ouropen_emit.py`: internal names in comments and messages are neutral, and the output always goes beside the script. SHA-256 of the original: `f5a947a8a647e84e2a21dee47c8337de977d36fbbb3e87255c241f7c8753f99d`; of this copy: `941c61859267edf4387ad4a1dba83687dce4241a965b7f071ce4a191ed51f254`.
- `receipt.json`: the record as the Lean package here holds it. SHA-256 of the original: `331dc879e0a0aa32b8e81d70c15626053e156862e299d795e7e7fa8b70f8761b`; of this copy: `e982d5618e2f9c5d71659257d4937a0228a98054b5f4f6f38d53928e3b89c615`.

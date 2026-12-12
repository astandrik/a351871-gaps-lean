# Which GCDs Can Flank a Run of Ones in the A351871 Recurrence?

Lean 4 supplementary material · Anton Standrik · Draft 2, December 2026

This project studies finite words of actual consecutive gcds for arbitrary
positive odd initial pairs. The orbit need not close. The general escape and
periodicity conjecture remains outside the scope of the proof.

## Theorem 5 in this version

For any s,t at least 3 and d greater than 1, the word of actual gcds
`d, 1^s, d^2, 1^t, d` occurs on one odd orbit exactly when d divides
both single-gap maxima. The starting pair may be taken above any bound.
The lengths may coincide or appear in either order. The middle label
d² is sufficient. It need not be minimal. A universal replacement by d
fails for (s,t,d) = (13,19,5).

The word notation 1^s means a list of s ones. In d^2 the exponent
denotes an ordinary square. See `Gaps/JointGaps.lean` for the literal
theorem `A351871.GapPisano.Join.square_iff` and `Audit.lean` for a check
written with multiplication and the explicit length s+t+3.

## Verification from a fresh extraction

Use a POSIX shell, Git, Python 3.10+ (standard library only), a C toolchain
and [elan](https://lean-lang.org/install/). From the folder containing
this README and `lean-toolchain`, run

```sh
python3 -I -B audit.py --integrity
sh cache.sh
sh verify.sh
```

The first run can require network access, several GB for Lean, Git packages
and the compiled mathlib cache, and time for a complete local build.
Keep the supplied `lake-manifest.json`. The pins are Lean 4.33.1 and
[mathlib 0df444a3](https://github.com/leanprover-community/mathlib4/tree/0df444a360eaa60ab8c11dca51a86af692955474)
plus its eight dependencies. Cache retrieval uses the official mathlib tool.
If all dependencies are available locally at the pinned revisions, the cache
step may be skipped. No prior A351871 checkout or prebuilt project files
are needed. For a lower concurrency setting, export `LEAN_NUM_THREADS=1`
before both shell commands. Use a new directory for a fresh build.

The success message is

```text
PASS: A351871 gap classification verified.
```

The scripts check SHA-256 digests, the nine dependency revisions, the local
object inventory, a normal Lake build and a second pass with rebuilding
disabled. `Audit.lean` checks 15 explicit contracts, including the recurrence
and the quantifiers for the endpoint theorem. It prints the axiom lists of
all 205 declarations in `axioms.txt`. Only `propext`, `Classical.choice` and
`Quot.sound` are allowed. The final step replays all 60 library modules using
Lean's own `leanchecker`. The archive contains only sources and metadata.

For interactive inspection after a build, run `lake env lean Audit.lean`.
The supplementary numerical comparison alone runs with
`python3 -I -B compare.py`. It evaluates the local test described by mrkombat
in note 2392298 independently of the four-condition formula on 12,400
triples. It replays all 4,418 positive cases using exact integers and
checks the primitive-factor formula at the 96 odd lengths from 9 to 199.
Run `python3 -I -B joint.py` for the new consecutive-gap checks.
For 3 ≤ s < t ≤ 100 it tests both orders and all shared divisors d > 1
by verifying the full backward word at every required prime power
(21 length pairs, 50 ordered triples, 1,302 local tests). It also checks
24 equal-length cases through 27, four complete integer trajectories and
the obstruction modulo 3 at (13,19,5). Neither Python computation enters
the Lean proofs. Both scripts run as part of `verify.sh`.

## Reading the proofs

All paths below start in `Gaps/`. For a word `h,1^s,j`, the central block
contains exactly s consecutive labels equal to 1. The endpoint labels
are odd. Require h,j > 1 for maximal runs of ones between nonunit labels.
No upper bound is imposed on the initial pair.

| Question | Lean file and declaration |
| --- | --- |
| What recurrence and labels are used? | `Recurrence.lean` (`st`), `BackwardCycles.lean` (`orbitGcd`, `orbitGcds`) |
| What was the general local test? | `PrimeWords.lean`, `FiniteWordTest.lean` in `A351871.WordLift` |
| What replaces it for one gap? | `Comparison.lean` (`finite_iff_compatible`), `GapExact.lean` (`four_iff`) |
| Is the construction unbounded? | `GapAll.lean` (`all_endpoints`, `prescribed_line`), including s = 0 |
| What are the attainable common gcds? | `RankEnds.lean` (`all_lengths`), `GapLiteral.lean` (`literal`, `controls`) |
| Which powers occur? | `RankFormula.lean` (`literal_formula`, `maximum_formula`) |
| Which lengths overlap? | `RankSpectrum.lean` (`overlap_iff`, `at_most_two`), `RankExamples.lean` |
| Can two such gaps occur consecutively? | `JointGaps.lean` (`Join.square_iff`, `Join.any_middle_iff`, `Join.ray`) |
| How are the residues constructed? | `JoinLocal.lean` for primes dividing d, `JoinField.lean` and `JoinAway.lean` for the other primes |
| Why is the square useful? | `JointGaps.lean` (`Join.first_power_fails`, `Join.witness_13`, `Join.witness_7`) |

The main namespace is `A351871.GapPisano`. The file `Gaps.lean` imports the
complete library. `SOURCES.md` records the antecedents. The open problem
statement has been omitted from the source extract, so the proofs never
require a placeholder for it.

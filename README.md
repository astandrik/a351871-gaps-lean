# Two Consecutive Runs of Unit GCDs in the A351871 Recurrence

Anton Standrik · Lean 4 proof and reproducibility materials

For a positive odd pair `(x,y)`, write `g = gcd(x,y)` and pass to
`(y, g + (x+y)/g)`. Record the gcd at each step. A gap of length
`s` is a string of `s` ones between two gcds greater than one.

## Theorem 5

For any integers `s,t ≥ 3` and `d > 1`, suppose each gap length separately
admits both boundary gcds divisible by `d`. Then both gaps occur
consecutively on a single orbit with the exact word

```text
d, [s ones], d², [t ones], d
```

The converse holds as well. The lengths may coincide, and the two
starting terms can simultaneously exceed any prescribed bound.
This result concerns finite segments. It leaves the general conjecture on
infinite orbits open.

For example, the starting pair `(124163, 6617)` gives gcds 13, 169, 13
at indices 0, 18, 46 and ones everywhere between. For gaps 13 and 19
with endpoints 5, the middle label 25 works and 5 fails.

## Verification

With [elan](https://lean-lang.org/install/), Git, Python 3.10+ and a C toolchain,
run from the repository root

```sh
cd a351871-gaps
python3 -I -B audit.py --integrity
sh cache.sh
sh verify.sh
```

Lean 4.33.1 and the mathlib revision are pinned. The first run may
download dependencies. The checks include kernel replay of 60 local modules,
15 explicit theorem contracts and 205 axiom lists.
For just the numerical tests use `python3 -I -B compare.py` and
`python3 -I -B joint.py` from the same directory.

## Guide

- [JointGaps.lean](a351871-gaps/Gaps/JointGaps.lean) contains `Join.square_iff`,
  `Join.any_middle_iff`, the ray of starting pairs and a counterexample
  to replacing the square by the first power.
- [GapExact.lean](a351871-gaps/Gaps/GapExact.lean) and
  [RankFormula.lean](a351871-gaps/Gaps/RankFormula.lean) give the
  single-gap criterion and the two primitive Fibonacci factors.
- [Audit.lean](a351871-gaps/Audit.lean) states the contracts.
  [Full instructions](a351871-gaps/README.md) include a module guide.
- [Sources and attribution](a351871-gaps/SOURCES.md) credit the general
  finite-word method of mrkombat and the [OEIS recurrence](https://oeis.org/A351871).
  The upstream [NOTICE](NOTICE) and [license](a351871-gaps/LICENSE-upstream.txt)
  accompany the formal definition.

The folder `a351871-gaps/` and `NOTICE` reproduce the files in the Lean
archive attached to the paper. The project README retains its working title
and draft number for byte-for-byte verification.

Codex assisted with the mathematical proofs, formalization, tests and
manuscript. OpenResearch assisted with literature review.

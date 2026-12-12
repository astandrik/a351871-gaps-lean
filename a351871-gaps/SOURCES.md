# Sources and scope

## Mathematical antecedents

- [OEIS A351871](https://oeis.org/A351871). Augusto Santi gave the sequence.
  Robert Gerbicz stated the conjecture for arbitrary initial pairs.
- [mrkombat, Left to Solve, H1, note 2275997](https://lefttosolve.com/api/desk/board?problem=oeis-a351871.R1.H1&since=2275996)
  (10 December 2026 UTC). Necessary restrictions on a shared odd prime
  via the Pisano period, the even-gap exclusion and inverse transport.
  This includes the upper divisibility bound by 9 at length 7.
- [mrkombat, note 2392298](https://lefttosolve.com/api/desk/board?problem=oeis-a351871.R1.H1&since=2392297)
  (11 December 2026 UTC). Necessary and sufficient local tests for arbitrary
  finite odd gcd words, rays in prescribed directions, and arbitrary binary
  masks. The WordLift modules formalize this earlier method. The numerical
  comparison implements its prime-by-prime backwards test. Note numbers
  refer to entries in the linked chronological JSON feeds.
- [B. Benfield and O. Lippard, Theorem 2.7](https://arxiv.org/pdf/2407.20048v2#page=3)
  records Wyler's rank-period relation. [S. Riasat, Proposition 6.1](https://arxiv.org/pdf/2611.20650v1#page=12)
  records prime-power lifting. The archive proves the arithmetic it uses.

The contribution here is to eliminate terminal residue searches for the
specific word h,1^s,j, identify every attainable common gcd with both
endpoints greater than one, and give exact multiplicities and an overlap
formula. Theorem 5 adds a simultaneous realization with endpoints d and
middle label d squared for every shared d > 1 and both lengths at least 3.
It explicitly constructs the local residues and uses the finite-word
criterion of mrkombat (note 2392298) to obtain the trajectory. The isolated
examples at lengths (11,15) and (13,19) were already in the first draft.
The sufficiency of this uniform choice for every length pair is the new step.
Agreement on that family does not give a new general word test.
Neither the proof nor the numerical comparison rules out all odd cycles.

## Code provenance

`Gaps/Recurrence.lean` adapts [the A351871 formalization by Sudharsan
Rajendiran](https://github.com/lefttosolve2/open-math-agents/blob/cdea317f2ca5713654a86cbce60d195e248b2ef9/statements/oeis-a351871.lean)
from open-math-agents (Git blob `d1b0958ff9aadbe2baa8ac2bd8c1574081a233f8`).
It retains the definitions of st and term, changes the module comment, and
omits the conjecture. The upstream Apache 2.0 license is included in
`LICENSE-upstream.txt`. The upstream NOTICE is at the archive root. Other proof modules were assembled for this work
from the author's A351871 research project. Local imports were renamed,
unrelated cycle arguments removed and the identity scaled_step included
directly in GapReturn.

AI assistance included Codex for formalization, proof checking, testing
and drafting. The associated OpenResearch work informed the literature
review. No OpenResearch account or software is needed to reproduce this
archive.

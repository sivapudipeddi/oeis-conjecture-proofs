# Sharp comparison of sub-total domination with singleton rainbow domination, and audit of AutoGraphForge 4a1ef32d

Audit date: 19 December 2026. Nothing here has been peer reviewed, submitted or posted.

## New theorem (checked in Lean 4.33.1, Mathlib 0df444a)

Let G be a finite simple connected graph with at least two vertices and every degree even.

- s(G) is the least t such that the t largest degrees sum to at least the number of vertices.
- c_k(G) is the least number of colored vertices when each vertex is blank or has exactly one of k colors, and every blank vertex has a neighbor of each color.

| Colors k | Bound | Best possible slope | Family attaining it (q = 1, 2, 3, ...) |
|---|---|---|---|
| 1 | s <= ceil(3 c_1 / 2) | 3/2 | cycle on 6q vertices, c_1 = 2q, s = 3q |
| 2 | s <= c_2 | 1 | cycle on 4q vertices, c_2 = 2q, s = 2q |
| 3 | s <= ceil(7 c_3 / 12) | 7/12 | q-fold cyclic cover of the matched pair of K(3,4), c_3 = 6q, s = ceil(7q/2) |
| 4 or more | s <= ceil(c_k / 2) | 1/2 | cycle on 4q vertices, c_k = 4q, s = 2q |

"Best possible slope" means: if s <= a c_k + b holds for every such graph, with a and b fixed rationals, then a is at least the listed value.

Two further results on row 766 (the claim 2s - 1 <= c_3):

- Every counterexample has at least 13 vertices, and 13 is attained.
- The failure is unbounded: for every D some graph has 2s > c_3 + D.

Lean names: `Sharp.main`, `Sharp.one_color`, `Sharp.two_colors`, `Sharp.three_colors`, `Sharp.many_colors`, `Sharp.counterexample_order`, `Sharp.order_thirteen`, `Sharp.unbounded`.

### Proof of the upper bounds

Let C be the colored vertices (c of them), U the blanks (u of them), n = u + c. A blank has degree at least e, where e = 2, 2, 4 for k = 1, 2, 3 and e = k for k >= 4 (parity raises 3 to 4). Each color class dominates U, so the degrees in C sum to at least k u. Let t be the claimed bound, so t >= c (1/k + 1/e) for k <= 4; larger k only needs t >= c/2.

1. If u < t, take all blanks and fill up with colored vertices. The degree sum is at least e u + 2(t - u) >= u + c = n.
2. If u >= t and e t >= n, take any t blanks.
3. If u >= t and n > e t, then u > c e / k. The best t colored vertices have degree sum at least t k u / c, which is at least u + c = n. (For k = 1 the budget t can exceed c. Then take all of C and t - c blanks.)

### Proof that 13 is the minimum

Let 2s - 1 > c. Every set of s - 1 vertices has degree sum at most n - 1. If u < s, the blanks plus colored vertices give at least 2u + 2(s - 1) >= n, a contradiction. So u >= s, and s - 1 blanks give 4(s - 1) < n. Blanks exist, so all three colors occur and s >= 3. If s = 3 then c <= 4, so two colors occur once each. Those two vertices each see all n - c blanks, so 2(n - 4) < n, which contradicts n >= 9. Hence s >= 4 and n >= 13.

### What is not new

- The 13-vertex graph is Aarush Bathula's (29 November 2026).
- The 14-vertex graph is the d = 4 case of the vjdad4m/maths row 1957 family (27 November 2026).
- The case k = 2 already follows, for graphs without isolated vertices, from s <= total domination (Gentner and Rautenbach 2016, Davila 2017) and total domination <= 2-rainbow domination (Furuya 2015).
- On 4-regular graphs the k = 3 bound follows from the known degree bound c_3 >= 3n/7 (Corollary 2 of arXiv:2610.06906).
- The upper-bound argument is elementary averaging.

No earlier statement of the general table, the optimality of 7/12, or the minimum order 13 was found. That is a search result, not a proof of priority.

## Audit of the supplied work

| Result | Maths | Matches the original question | Lean | Earliest known related work | Novelty | Confidence |
|---|---|---|---|---|---|---|
| A. Disproof of 4a1ef32d | Correct | Yes, under GraphCalc 2.0.0 | Recompiled, exit 0 | Bathula, 29 Nov 2026, 13-vertex counterexample to the same row | Already resolved | Very high |
| B. s <= ceil(7c/12) | Correct | It is a replacement, not the original question | Recompiled, exit 0 | 4-regular case implied by arXiv:2610.06906 | No earlier general statement found; short proof | High on maths, moderate on novelty |
| s <= c_2 (five rows) | Correct | Yes | Recompiled, exit 0 | Furuya 2015 with Gentner-Rautenbach 2016 and Davila 2017 | Known consequence, plus a small extension to graphs with isolated vertices | High |
| When s equals Roman domination | Correct | Not a catalogue row | Recompiled, exit 0 | The inequality is row 101, proved by vjdad4m on 2 Dec 2026 | No earlier characterization found | Moderate |
| Rows 101 and 104 | Correct | Yes | Recompiled, exit 0 | vjdad4m/maths, 2 Dec 2026 | Not original | Very high |

### The earlier solution

Repository https://github.com/aarushbathula/graph-refutations, commit 6a3320cb73d3883e6d1c31e0ed49a825e467885b, file `code/refutations.csv`, line 52. Lines 408 and 954 refute the two alternate forms c6efdb15 and a48302a4.

https://github.com/aarushbathula/graph-refutations/blob/6a3320cb73d3883e6d1c31e0ed49a825e467885b/code/refutations.csv#L52

- Graph6 code: Lu`JOkk?O@cBCF. 13 vertices, 26 edges, connected, 4-regular.
- Commit time 2026-11-29 21:22:23 UTC. GitHub's own activity log records the push at 21:22:29 UTC.
- Rechecked here by brute force: no valid coloring with five or fewer colored vertices, six with six. GraphCalc 2.0.0 returns s = 4 and c = 6, so the row needs 7 <= 6.
- Its README says no priority is established. It has no Lean proof of this row.

### Checks run

- Row text: physical line 766 reads `((nontrivial) ∧ (eulerian)) ⇒ ((2 · sub_total_domination_number) + -1) ≤ three_rainbow_domination_number`. The bracketed 101 is a touch count (graphs with equality). The JSON score is a different number, 496. Status "proposed", lean_statement null.
- GraphCalc at ce66ac7 is version 2.0.0. Each vertex gets exactly one color or is blank, as claimed.
- Witness: own enumeration gives 578,257 assignments with fewer than six colored vertices, none valid, and 36 valid with exactly six. The supplied Node script also exits 0.
- Archived graphs: 899 eligible graphs released with AutoGraphForge contain no counterexample to row 766.
- Random tests: no violation of the general table on 207,859 random graphs (k = 1 to 6), none of B on 196,811, and none of the two secondary theorems on 1,413,168.
- Lean: GraphProofs, StatementCheck and WithUpstream all exit 0, using only propext, Classical.choice and Quot.sound. No sorry, native_decide, added axioms or unsafe code. A further restatement using only Mathlib notions also passes.
- File hashes match the log. The upstream module matches only with Windows line endings, so that difference is not semantic.
- Deviation: the upstream module's `import Mathlib` was narrowed to the modules it uses, to save disk space. All definitions were unchanged.

### Conventions

Under the usual set-valued convention a vertex may hold several colors. A is still false, since the 8-cycle has weight at most 6 and s = 4. B becomes false: the 16-cycle with labels {1,2}, blank, {3}, blank repeated has weight 12 and s = 8, while ceil(7*12/12) = 7. So B and the new theorem must always be stated for the singleton convention.

### Independent Lean statement

None exists. The record's lean_statement is null, and no upstream branch or pull request defines rainbow domination in Lean. Both supplied formulations have one author, so this does not meet a requirement for an already existing independent Lean statement.

### Search record (19 December 2026)

| Source | Date | Finding |
|---|---|---|
| JanPastorek/AutoGraphForge, all branches, 15 issues and pull requests, 1 fork | to 18 Dec 2026 | Row first appears in commit b12f5ef, 20 Aug 2026. No refutation of it reported there |
| aarushbathula/graph-refutations | 29 Nov 2026 | Row 766 refuted |
| AIAYN-creator/graffiti-counterexamples, search/agf_degen/rev_20000.json | 4 Dec 2026 | Lists a48302a4 and c6efdb15 as "survives" (only simple families tested) |
| vjdad4m/maths, rows 1957 and 5170 | 27 Nov 2026 | Same 14-vertex graph, different questions. Row 766 not mentioned |
| About 20 other repositories naming AutoGraphForge | to 19 Dec 2026 | No hit on this row |
| arXiv:1608.04560, Gentner and Rautenbach | 16 Aug 2016 | Introduces the total version of the Slater number |
| arXiv:1701.07811, Davila | 26 Jan 2017 | s <= total domination; s = ceil(n/d) on d-regular graphs |
| arXiv:1511.00410, Bonomo et al., Proposition 3.1 | 2 Nov 2015 | total <= 2-rainbow <= Roman, crediting Furuya |
| Furuya, doi 10.1016/j.dam.2014.11.002 | Mar 2015 | Seen through citations only, not read in full |
| arXiv:2610.06906, Lange, Corollary 2 | 1 Oct 2026 | Degree bound for regular graphs |
| arXiv:2609.03478, Pastorek | 3 Sep 2026 | The AutoGraphForge paper |

Gaps: GitHub code search needs a login, so repositories that never name AutoGraphForge were not searched. Paywalled papers, private work and deleted pages were not covered.

## Recommended public wording

> For connected graphs with all degrees even, we determine the best possible linear bound on the sub-total domination number in terms of the singleton k-rainbow domination number, for every k: slopes 3/2, 1, 7/12, and 1/2 for k >= 4. As an application, every counterexample to AutoGraphForge 4a1ef32d has at least 13 vertices, and this is attained. The conjecture itself was first refuted publicly by A. Bathula on 29 November 2026, whose 13-vertex graph we use. The 14-vertex base graph for k = 3 is from vjdad4m/maths. The proofs are formalized in Lean 4. We know of no earlier statement of these bounds. The work was AI-assisted.

## Rechecking the Lean files

In a Mathlib checkout at 0df444a360eaa60ab8c11dca51a86af692955474 (Lean 4.33.1), put the three files in one folder on LEAN_PATH and compile them in this order: `GraphProofs.lean`, `Upper.lean`, `Optimal.lean`, using `lake env lean -o NAME.olean NAME.lean`.

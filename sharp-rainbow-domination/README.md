# Sub-total domination and singleton rainbow domination in graphs with even degrees

For connected graphs with all degrees even, this finds the best possible slope in a linear bound of the sub-total domination number by the singleton k-rainbow domination number: 3/2, 1, 7/12 for k = 1, 2, 3, and 1/2 for k >= 4.

**This is not the first solution of the conjecture it started from.** AutoGraphForge conjecture 4a1ef32d was first refuted by A. Bathula on 29 November 2026. What is added here: the bounds above, that every counterexample has at least 13 vertices, and that the conjecture can fail by any amount. The k = 2 bound follows from known results. See "Relation to earlier work" in the paper.

Produced with substantial use of ChatGPT/Codex and Claude. Not peer reviewed.

| File | Contents |
|---|---|
| `paper.pdf`, `paper.tex` | the paper (draft of 19 December 2026) |
| `GraphProofs.lean`, `Upper.lean`, `Optimal.lean` | Lean 4 proofs, compiled in this order. Not part of this repo's `lake build`; they need Lean 4.33.1 and Mathlib v4.33.1 |
| `RESULT-AND-AUDIT.md` | summary, credits and search record |

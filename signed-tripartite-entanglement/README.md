# Infinitely many independent resources for reversible tripartite entanglement

[![Palomar preflight passed](https://img.shields.io/badge/Palomar%20preflight-passed-2563eb)](https://github.com/shalunov/math/actions/runs/49328439570/job/151790910415)

Two laboratories can use Bell pairs as a universal currency for pure entanglement. For three laboratories, [Bennett, Popescu, Rohrlich, Smolin and Thapliyal](https://arxiv.org/pdf/quant-ph/9908073v1#page=11) asked in 1999 whether a finite list could do the same, even if an exchange can borrow resources and return them later.

This note rules out a finite list even with that borrowing. It singles out one tripartite state for each dimension d ≥ 3. A list of k additional resource states can reversibly generate at most k of these states, even with Bell pairs on every pair of laboratories and any GHZ states freely included in the list. It does so by constructing additive tests that assign independent values to the different dimensions. This extends the earlier obstruction of [Acín, Vidal and Cirac](https://arxiv.org/pdf/quant-ph/0202056), who ruled out the catalogue consisting only of Bell pairs and GHZ.

[PDF](signed-entanglement.pdf) · [TeX source](signed-entanglement.tex) · [BibTeX](CITATION.bib)

A companion Lean proof checks the exact all-block-length obstruction with a mixed resource catalogue. The pure-state subsequence and assistance arguments in the note are not covered by that Lean check.

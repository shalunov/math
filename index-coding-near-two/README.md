# Broadcast rate approaching two, with unbounded linear cost over every field

[![Palomar registered v1](https://data.palomar-registry.org/badges/PALOMAR-2026-12-19-000158.svg)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-19-000158&version=1)

A sender holds one message for each receiver. Each receiver already knows the messages of its neighbors in a graph and must recover its own from the same broadcast. The broadcast rate measures how many bits the sender transmits per bit of each receiver’s message.

For every ε > 0, some graphs admit a broadcast of rate below 2 + ε, yet every linear encoding needs arbitrarily high rate, even if it can choose any finite field and any block length. Exactly at rate 2, this separation is impossible: if any code achieves rate at most 2 in the asymptotic sense, two scalar linear transmissions suffice over every field. The result isolates a sharp threshold for the cost of restricting the encoder to be linear.

The proof uses [Bukh and Cox’s fractional Haemers bounds](https://arxiv.org/abs/1802.00476) and builds on the study of nonlinear advantages in [Blasiak, Kleinberg and Lubetzky](https://www.cs.cornell.edu/~ablasiak/papers/bkl-lex.pdf). [Mergen’s work](https://www.gokhanmergen.com/agentic-information-theory/papers/linear-nonlinear-coding-gaps.html) gives stronger separation as a function of graph size, whereas this note keeps the unrestricted rate arbitrarily close to two.

[PDF](broadcast-near-two.pdf) · [TeX source](broadcast-near-two.tex) · [BibTeX](CITATION.bib)

[Lean statements](Challenge.lean) · [Proofs](Solution.lean) · [Verification notes](FORMALIZATION.md)

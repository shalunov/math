# The Baire ultrafilter is not below Martin measure

[Paper (PDF)](baire-ultrafilter.pdf) · [LaTeX source](baire-ultrafilter.tex) · [BibTeX](CITATION.bib) · [Checksums](SHA256SUMS)

A **Turing degree** groups infinite bit strings that can compute one another. There are two ways to say a property holds for typical degrees:

- **Martin measure:** it holds for every oracle able to compute some fixed base string. This collection of oracles is called a cone.
- **Baire category:** it holds outside a meager set, a countable union of sets whose closures have no interior.

Can one fixed map of degrees turn the first test into the second, for every property at once? **No.** Every map of degrees sends some cone into a meager Borel set that is itself a union of degrees. That set is negligible by the second test, but its preimage is large by the first.

For arbitrary degree maps the proof assumes ZF and the axiom of determinacy. In ZFC it applies to maps induced by Borel functions on bit strings that preserve Turing equivalence. This resolves the Baire half of a question attributed to Adam Day and Andrew Marks. See [Lutz’s thesis, §5.10](https://math.berkeley.edu/~pglutz/thesis.pdf#page=104) and [Lutz and Siskind, Question 5](https://arxiv.org/pdf/2305.19646#page=43). The reverse direction was already known. The version with fair-coin measure in place of category and the full first part of Martin’s conjecture remain outside the result.

## The measurable result

Suppose a Borel rule labels each input, with labels grouped into countable classes by a Borel equivalence relation. Inputs of the same Turing degree must get labels in the same class. Then either one class accounts for almost every fair-coin input, or, after discarding a null set, each label is used by only countably many inputs.

The paper uses this rigidity theorem and [Steifer’s decoding technique](https://arxiv.org/abs/2612.13960) to give another proof of [Kjos-Hanssen’s random-slice dichotomy](https://github.com/bjoernkjoshanssen/martin/tree/1d5f4e90c817d68f1bb496a51b6c5e58f2acfbcd#the-random-slice-dichotomy). It then shows how to interchange a cone test and a fair-coin test for maps stable under adjoining independent random bits.

## Status and reproduction

An OpenAI language model developed the arguments and drafted the paper. This is a written proof, not a Lean formalization. To rebuild it with TeX Live, run:

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode baire-ultrafilter.tex
```

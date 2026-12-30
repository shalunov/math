# Strong exponential-algebraic closedness through rank five

A conditional research companion to [Exponential-Algebraic Closedness for Surfaces](../README.md).

[Main note (PDF)](strong-eac-rank-five.pdf) · [TeX](strong-eac-rank-five.tex) · [Supporting proofs (PDF)](supporting-proofs.pdf) · [File checksums](SHA256SUMS)

**Result.** Assuming the numerical complex Schanuel inequality, the main note deduces generic exponential existence for every irreducible free rotund variety in ambient rank at most five, over each prescribed finitely generated field of definition. The proof dependencies used in that deduction are supplied below or linked to an existing public source. This is a written proof package, not a Lean formalization or an independent referee report.

**Relation to the earlier paper.** The rank-five corollary gives generic existence in a wider class than Theorem K.1. Combined with [unconditional Theorem 2](../README.md#theorem-2-a-fourfold-with-three-dimensional-additive-image-unconditional), it recovers K.1’s qualitative smooth transverse density conclusion for the strictly rotund four-coordinate cylinder. Theorem 2 supplies a nonempty Zariski-open smooth transverse locus. Include the coefficients defining its complement and any prescribed proper closed subset in the base field before applying generic existence. For a field of definition of finite transcendence degree, start with a finitely generated subfield containing the defining coefficients and a transcendence basis; passing back to the original field is an algebraic base extension. K.1 retains its direct proof, and the earlier unconditional results are unchanged.

## Public-source clarification

The supporting-proof index below identifies the exact [public proof snapshot](https://github.com/shalunov/math/tree/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs) used in the written deduction. The archived main note and supplement retain their original TeX bibliography and PDF bytes, including the historical links to `main`; the immutable references below identify that release rather than a later version. No new proof or verification is claimed.

In [Analytic Note X, `10-uniform-fourfold-count.tex`, lines 686–708](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/analytic/10-uniform-fourfold-count.tex#L686-L708), the historical phrase “Unrestricted private Note 3” means the now-public [Supporting Note 3](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/03-transverse-hypersurfaces.tex). The shorthand V.A–V.C refers to [V.A](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/analytic/05a-selector-branches.tex), [V.B](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/analytic/05b-varying-fast-phases.tex), and [V.C](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/analytic/05c-rational-fast-slope.tex); VII to [the selector assembly](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/analytic/07-selector-assembly.tex); VIII to [the resonant-character reduction](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/analytic/08-resonant-characters.tex). The optional Note IX is expressly not required for that argument; no public counterpart is asserted here. The supporting TeX and compiled supplement remain the original archival release, including its historical terminology.

## Supporting proofs

The numbered series follows the source numbering; gaps are intentional. The other files give the analytic-lift, degeneration, and cylinder arguments used by that series. The bibliography links in the notes point either into this release or to existing public sources.

### Numbered series

- [01-height-descent.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/01-height-descent.tex)
- [02-genericity.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/02-genericity.tex)
- [03-transverse-hypersurfaces.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/03-transverse-hypersurfaces.tex)
- [04-curve-towers.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/04-curve-towers.tex)
- [05-finite-contact.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/05-finite-contact.tex)
- [06-pole-lift.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/06-pole-lift.tex)
- [08-logarithms-at-poles.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/08-logarithms-at-poles.tex)
- [09-distance-minimum.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/09-distance-minimum.tex)
- [10-tangent-contact.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/10-tangent-contact.tex)
- [11-moving-parameters.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/11-moving-parameters.tex)
- [13-tropical-poles.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/13-tropical-poles.tex)
- [14-moving-logarithms.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/14-moving-logarithms.tex)
- [16-logarithmic-level.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/16-logarithmic-level.tex)
- [17-moving-amoebas.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/17-moving-amoebas.tex)
- [18-final-curve.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/18-final-curve.tex)
- [19-uniform-leaves.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/19-uniform-leaves.tex)
- [20-simultaneous-correction.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/20-simultaneous-correction.tex)
- [21-invariant-hypersurfaces.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/21-invariant-hypersurfaces.tex)
- [22-ordinary-direction.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/22-ordinary-direction.tex)
- [23-slow-partial-sheet.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/23-slow-partial-sheet.tex)
- [24-two-successive-fibers.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/24-two-successive-fibers.tex)
- [25-holomorphic-branches.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/25-holomorphic-branches.tex)
- [26-rational-transfer.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/26-rational-transfer.tex)
- [27-hypersurface-iteration.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/27-hypersurface-iteration.tex)
- [28-projected-stars.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/28-projected-stars.tex)
- [29-fan-propagation.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/29-fan-propagation.tex)
- [30-changing-scales.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/30-changing-scales.tex)
- [31-torus-surfaces.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/31-torus-surfaces.tex)
- [32-local-correction.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/32-local-correction.tex)
- [33-final-torus.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/33-final-torus.tex)
- [34-mixed-curve.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/34-mixed-curve.tex)
- [35-two-weight-lift.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/35-two-weight-lift.tex)
- [36-averaged-levels.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/36-averaged-levels.tex)
- [37-periodic-level.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/37-periodic-level.tex)
- [38-line-transfer.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/38-line-transfer.tex)
- [39-free-generic-surface.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/39-free-generic-surface.tex)
- [40-independent-parameters.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/series/40-independent-parameters.tex)

### Analytic lift

- [05a-selector-branches.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/analytic/05a-selector-branches.tex)
- [05b-varying-fast-phases.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/analytic/05b-varying-fast-phases.tex)
- [05c-rational-fast-slope.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/analytic/05c-rational-fast-slope.tex)
- [07-selector-assembly.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/analytic/07-selector-assembly.tex)
- [08-resonant-characters.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/analytic/08-resonant-characters.tex)
- [10-uniform-fourfold-count.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/analytic/10-uniform-fourfold-count.tex)

### Degeneration and contact

- [01-contact.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/degeneration/01-contact.tex)
- [02-obstruction.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/degeneration/02-obstruction.tex)
- [03-selector.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/degeneration/03-selector.tex)
- [05-examples.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/degeneration/05-examples.tex)
- [06-three-blocks.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/degeneration/06-three-blocks.tex)

### Cylinder argument

- [cylinder.tex](https://github.com/shalunov/math/blob/c62707bcb9245d6c9e4d227ec2a81b48f535c424/exponential-algebraic-closedness-surfaces/strong-eac-rank-five/proofs/cylinder/cylinder.tex)

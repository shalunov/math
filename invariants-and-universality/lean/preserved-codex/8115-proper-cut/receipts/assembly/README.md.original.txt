# Hidden-base recovery in the native model

Private proof checkpoint. Import CohenAssembly.Theorem and use CohenAssembly.hidden_base.
Statement.lean checks the expanded statement against the existing IU823FO model,
IU821FO category and null codes, and IU8114 MartinLof predicate. For each B the
single dense code works for G with one small exception code for r, simultaneously
for every V,s. The bound recovers G from V'' and B. AD suffices here.

The source proof is hidden.tex in the author archive identified in evidence/Pins.txt.
This formalization uses dyadic slack (1/16 for localized loss and 1/4 for search).
It codes the forward section threshold by the category of simultaneous finite
output rows, then makes all countably many boundary decisions on a dense code.
For each such G it localizes a putative positive failure set on the random
coordinate using AD closed approximation. Every level then admits a selected
dense subcylinder at G. RR.Internal.Listing.Lottery.Shift.eventual_all gives a
common cutoff outside a thin set for eventual avoidance of the selected events,
contradicting their mass. The final thin sums cover all four program indices.

Warm dependencies are CohenInternal.Selection (COHEN_SELECTION, commit
b5dc137f86eaf9dd3791bf764cc7d77e3128931f, archive SHA256
cfd2a343027b5dc389cc30820253aa95b1578790e7d3584665c0eb2bfebefd13)
and its parents, including LeastPredecessor.Internal.Bridge
(ef66e9246988fba46cf3f59b9b9ca40d0d7f117a). Keep their env.sh files.
The pins and object fingerprints are under evidence/. No earlier dependency is built.
Run bash check.sh for integrity, expanded statement and 86 signature/axiom checks.
Run bash check.sh --named to also repeat the incremental named kernel replay.

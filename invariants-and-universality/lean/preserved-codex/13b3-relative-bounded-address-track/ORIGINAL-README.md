# Reading a bounded ordinal track on the relative level

The only new source is src/IUActualRelativeAddressTrack.lean. It directly imports
IUActualRelativeOrdinalMultiplication from shalunov/math at
b1d1d5ca2b1299b14a833c3990d6a50625b83e45, Git blob
9a085e1c0f1558822274c3e4857be58af946adff. The addition provider is
IUActualRelativeOrdinalAddition at 767683409ca31790251085fee435ed1f439578a3,
Git blob 10bc1246e9a8442ab2b6b3175fb143a99169f56d.
The ordered manifest gives the source paths, origins and original object hashes
of all 15 warm inputs, followed by the checked new module.

## Statement

Work in IU.CardinalFoundation.Relative.Internal with the original World W.
The carrier is W.X = W.level W.A W.κ.ord throughout. At any supplied width
a < W.κ.ord, World.edgeAddresses_mem and World.rootAddresses_mem put the two
original Inside graphs into X. The edge keys are literal Kuratowski pairs.
The addresses are a*i+j for edges and (a*a)+1+i for root indices.

DF.arithmetic composes the original guarded multiplication and addition formulas.
Its total extension uses the empty set for nonordinal arguments. For ordinal
widths all table arguments are ordinals. Both top-level tests check the width.
World.cross uses nested functional Replacement followed by union, World.image
gives the root table, and World.product supplies the square for Separation.

addressGraphsFormula takes [width, edge graph, root graph].
addressTrackFormula takes [width, track, relation, root].
World.read_addressTrack proves the exact equivalence for a supplied track in X
equal to Presentation.ordinalTrack E r. The outputs are Inside.ordRelation E
and the ordinal of r as a ZFSet. World.bounded_addressTrack combines membership,
readback and uniqueness. At width zero the two tables are empty and the reader
rejects all proposed outputs. This component does not recover a width, transfer
a forcing interpretation or establish sharp preservation.

## Evidence

The checks use Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The scripts record the original local environment. Compilation, native generation
and the named kernel replay target the new source only. The separate audit checks
all 48 names with 28 expanded proofs. The provider identities were checked before
and after verification.

The original SHA256SUMS retains identities for four generated files in out/
that remain in the worker. The portable ARCHIVE-SHA256SUMS covers every other
archive member. No earlier source, compiled object or cache is included.

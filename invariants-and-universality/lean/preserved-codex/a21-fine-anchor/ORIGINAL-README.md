# Depth-one separation for unequal seeds

This checkpoint contains one component for the Appendix A.2.1 program.
Import FAAnchor. Both endpoints live in ToralAbC.Symbolic.DepthOne.

* src/FAAnchor.lean line 9, apart_of_seed_ne. Given arbitrary tolerances
  e, histories w and v of length one, and actual rows j and k, the sole
  comparison hypothesis is seed e w j ≠ seed e v k. The conclusion is
  Replacement.Apart on the two literal decorated Rule.name values at true
  and depth one, with length (Rule.angle e 1).q, R = 16 and α = 1/2.
  The two decoded cubes, pushes, flip bits, offsets and lengths may differ.
* Line 26, oldApart_seed. For arbitrary histories and rows of depth two,
  Replacement.OldApart e 1 holds with g w j = seed e w j, R = 16 and
  α = 1/8. This instantiates the previous result at each pair of old
  slots with distinct labels and uses 1/8 ≤ 1/2. It provides the local
  separation premise of Replacement.name_replacement for these labels.

No equal-seed bound, separation of the projected lists, recursive
quotient statement, Q6, or numbered book theorem is claimed.

## Fine-cell proof

Write l for Rule.ell e 0 and H for the sum of the two crop lengths T,U.
The number N of fine cells is D B h² where D is the stripe count,
B the coarse period and h = (shape 0).H = 2. The actual fine length L
is Expansion.L (shape 0) D K. FARead identifies this with the span of
the eight-digit pattern over K N ranks and proves q1 = N L l.

The frozen literal chunk calculation gives the positions of the single
fresh marker in each physical block of length l. Fine.surviving reads
a matched pair outside those marker positions through DepthOne.old_eq.
It cancels only the common atomic injection and realized alphabet cast.
Each side retains its own actual Branch.push and Branch.flip.

Fine.read_cells uses the original Expansion.translate_cells from
IUCellOrder.lean line 50 separately for each side. Its rank_pos at line
35 identifies the flattened rank with Expansion.fineIndex. IUOrbit.lean
lines 15 and 24 use order_cell and cell_iff on the actual Expansion.cell
and Refinement.full. With the other two tuple coordinates fixed, the last
digit passes through injective pack and push maps. IUReflection.lean
lines 40 and 61 prove rev_pattern and order_pattern, so reversal acts
on the eight digits by the permutation sending i to 7-i. Thus two
positions in one cell give equal letters exactly when their digits
agree. A match between cells transports this equality relation. It
does not equate raw digits between distinct encodings. Both streams of
physical positions remain increasing. Distinct seeds force unequal
ranks even at independently oriented cell coordinates.

FAJump and FARate use the fast run r and the slow run R. If consecutive
matched slow positions stay in one run, their fast digits agree. If they
cross a run, the increase in the slow run count pays the step. The
potential x + 7 (x mod r) + 8 r floor(y/R) increases by at least 8.
The endpoint estimate fast gives 8m ≤ Δx + Δy + 16r for m positive.
The inequalities runs_grow and many_runs give R ≥ 64r and L ≥ 512r.
For either order of ranks, encoded_rate bounds 512m by
64(Δx + Δy) + 3L.

FAColor uses the existing greedy grid coloring with l colors. Each
color strictly increases in both column coordinates. FAPackets groups
the actual physical positions by floors at lL, using double_floor to
identify the corresponding column cells. Each color visits at most
floor(T/(lL)) + floor(U/(lL)) + 3 cell pairs. FACell and FASum use
disjoint spans, saving one endpoint per coordinate per occupied cell.
The total of the two coordinate differences is at most
floor(T/l) + floor(U/l) + 2. The proof also covers an empty stream.

For any matching of size m, the resulting physical_bound is

    512m ≤ 67H + 128l + 9lL + 512(floor(T/l) + floor(U/l) + 4).

The last term is the frozen fresh marker loss. Since N ≥ 4096, the two
crop guards imply H ≥ 512lL. With l ≥ 11 and L positive, match_quarter
gives 4m ≤ H. The attained maximum and the exact crop lengths then give
the advertised lower bound for Spacer.fbar.

## Verification and custody

Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The only project import root is DAAnchor, Git blob
8433a9e1a91cfd79c68ead32698adcdcdc3a3cea. Its eleven original provider
sources and objects are identified in anchor-providers.tsv. The 64
earlier application providers are recorded in public-providers.tsv.
Public pins are the supplied revisions. The twelve inherited smooth
entries and thirteen Replacement entries use recursive Git pathspecs with
exact filenames and verified local Git blobs. No remote lookup was made.
The Replacement commit is cfacdbc92e354d4e8bb69b31e30f2c812b5ec7af.
The BRNames blob is b28fce313c09fa57b70e9cdeeb0d8d16ef48c81e.

checks/order gives the build sequence of ten new files. modules-order
is the actual order observed on import of FAAnchor. Independent modules
can occur in different valid orders. The previous 4549 source entries
and 13497 object parts are exact prefixes of the new tables. The full
tables contain 4559 source entries and 13507 object parts. pins.tsv
binds the provider roots and lengths.tsv gives all new identities.
No prior proof was recompiled or replayed.

All new modules were compiled with trust zero and warnings as errors,
with no exceptions. Ten separate leanchecker runs replayed the new
modules. The standalone named driver imported Init and DAAnchor as its
trust-zero base. It checked for collisions, new axioms, sorryAx and
direct uses of the earlier common-cube separation steps. It replayed
68 distinct declarations and compared both type and proof of all
32 named theorems. Separate axiom reports contain only propext,
Classical.choice and Quot.sound. The types receipt includes the literal
endpoint signatures. The provider driver's stdout is modules-order and
its stderr is the empty receipts/providers.log.

SHA256SUMS indexes the portable checkpoint except for itself.
receipts.sha256 binds the original verification evidence. Compiled
objects remain separate under verified, identified by objects.sha256.
The dev directory and earlier proofs are excluded. The original build
and audit scripts document the runs. Do not execute them in place over
the retained originals.

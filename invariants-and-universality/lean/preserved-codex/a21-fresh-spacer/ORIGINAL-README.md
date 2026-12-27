# Deletion of fresh spacers from displaced substrings

This is one finite metric component for the route toward Appendix A.2.1 of
*Invariants and Universality*. The book reference is iu-viii-appendix.tex,
label new:app:thornton43, commit 6fcbf322f7427c66d562949b1380a8b2cf5c36c9.
It is motivated by the paragraph immediately before Lemma 62 of Kunde,
arXiv 2303.12900v2, and by Gerber–Kunde, arXiv 2109.06086, Fact 10 (2.2)
and the initial spacer estimate in Lemma 88. The primary texts supplied
the mathematical argument. No paper is an assumption of the Lean theorems.

## Scope

All new declarations live in ToralAbC.Symbolic.Spacer. Import FSNames for
the full component. The actual book carrier used here is the published
ToralAbC.Symbolic.Decoration.Letter, with the original block and twist
operators and the finite decorated Rule.name. No donor was changed.

* FSMatch defines an increasing matching of size k by two order embeddings
  from Fin k into the index types of the two lists, with equal letters at
  every pair. The maximum best is attained, including the zero case.
  restrict_pairs retains exactly those indices in the two retained images.
  It returns an increasing matching of the shorter words, both original
  position equations, and the cardinality inequality. Each deleted position
  destroys at most one pair on its side by injectivity.
* FSMetric defines fbar as 1 - 2 best / (|u|+|v|), with value 0 on two empty
  lists and 1 when exactly one is empty. deletion_bound gives the correction
  2(eu+ev)/(|u|+|v|) for arbitrary sublists with those deletion caps.
* FSCrop cuts at zero-based offset o, taking at most L letters. Frame.embed
  is the physical embedding of the retained body fragment into this crop.
  Frame.in_body characterizes its image by a half-open interval and
  Frame.embed_get proves equality at each position.
* FSBlock uses the actual residue r and the three consecutive pieces of
  Decoration.block. The middle is repeatWord (l-1) w. blockCore_eq gives
  exactly its intersection with the crop, retaining every preexisting
  marker in w. physical_positions and block_restriction show that the
  positional theorem applies to these specific maps. For l at least 2 and
  both old words of length q, long_block_loss gives block length lq,
  nonempty cores and fbar(crops) at least fbar(cores) - 2/sqrt(l), provided
  each actual crop length is at least sqrt(l) q. The offsets, residues and
  crop lengths may differ.
* FSSequence counts nonempty intersections with frames. After the first
  intersected frame, the remaining crop begins at an aligned offset.
  Frames.hits_bound gives at most floor(L/B)+2 hits when each frame has
  positive length B. Frames.core concatenates only cropped body portions.
* FSTwist (the declaration read_sequence in the namespace
  above) identifies the three nested concatenations with the published
  twist. twist_loss gives the correction 2(A(L)+A(K))/(L+K) for arbitrary
  in-range crops of lengths L and K, where A(L)=(floor(L/(lq))+2)q.
* FSNames specializes the preceding estimate to Rule.name at stage n+1
  with arbitrary finite histories and rows. name_loss uses the integer cap.
  name_loss_real gives the simpler correction 2/l + 8q/(L+K) for L+K>0.

No core separation follows from deleting the spacers. The next proof needs
a block replacement estimate for matches spanning old-word boundaries
and genuine separation of old decorated words on relevant long substrings,
including the distinct quotient cases. This checkpoint supplies neither
such an induction nor Q6/A7/A8. It makes no claim to the full Lemma 62,
weak mixing, classification or a numbered book result.

## Source identities and verification

Lean 4.35.0, Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.
The two public donor roots are IUDecoration and IUInduction from
shalunov/math commit e2b1da130e2b93a155780124c37f78d1544f482e.
The retained symbolic source and object pins were checked before and
after the proof. The public-providers table records 17 symbolic and 12
smooth modules in observed import order. For the 12 earlier smooth modules
the directory selector uses a recursive pathspec and exact Git blob
because the retained provider information omits the intermediate paths.
There was no remote GitHub lookup. All local provider sources were hashed.
The frozen manifests also cover the unused modules of the retained donors.

checks/order is build order. modules-order is the Lean environment order
observed by checks/Providers.lean importing FSNames. Standard output is in
modules-order and the empty standard error is in receipts/providers.log.
providers.tsv, provider-objects.tsv and pins.tsv cover the full graph.
lengths.tsv and the source and object manifests bind the seven new modules.
The source checkpoint excludes dev and verified. The original compiled
files are retained separately in verified and identified by objects.sha256.

The strict build was run from the original stock environment via env.sh,
with the published finite and smooth verified directories before stock.
Each of the seven modules has a trust-zero compiler log with warnings as
errors and a separate leanchecker module replay log. There were no warning
exceptions. checks/NamedReplay.lean reads only the new module data and
replays the 179 distinct new declarations on a base imported at trust zero
with Init, IUDecoration and IUInduction. All 54 theorem type and proof
comparisons passed. checks/Axioms.lean independently reports the axioms of
each named theorem. The two raw logs include source, object, order, donor
and driver hashes. No added axioms or sorryAx uses were found.

For an integrity-only check in the retained source directory, run
sha256sum -c SHA256SUMS. This checks all source and receipt payloads.
With the retained objects, sha256sum -c objects.sha256 additionally checks
the seven local binaries. checks/verify.py checks the matching source,
object, donor and original receipt identities. The build, module replay
and audit drivers document the original runs. Do not rerun build drivers
in the custody directory because they write outputs.

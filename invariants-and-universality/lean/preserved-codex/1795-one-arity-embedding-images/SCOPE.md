# §17.9.5 · Embedding images and block comparison at one arity

The new namespace is IU1795.Ordinary.Images. The terminal theorem one_arity_images_17_9_5 is in src/OneArityImages1795.lean at line 29. It applies the published ordinary_weight_roster_17_9_5 to one specified finite n ≥ 2. The manuscript is Boundary-of-Universality.tex at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9, lines 5721–5801, especially the product bits and the embedding argument.

## Inputs and operation law

* The guest g is a supplied Weight.Raw ordinary presentation. AdditiveGuest uses its Sound group and topology laws and commutativity. Its tuple code is in V. The host d is the actual original raw row, with its occurrence and padded basis read from Prepared.includes. All points, operations and maps are set-coded, with PSet.Equiv as equality.
* Hom uses an internal injection E and the homomorphism law on the two actual multiplication graphs. Hom.unit derives the identity edge by cancellation. Hom.readMul proves readback in both directions using determinacy of host multiplication.
* FaceVectors takes a supplied internal graph A from the literal product of axisSet M (TaggedFace X) with segment M ℵ₀ to the guest. It works for any total assignment and therefore applies to a supplied assignment of the printed unit vectors. It neither constructs those vectors nor needs a basis independence proof or a unit norm assumption.
* BasisImages1795 separates the exact internal range, restricts the embedding by Relation.graph and applies Weight.compose. The resulting F in V has the original H.pointData type. PointImages.given, inverseGiven and uniqueValue prove exact lookup in both directions and uniqueness on the same F.
* GuestBlock1795 uses the guest unit and addition graph recursively. For the original slot X M x and List.ofFn p, WordImages.total supplies the guest sum, its image edge and an actual host witness. WordImages.read proves the equivalence with that image for every host witness. Both the sum and the actual value are unique up to ordinary set equality. listedWords gives this part independently of the metric and continuity hypotheses.

## Test and table

MetricGuest supplies a compatible internal distance δ with values bounded by Z in the original dyadic-cut representation, and the translation identity d(x,x+y) = d(0,y). makeGauge constructs the internal graph ν of distance from the identity. Its cut, zero, symmetry and triangle laws are checked. No guest norm graph is assumed as an output of a construction.

TopEmbedding adds continuity and inverse continuity on the image, expressed using preimages of open sets and the subspace topology. outerBasic uses the inverse and the open unit ball to refine to an original host basic open. innerBasic uses continuity to find a guest ball of radius 1/2^j inside the pullback of any host identity basic open. selectTest uses cofinalTests to obtain one suitable token for both inequalities. The selection lemma has no arity, table or basis assignment input.

For a supplied sum z with gauge cut t, the marked hypothesis is membership of the radius 1/2^j in t, equivalently size strictly below that radius. The unmarked hypothesis is nonmembership of radius 1 in t, equivalently size at least one. Window.marked and Window.unmarked prove the two test conclusions. readBit gives the exact membership equivalence on the given table bit and actual word. Bounds quantifies the two numerical hypotheses over the original key, tuple, time, sum and value.

compareTable uses the literal original excludes hypothesis on one table and one order. It returns the same F, the original disagreement, and a concrete Failure of at least one numerical comparison. oneTable applies this to each supplied guest and embedding into a raw listed host. fromWeight obtains the original test and missed table from WeightResult. The terminal theorem keeps U M P g, both original extension alternatives and their exact continuum conditions.

The scope ends at a single arity. It gives no omitted guest, no assembly of blocks across arities, no proof of the printed numerical values or Clarkson inequality, and no whole-theorem claim. A further application needs an actual guest with its compatible distance and supplied vector assignment for which Bounds holds at a suitable arity and the selected radius.

## Evidence

All 13 retained weight-roster proof sources were matched against shalunov/math commit 219e985270603989ec2dcc725c279e78347fa0d3. OrdinaryWeight1795 has Git blob 791c34a57cf1bf7aa310bfcba012761eac2378f8. The existing imports were used unchanged. Only new modules were compiled and kernel-checked.

The file order lists the proof sources. manifests/ordered.tsv records canonical project order, imports, source hashes, public pins, paths and blobs. manifests/weight.tsv records the direct donor modules. manifests/closure.tsv records the complete reachable graph in dependency order. manifests/delta.tsv gives the declaration inventory. manifests/sources.tsv records ordered byte digests.

Each new proof module and checks/ImagesAudit1795.lean has a strict compiler log and a separately named kernel log. The flags were -t0 -j2 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false. receipts/compiled.tsv gives exit codes and receipt hashes. The audit includes the exact donor definitions and new signatures and reports axioms for every new declaration. The raw output is receipts/ImagesAudit1795.strict.log with normalized axiom lists in receipts/axioms.tsv and the module-specific tables. receipts/versions.log records Lean, Mathlib and package pins. SHA256SUMS covers the normal files and evidence, excluding compiler staging and caches.

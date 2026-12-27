# The parameters survive · §13.B.3

The statement is `geo:card-l:force` in [Geometry-of-Measure-Extensions.tex, lines 3537–3573](https://github.com/shalunov/math/blob/a85fb33337f60614bc3a2d5ea1caaa3f3f80f776/invariants-and-universality/Source/Geometry-of-Measure-Extensions.tex#L3537-L3573).
The TeX blob is `da972ca469bce352e9ab5ee6363e88fdb1e833f6`.

The endpoint is [IU.CardinalFoundation.Survival.geo_card_l_force](src/IUActualSurvivalEndpoint.lean#L125).
Use `IUActualSurvivalEndpoint` for the theorem. Importing
`IUActualSurvivalMarked` also gives the results on the original realizing
blocks and marked recovery. The files have the common prefix
`IUActualSurvival`. All paths below refer to this checkpoint.

## Meaning of the statement

The ground is an arbitrary transitive `M : ZFSet` in the original
`IUActualGroundForcing` semantics. The preorder, coded relation and
transitivity come from `InternalForcing M`. The hypothesis `Generic P G`
means the actual nonempty directed upward closed filter meets all dense
subsets in M. The extension consists of the valuations of hereditary
names belonging to M. There is no countability assumption or generic
existence postulate. `SetUniverse` gives pairing, union, Cartesian
products, ω, the internal power set and finite-parameter first-order
Separation and functional Replacement in pure membership.

The conclusion uses exactly the same parameter-free membership sentence
`Survival.everySetHasASharp` as the ground hypothesis. Both use
`Silver.membership`, `Silver.memberStructure` and Mathlib
`Sentence.Realize`. The sentence quantifies over every individual and its
proposed sharp set. The sharp convention is the good-indiscernibles
characterization with complete elementary diagrams. A candidate diagram
uses an early fixed part, representatives for finite patterns and one
later elementary level. It uses the original `Silver.DiagramSet`,
`Inside.syntaxCode`, environment and signed query encodings.

* `sharpFormula_iff` in Validator and
  `sentence_iff` identify the two-place formula and its universal-existential
  closure on arbitrary admissible carriers. `Ambient.DP.candidate` checks
  the stages, class, representatives, both diagrams and blocks. Local
  comparisons quantify over finite formulas on set stages. There is no
  truth set for the whole class of ordinals.
* `SetUniverse.sentence_iff_ordinalSharps` in FromClass gives the precise
  ground characterization. Each set belongs to a relative universe
  for a bounded old ordinal predicate B with a uniformly described
  cofinal class of good indiscernibles. A class description uses sets
  D, K, a finite two-variable syntax code and an ordinal cutoff. Its
  point test above that cutoff uses satisfaction at some set stage
  Lᵢ[D] with parameters the ordinal being tested and K. Enumeration
  derives set blocks for every internal ordinal length by Replacement.
  The proof constructs the additional class interpretation and diagrams.
* The independent theorem `semantic_preservation` in Semantic preserves
  `AllSharp` with arbitrary witnessing classes, internal blocks and
  diagrams, without the uniform description. It needs only `GroundBase`
  besides the preorder, filter and ground sharps. `of_silver_sharp`
  and `silver_ground` give the one-way semantic bridge for the earlier
  rank-initial `Silver.everySetHasASharp hk`. That formula was selected
  specifically at an inaccessible cardinal. No syntactic equality or
  converse equivalence with that separately selected formula is claimed.
  The proof never invokes `Silver.geo_card_l_initial`.

## Proof map

| Printed argument | Checked declarations |
| --- | --- |
| The old parameters | `ground_lists` constructs the condition enumeration. `old_code` and `marked_ground_code` recover the tuple of carrier, order, name, bound, enumeration length and graph in a single L[B]. `Seed.markedIn` constructs the ordinal-domain membership presentation of its entire rooted transitive closure. `MarkAt` gives unique readback via `Inside.decodeFormula` at all sufficiently high levels. |
| Same preorder, names and generic | `restrict_generic`, `restrict_name`, `restrict_val`, `evaluation_graph` and `recover_value` keep literal objects. The extension ordinal code joins the original B with a disjoint interval recording the condition indices in G. |
| Truth and indiscernibility | `DP.force`, `truth_bd` and `truth` give the recursive translation and truth lemma, including implication and quantified names. `aligned_names` and `invariant_force` hold for each condition. `reflect_forced_witness` keeps the deciding condition fixed. `lift_elementary`, `lift_named` and `relative_segment` supply the actual elementary generic cuts. |
| True relative hierarchy | `groundSchemes` and `extensionSchemes` provide the closure used for bounded histories, witnesses and finite truth. `Inner.World.stageValueFor_iff`, `interpret_cut`, `interpret_tail`, `preserved_points` and `ordinals_preserved` use the actual `CutTemplate.levels` and the same ordinal heights. |
| The set of tests | `extension_diagram`, `Certificate.complete` and `Certificate.signed_test` read the signed diagram of one set stage. The last result translates every actual `Bank.Test`, including the empty support and names through the entire supplied ordinal bound. |
| Arbitrary orders and candidates | `Certificate.arbitrary_order` derives well-foundedness from the internal minimum condition and produces the order isomorphism. `Realized` and `Direct` give the quotient by diagram equality, its well-founded membership, elementary ranges, graphs of the prefix systems and unions at limits. `Block.ordinal_before` and `Block.remarkable` give the two term laws. `extension_test` verifies any submitted pair under the ground hypotheses. |
| Original blocks | `extension_original_blocks` fixes a single extension diagram above any named ordinal. Its representatives belong to M. For every internally well-ordered extension set and every lower bound, the graph and image of the realizing block belong to M, even when the order itself is new. |
| Every set | `recode`, `candidate_above`, `extension_parameter` and `geo_card_l_force` use arbitrary extension elements. The early fixed part on the ordinal-code side contains the generic and the full rooted transitive closure of the parameter. |

## Verification and identity

* Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`,
  Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
* [Public source crosswalk](evidence/public.tsv) checks the TeX source
  and 39 imported public blobs at the printed revision.
  [Ordered manifest](evidence/all-ordered.tsv) gives the original pins,
  source paths, SHA-256 values, Git blobs, object identities and book
  imports. All 94 modules are reachable from Marked. The first 39 are
  public inputs. The 53 new modules through Endpoint and the two
  downstream results total 634,234 bytes and 13,885 lines.
* [Module receipts](evidence/all-receipts.tsv) index the strict compiler,
  native, named checker and fresh import results. Each module has an
  evidence directory with preflight, strict, kernel, audit input and audit
  output. Strict options include `-t0 -DautoImplicit=false
  -DrelaxedAutoImplicit=false -Ddebug.skipKernelTC=false
  -DwarningAsError=true`. Each replay names only the new module.
  The [axiom report](evidence/all-axioms.tsv) covers 1,031 declarations
  including 784 theorems. It permits only propext, Classical.choice and
  Quot.sound. The original 33 relative and Silver modules were hash
  checked without replay.
* The endpoint checkpoint retains its original manifests without the
  `all-` prefix. The later [verification](evidence/completion.log) confirms
  they are exact prefixes of the full manifests. The Translate directory
  includes the original failed audit input and output. The scanner had
  mistaken a word in a documentation comment for a declaration. The
  corrected audit imports the same object. The final checks use the actual
  declaration lists. The final reporting script counts 1,031 audit
  entries plus the header.
* [Source checksums](evidence/sources.sha256) cover the new Lean files.
  `PORTABLE.sha256` identifies source, scripts, this document and text
  evidence. `SHA256SUMS` also covers retained native and Lean outputs.
  `providers/SHA256SUMS` is the original preflight inventory of installed
  public forcing inputs. Six occur in the final dependency graph.
  The scripts record the original workspace layout. The local Git tree
  response used for metadata validation is excluded from portable evidence.
  Its truncated portion was supplemented by direct public GitHub blob
  metadata for the six forcing imports. The public input source copies,
  build caches and previous checkpoints are outside the portable set.

# §16.3.7 for set-coded binary families

Import `IU1637NamedOmitted`. The main declaration is
`IU1637.Normal.named_omitted_coordinate_and_add`. The local equivalence
is `IU1637.Normal.named_iff_covers`. All new declarations are in
`IU1637.Normal`. The twelve source modules in `src` extend the unchanged
`IU1637Omitted` and the public `ExactTransfer1631` on the same
`EastonBV.Name (EastonGround.PosetRO P)` carrier.

## Statement map

The [original lemma and proof](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Boundary-of-Universality.tex#L3429-L3456)
use the ground covering cost defined just above the lemma.

- Lines 3430–3432 give `ρ.IsRegular`, `IU1637Cohen.Radii ρ lam κ θ`,
  `IU1637.Preserves P` and `IU1637.Words P ρ θ`. The θ × ρ⁺ indices
  name words. The independent bounds λ and κ determine the guest and
  host squares. The bound μ is the cardinality bound for the host family.
- Lines 3432–3438 use `NamedSupports` and `HostOn` for each host, with
  `IU1637.Complete`, `IU1637.Split` and `IU1637.Reduces`. A fixed set
  of at most κ words and a fixed order Q precede each choice of the whole
  ρ-label probe map. At most ρ further words are needed. Each strengthening
  of the common reduction is compatible with both opposite extensions.
  The host comparison is only required below b. Neither b nor the indexing
  graph needs to belong to Q’s complete algebra. `interpret_basic` and
  `readable_mono` lift the fixed host to the enlarged complete order.
  `host_on_iff` and `normalized_cover` choose total host representatives
  equal on b. `named_retention_iff` converts the actual retained names
  to the exact `IU1637.Retention` of the old receiver, and back.
  `local_named_retention` recovers host and probe names on one enlarged
  order even for a probe graph typed only on a specified Boolean part.
- Lines 3439–3441 are `named_omitted_coordinate_and_add` in
  `src/IU1637NamedOmitted.lean`. For every positive Boolean b the first
  clause gives `NamedLower` from preservation, support and named coverage.
  The second gives the same conclusion on the original `AddPoset ρ θ`
  from regularity, the radii, ρ ^< ρ = ρ and coverage alone. The head
  checks in `HeadNamed1637.lean` expand the conclusion to an actual
  ground cover indexed by μ, Cᵛ(θ,κ,λ) ≤ μ, and zero Boolean truth of
  collapse of that old least cost. They use the bare graph size test.
  `named_below` and `add_named_below` give zero existential truth for
  smaller covering families under the respective hypotheses.
- Lines 3444–3450 use the unchanged receiver after `normalized_cover`.
  The list represents the original M on b, with fixed supports before
  the choice of guest. A basic condition below b is used only to apply
  the receiver. Its `choose_request`, `retained_names` and
  `fixed_ground_cover` implement the common probes, quotient obstruction
  and projection of supports. Lines 3451–3456 use `add_named_supports`
  and the second clause of `IU1637.omitted_coordinate_and_add`. The
  previously certified closure, chain, preservation and coordinate
  arguments are imported intact.

## Binary normalization

`point` is the ordered pair of the two checked ordinal labels. `valid`
says that every member belongs to the square. `matrix` is literal
membership at the pair. `matrix_code` and `matrix_ext` give realization
and local extensionality. `boundedCover` uses the original graph size
test on the arbitrary set M, requires every host to be valid and
quantifies over every valid named guest. `bounded_eq` shows equivalence
to `namedCovers` because the empty relation forces a host to exist.

`namedRun` tests both implications between guest membership and host
membership at the actual pair of graph reads. Each whole label graph is
chosen before testing entries. We use the §16.3.1 convention `typed`
for functionality on checked keys, with `Raw.label` enumerating those
keys. `local_labels` uses the public ordinal completion on the piece
where a graph is typed. The cells agree there and complete to a disjoint
total partition. `labels_graph` realizes any such partition globally.
`read_pair_on`, `run_iff` and `represented_eq` prove the two directions
including equality of the Boolean joins over the two maps.

`named_index` uses the actual `IU1632.Raw.enumerate`. `Indexing.exact`
identifies membership on b with a join of equalities to graph reads,
allowing repetitions and mixtures. `two_families` gives the conditional
comparison for separately bounded guest and host sets. `named_iff_on`
handles all valid guest names. `named_iff_covers` specializes to the
unchanged `IU1637.Covers` on the same basic condition. Theorems
`binary_family_to_list`, `binary_list_to_family` and `family_eq_matrix`
remove any need to preselect the list and give equality of the full
existential truth values.

The actual public `IU1631.System.family_to_list` in `Families1631.lean`
line 46 requires all κ-colour targets. `system_list_covers` applies it
to that input, reads its list, uses two checked colours, transports the
decoder output and proves binary coverage on a refinement.
`system_to_named` then constructs a binary covering set. The main binary
theorem uses the separate membership specialization and needs no κ-colour
coverage hypothesis. The semantics throughout are Boolean-valued names
and cardinal noncollapse in the public formulation. No external generic
filter or transitive model is postulated or constructed.

## Exact check

The [45-module selector](source-selectors.tsv) maps each name to exactly one checked source path and keeps the original source and object digests. The [source order](source-order.txt) lists the twelve new checked modules. The previously checked [Boolean-valued matrix receiver](../1637-omission/IU1637Omitted.lean) and [§16.3.1 transfer](../1631/src/ExactTransfer1631.lean) are selected unchanged; this package supplies the missing normalization and coverage bridge for actual set-coded W-names. No earlier proof files were duplicated.

[Original strict/stock kernel checks](checks.tsv), [compiler transcript](receipts/compiler.txt), [named kernel replay](receipts/kernel.txt), [fresh closure replay](receipts/fresh-kernel.txt), [expanded endpoint](receipts/expanded-head.txt), and [standard axiom audit](receipts/axioms.txt) are exact original outputs. The checks use stock Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

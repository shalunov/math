# One copy, §3.1.1, internal ZF+AD work

**Scope.** Conditional internal ZF+AD proof component. The declaration `IU311Internal.printed_canonical_3_1_1` is not part of this source package; the [complete theorem in both readings](../311-whole/README.md) is checked separately.

The pinned original is [Canonical-Equivalences.tex, lines 14–191](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Canonical-Equivalences.tex#L14-L191), Git blob `1d028a0c2a0ed9245c28009f3adf898ee71ba9a0`. The theorem is at lines 54–76. The delivery contains only this development, its immutable public inputs and audit records.

## Verification

Use Lean 4.35.0 commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`. Mathlib was pinned to `56a005855ea17e0b0958f73ec801ae140b0a1679` in the workspace. The graph uses stock Lean directly and imports no Mathlib modules. From the extracted root run `bash checks/check.sh` with this Lean on PATH. The script builds into a fresh temporary directory and requires only Lean, Python 3 and standard shell tools. The repository is unnecessary.

* `pins/source-order.tsv` gives the selected sources in actual build order with Git blob and SHA-256. The first 23 vendor modules are from [the §823 source roster](https://github.com/shalunov/math/blob/c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32/invariants-and-universality/lean/preserved-codex/823/source-order.tsv) including the original CohenModel, IU823Sem, IU823Def, IU823Runs, IU823Interpret, IU823FusionFO and IU823NoI. Only these dependency modules were built. The final §823 theorem was excluded. The remaining 8 vendor modules are the category-only closure from [the §821 public receipt](https://github.com/shalunov/math/blob/92b9a32e2e128a06815719ddd8cb05c67257cca6/invariants-and-universality/lean/preserved-codex/821/receipt.tsv), Git blob `d5c8ae7d5474bca312abec403dcd2e3ace570fe9`. No transitive models or unpublished source were used. The full upstream rosters are reference metadata. Their binary hashes do not refer to this build.
* `pins/modules.txt` is the ordered 30-module local delta. `pins/named.txt` lists the named endpoints. `checks/Replay311.lean` reads the new declarations over an independently imported public base of IU823Interpret and J821Category. It rejects partial, unsafe, new axiom, shadowed and conflicting declarations. It calls Lean's kernel replay and traverses each named dependency closure, accepting only the standard axiom trio. `checks/Signatures.lean` separately checks the heads, prints axioms and expands the main contracts. All local modules are strict with auto-implicit parameters disabled. The exact transcript is `receipts/check.log`. No binary is supplied or presumed portable.
* `SHA256SUMS` authenticates the package files, except itself. Source bytes, rather than externally stored compiled objects, are the inputs to each verification.

## Owner and consumer signatures

Import `IU311Printed` for the family and output definitions. Import `IU311Readout` for the two aliases and the projection. Import `IU311Actual` for all of the checked delta including the arbitrary-model selector. All the names below are in `IU311Internal`.

```lean
def InternalOwner.{v} := ∀ M : IU823FO.Model.{v}, IU823FO.AD M → Printed311AD M
def OrdinalOnly.{v} := ∀ M : IU823FO.Model.{v}, IU823FO.AD M → Ordinal311 M
theorem consumer_projection (h : InternalOwner.{u}) : OrdinalOnly.{u}
theorem ordinal_of_printed (h : Printed311AD M) : Ordinal311 M
```

The projection uses the empty list family and keeps the very same graph witnesses. Neither alias has a proved inhabitant here. The input for §3.2.1 and §3.2.2 is precisely `OrdinalOnly` when it becomes available. It expands in IU311Carriers to every `Family M I ar ord M.Ordinal`, then one pair of actual objects e,l with `Copy M e l` and `OrdinalAnswers M I ar ord e`. These consumers need no selector, topology or new carrier. `On` is the exact graph on its internal domain with IU823FO.read. `Vector` uses internally padded countable sets and `Input` uses distinct countably infinite sets. `act` is the internal graph of composing the tuple with e. `EqualShape` includes bottom and every finite meet, including the full column at the empty meet. The projection's first open dependency is `InternalOwner`, or a separately proved list-free specialization on precisely these definitions.

## Crosswalk

| Printed lines | Checked content |
| --- | --- |
| 14–26, 54–76 | IU311Objects, IU311Carriers and IU311Printed define the owner target using the original membership model. The two internal ordinal indices allow independent family lengths. Arbitrary operation graphs on all valid inputs have no regularity premise. Empty, repeated and padded source enumerations are allowed. The unary clauses use arbitrary internal finite indexed families and nonempty positive masks inside their union, including the singleton-family case. The printed conclusions here are a proposition, not a proof. |
| 77–87 | IU311Marked forms actual presented tuple graphs with defaults on invalid tuples. IU311Move and IU311StreamSwap prove invariance and the zero-one implication by internal swaps fixing each mark. Stream richness supplies those swaps by finite packing. This treats individual membership fibres. The combined ordinal readout remains open. |
| 88–101 | IU311Marked gives an internal enumeration relation, a formula and its totality on all completions. IU311Coding encodes each padded stream by a real, including presence bits. IU311Indices and IU311Chart code the free coordinates bijectively by omega inside M, using the least closed subset of omega for the bijection. Both directions of the cylinder comparison are proved. The no-free-slot case is separate. A single actual call to `IU821FO.printed_local_selection_category_821` suffices for that relation. With marked BP and the explicit category rules, `selected_labels` enumerates the intrinsic labels. There is no family-wide selection. |
| 102–110 | IU311Witness, IU311Windows and `actual_sufficiency` handle the inclusion from labels to actual occurrences, deriving the slot-window enumeration. `intrinsic_witness` and `unite_witness` still require the forward row-core inclusion `RowDirection`. |
| 111–121 | `actual_cross` in IU311Actual proves two-sided shared-mark retention from geometry, marked regularity and the two relative section interfaces. IU311Recode gives a common injective numbering of the union of the two sets of marked points, including the empty and overlapping cases. Locations and columns can differ between sides. The coded bad sets use no selector. `unite_intrinsic`, `unite_hits`, `unite_cross` and `unite_witness` consume one ordinal-union law after forming the graph by definable replacement. Apply successive ordinal unions for multiple index variables, leaving the finite patterns to the countable roster. No family of covers or lifts is an input. |
| 123–149 | IU311Sections proves good sections by projecting every basic tail patch. IU311Finite, IU311Supply, IU311Fill and IU311Together give simultaneous finite filling, with one graph on new slots for all old assignments. All old payload values are excluded. IU311Avoid proves avoidance of a fixed label by changing a free digit, then of a single countable list by internal countable intersection and a section argument. Producing the countably staged arrays and the raw pools subject to all the tests is open. |
| 150–164 | IU311Readout identifies actual presented operations on any individual complete enumerating board. IU311Least proves existence of a minimal marked witness in any internal catalog containing a witness and its forced inclusion in another marking when the cross test passes. No catalog of all required realizing boards has been constructed here. |
| 165–182 | IU311Symbols replaces finite sorting by a continuous tree-of-prefixes code for finite sets, with the copy index in a separate channel. The injectivity proof separates one point from an internally finite set. `from_raw` constructs the internal e and padded lift l from parametrized disjoint dense raw Cantor pools. IU311Decode proves exact range by internal stack words and IU311Borel proves the lift using a single internal diagram with open leaves and a checked root graph. The copy is injective and infinite even for empty input. IU311Supply proves the exact nonbottom occupied columns and both directions of shape preservation. IU311Support gives the intersection object, payload finiteness, necessity for a board containing the marked points and transport of their columns. IU311Fresh shows how to remove any one unmarked point by an internal transposition after diagonalizing outside the entire tuple. |
| 183–191 | The full unary and Boolean-cell obligations are in `Sections`. No checked conclusion on varying lists is claimed. |

## Open proof obligations

1. Bind `MarkedBP`, `CategoryRules` (base, hit and countable intersections), `FromSlices` and `ToSlices` on the actual marked graph spaces. The public §622 category/fusion result at 92b9a32e2e128a06815719ddd8cb05c67257cca6 uses a different vocabulary of finite boxes and incident relations. Its `IU622F.countable_KU` for countable sections is not the two-sided residual section equivalence here. A comparison with those codes and witnesses is still required. No generic owner result was duplicated. The separate selection operation itself is now bound at §821.
2. Prove `RowDirection` for an actual invariant list. It is exactly the forward implication at lines 102–110. The reverse inclusion does not imply it. Prove the ordered combined readout test and countable roster of internal patterns, including the advance unary tests. The well-ordered exception aggregation `Unite` requires the actual §611 model and topology bridge.
3. Derive the simultaneous raw parametrizations with the required good tests from the external all-arity fusion result, then perform the alternating insertions and extensions through internal omega. The finite filling proof establishes neither the full countable recursion nor success of every array. In particular `Raw` contains density and disjointness only. It does not assert avoidance or any prescribed answer.
4. On those arrays, transport fixed marks across shapes and arities and complete both directions of the global support identity. Assemble the unary and Boolean conclusions, including infinite blocks for empty support, and one omitted Cantor set. No assumption containing the desired output family is used as a substitute.
5. The protected ZFC declaration `OneCopy.ZFC.zfc` was unavailable as an authorized installed source. No protected workspace was touched. There is no two-arm join.

These are structural proof gaps. No additional axiom, ambient determinacy, model existence or transitivity has been used to fill them.

### Restoring the public source inputs

The 31 immutable `vendor/` modules and the pinned TeX are not duplicated in this release. Restore the exact blobs from a local Git checkout containing the pinned objects before running the original check script. From this directory, run the following (set `REPO` to the repository checkout):

```sh
mkdir -p vendor
awk -F '\t' 'NR>1 && $2 ~ /^vendor\// {print $2, $3}' pins/source-order.tsv |
while read -r path blob; do git -C "$REPO" cat-file blob "$blob" > "$path"; done
git -C "$REPO" cat-file blob 1d028a0c2a0ed9245c28009f3adf898ee71ba9a0 > pins/Canonical-Equivalences.tex
bash checks/check.sh
```

The receipt and Lean sources are the original output; this documentation changes no proof or dependency. The pinned inputs were all compared with live public blobs.

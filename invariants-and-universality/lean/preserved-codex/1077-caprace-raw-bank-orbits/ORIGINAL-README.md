# Caprace raw and bank components

This finite incidence result supports §10.7.7. The endpoint IU1077ComponentReadback.lean contains reflection_readback, raw_bank_orbits and component_dichotomy in IU1077.Cap.Development.Incidence.Sewing.Pattern.

## Mathematical content

1. IU1077JReflection uses the original permutations R = D.rawMate, B and J = B ∘ R on D.Occ. It proves B = J R and R J R = J⁻¹, reflection of forward and backward iterates and integer powers, and preservation of SameCycle under R.
2. IU1077RawBankReach defines RawBank by an actual raw stroke or actual bank stroke. The generator lookup is R i = j or bankMate i = some j. At a free occurrence the bank portion of a J step contributes only reflexivity. The equivalence closure connects i to j exactly when j lies on the J orbit of i or on the J orbit of R i.
3. IU1077OrbitParity uses SameCycle.exists_nat_pow_eq on the finite original occurrences. If J^k i = R i, then k = 2m would fix J^m i under R, contradicting the fixed-point-free raw matching. For k = 2m+1 the occurrence J^(m+1) i is fixed by B, hence free. Conversely a free occurrence j has R j = J⁻¹ j, and reflection transports the criterion around its orbit.
4. IU1077ComponentSplit identifies the orbit image under R and proves that a component with a free occurrence is one J orbit. A component without one is the union of two distinct disjoint J orbits interchanged by R, and every occurrence in it is a stem.
5. IU1077ParallelStrokes handles coincident raw and bank endpoint pairs with both original colours. Such a pair is exactly the singleton-orbit case, with two distinct singleton J orbits in the component. Empty ports yield empty occurrence and address types.
6. IU1077ComponentSites uses the checked first positive return. Strong induction on the iterate cuts off one such return at a time, starting the remaining walk at the frozen partner. The two free occurrences in a surviving component are exactly site a and site (pair a), and are distinct.

Only the actual raw and bank relation is classified here. The argument leaves stem-only components possible and makes no assertion about the T and same-cut relation, PreWeld, Joint, root identifications, topology, planarity, Euler, surfaces, CAT, hyperbolicity, group existence or the full numbered theorem.

## Source and evidence

The immediate provider is IU1077ExcursionReadback.lean, Git blob d9173ccd9512f7332f1517736fdf460379a908bf in shalunov/math commit 11cd87e904fa6bb0fc6bb03a235f9206fd6d0648 under invariants-and-universality/lean/preserved-codex/1077-caprace-first-return-excursion/src. The previous source and receipt pins are in excursion-inputs.tsv. The frozen inventory records all 237 original object identities. All matched before the new build. No predecessor was rebuilt.

The src Git tree is f1fea89ba9223cf18e252a1eb84b9b6ecc186d9a. ComponentHeads.lean and heads.log record the input type check. The order file lists seven new mathematical modules and the audit. Each has its own strict trust-zero compiler and named leanchecker receipts. The audit checked 54 named theorem types and axiom reports and expanded closure and standard axiom checks over 66 declarations. The allowed axioms are propext, Classical.choice and Quot.sound. The toolchain was Lean 4.35.0 with Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

The following commands verify the source, import, object and receipt bindings without running Lean.

    sha256sum --check --strict SHA256SUMS
    python3 verify-receipts.py

For a fresh build use a separate directory with src, order and verify.sh, with the pinned lean and leanchecker on PATH and the frozen input closure and Mathlib dependencies on LEAN_PATH. Run bash verify.sh there. It creates fresh logs and its own object directory. The original logs retain absolute paths to the original build. The archive excludes compiled objects.

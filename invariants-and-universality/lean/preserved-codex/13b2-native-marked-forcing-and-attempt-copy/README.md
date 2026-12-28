# §13.B.2: Marked generic ZF and transitive branch limits

Checked partial of the [published monograph](../../../Invariants-and-Universality.pdf), not an addition to numbered coverage.

- [Actual marked generic ZF image and Infinity](src/SharpMarkedNameInfinity.lean#L29). In the original interpretation of the given forcing and generic, the image of the old marked names gives a transitive inner class, with all true receiving ordinals and the actual receiving omega. The proof supplies the relative Power Set, Separation and Replacement operations and genuine quantified forcing truth. The forcing and order parameters are required to lie in the old literal marked class. No Choice or arbitrary new-set sharp is asserted here.
- [Actual attempt-tree branch copy](src/RelayAttemptBranchCopyNative.lean#L11). The original finite attempt stock and compatibility tests give a genuine internally coded tree. A specified actual internal branch, with the stated exact enumerations, gives one internal path and commuting membership embeddings on the same models. Absence of an actual branch yields an ordinal ranking in the associated checked construction. [Transitive direct limit](src/RelayAttemptIterabilityNative.lean#L46) then gives an actual cofinal branch in the original diagram and a transitive direct limit with an internal membership embedding into the supplied target, factoring the given root map. No existence of a valid branch, elementarity for every formula, or determinacy is claimed.

## Verification and reproduction

Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc), Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. This is a local verification record, not a new hosted or network-cold reproduction.

[Source order](SOURCE-ORDER.txt) lists all 1,406 project modules. [New sources](NEW-SOURCES.tsv) covers 182 exact originals; the REUSED-PROVIDERS tables specify 1,224 sources reused by immutable public byte identity. Verify each path against the recorded size and SHA-256, and copy the exact bytes as MODULE.lean in one isolated build directory. With it and the pinned stock Mathlib package objects on LEAN_PATH, compile in source order:

    lean --trust=0 -DautoImplicit=false -DwarningAsError=true -o MODULE.olean MODULE.lean
    leanchecker --verbose SharpMarkedNameInfinity
    leanchecker --verbose RelayAttemptIterabilityNative

Run the final two lines only after the sources have been compiled. The seven audits in [entrypoint receipts](receipts/entrypoints.txt) use only the standard axioms. [Verification table](verification.tsv) binds each new source to its checked object and compact check identities. No build objects are distributed.

The manuscript and the complete-theorem tally remain unchanged.

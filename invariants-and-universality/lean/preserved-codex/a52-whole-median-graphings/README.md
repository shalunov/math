# A.5.2: Two-dimensional median graphings

[`IUMedian.appendix_A_5_2_complete`](Lean/IUAppendixA52.lean#L115) formalizes the [numbered result](../../../Source/edition-xi-median.tex). For standard Borel median graphings with the prescribed uniform degree and cube bounds, the Borel and ordinary asymptotic dimensions agree with the component law. The uniform local radius and separate hyperfinite action application are also checked.

The main graph theorem does not assume an amenable action or labels. The action application has its own explicit hypotheses and is not counted separately. Only exact dependencies of the combined endpoint are included; separate arithmetic anchor tests are not inputs.

## Verification and replay

The original strict replay and independent named replay passed. The combined endpoint uses only the three standard axioms. See [verification](receipts/verification.tsv) and the [exact source order](receipts/source-order.tsv). The latter lists all 63 production modules. 11 are reused at immutable public revisions; a dot marks this checkout.

Use stock Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` with the monograph’s Lake lock. Load the listed sources in order, checking the input digests. Compile with `lean --trust=0 -DautoImplicit=false -DwarningAsError=true` into an output directory first on `LEAN_PATH`, preserving the listed module names (use slashes for dotted names). Run `leanchecker -v IUAppendixA52` against those objects. No compiled objects are included here.

The eight original median sources are reproduced unchanged. Existing BorelProof and Lusin–Novikov attributions and associated licenses are preserved.

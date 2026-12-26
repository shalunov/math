# Corollary 2.5.5 · Several fields and countable sets of classes

The unconditional theorem in src/JumpConclusion.lean is

    InvariantsUniversality.LeastSupports.IdealJumpPortable.printed_2_5_5 :
      Conclusions OneColumn ∧ Conclusions ℕ

The source uses the public InvariantsUniversality.LeastSupports.IdealField namespace for OneColumn, CellBase, sameP, SigmaIdealField, BorelCCC and BorelPositivity. Each CellBase L is (L × ℕ) → ℕ → Bool. OneColumn is the subtype of {0} in ℕ. The second carrier uses ℕ directly after a proved relabeling of the universal subtype. The finite exceptional rows in sameP may depend on the column. Copy requires continuity, injectivity and equivalence of equality separately for every cell. Copy.same gives equivalence of sameP on the two sides.

## Original text and proof correspondence

[Least-Supports.tex, ls:idealjump, lines 1314–1364](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Least-Supports.tex#L1314-L1364) includes the final two containments through the end of the proof. Lines 890–894 define primeness, 1034–1051 describe the class ideals and 1078–1083 specify the arrays. Lines 1239–1251 give the field hypotheses.

* Lines 1315–1328. JumpData.Field carries its own Polish target and Borel structure, ideal assignment, invariance of that assignment, countable chain condition on Borel sets, positivity test with every added standard Borel parameter in Type, analytic relation and positivity at every input. Here and below JumpData and similar names identify files. BoundedChoice asks for one copy and one finite set per field hitting every section over that copy. RecurrentChoice adds the occurrence of every selected point over every source class on the very same copy. Conclusions gives the iff for ordinary hits and the strengthened forward direction for every positive bound sequence.
* Lines 1337–1342. JumpLower.prefixField takes the first n bits on a bijective enumeration of the array bits, singleton sections and the ideal consisting of the empty set. Using these fields at all indices, distinguishes and necessary show that any k distinct images force m n ≥ k eventually. Taking k = M + 1 rules out every bounded subsequence.
* Lines 1344–1348. JumpTags forms the countable disjoint sum of the actual targets. The ideal is small exactly when all inverse images in the summands are small. The Borel test is a countable union of the given parameter tests. JumpData.countable_ccc separates a disjoint positive family by the coordinate detecting positivity. Analyticity follows from continuous tagged images and countable union. tag_positive and total_read connect the tagged relation to each original section.
* JumpPrefix assigns each field i to k i = Nat.log 2 (m i), with one patch for each binary word of length k i. live_finite follows from divergence, with no assumption of monotonicity. The tagged relation has a closed witness from analytic_closed_projection. JumpFrame stores the fresh tag and empty witness words until activation. At activation Frame.current proves positivity at every base and countable rank because the prescribed prefix still selects just one column. Subsequently it uses the stored residual positivity of the finite family of descendants.
* JumpBank passes all live patches together, even the empty family, to the public fresh_box, bank_split and marked_refinement. JumpStep doubles the columns, preserves the routed descendants, advances the words, nests closures and shrinks diameters. It preserves every countable rank on the refined base. JumpFuse takes a single reference in the nested compact bases, protects each mark by the later tail bounds and invokes cell_limit once. JumpLimit starts a patch at its own level and restricts the closed witness to its clopen tag before applying common_limit to that route on the same copy. Thus every field receives actual relation members. The public single-target next_level and fuse_levels are not the simultaneous argument.
* Lines 1348–1351. JumpPositive.recurrent_subtype takes the finite image of the limits and uses 2^(k i) ≤ m i. JumpPrefix.force_self gives hits and force_same changes only finitely many input bits, so each chosen point occurs over every sameP class. JumpPositive.recurrent transports column labels. For Common, Invariant requires the extra invariance of the relation itself. invariant_common applies Copy.same to move a chosen occurrence to the desired input.
* Lines 1330–1334 and 1353–1364. JumpClass.Target uses an analytic setoid graph and proper sigma-ideals on the class subtypes with relative Borel CCC, compatibility across names of one class, and the smallness test with arbitrary added standard Borel parameter. Only analyticity is required of the graph. The trace ideal uses every list entry. Compatibility gives invariance, countable_ccc gives the chain condition and trace_test applies the strong test with the source array and parameter together. Entry positivity follows from properness of its own class ideal. JumpPrime encodes all pairs of list coordinates and entry positions at once. ProductJump means equality of ranges in the actual quotients. The union of the classes represented by the finite hits covers each list. Occurrence on each source class, Copy.same and the homomorphism property give the reverse inclusion. Prime yields a continuous injective Borel self-reduction with a fixed countable set of represented classes for every coordinate. No quotient selector is used.

## Verification

The independently written portable source builds on the exact published [§2.5.4 provider order](https://github.com/shalunov/math/blob/d395aff5f108e051d8d24cee511785c03e90b793/invariants-and-universality/lean/preserved-codex/254/source-order.tsv). All 48 public source and object identities were authenticated in the original run; 47 are loaded (the old audit module is excluded). The proof uses Lean 4.35.0 and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The original [source-bound strict receipt](receipts/build.tsv) records zero exits for all 14 proof/audit files and the two check drivers. The [independent kernel receipt](receipts/Kernel.log) checks 260 declarations in the 14 new modules against the exact imported base. The [named audit](receipts/JumpAudit.log) checks the [37 named declarations](receipts/theorems.tsv); the endpoint depends on `propext`, `Classical.choice` and `Quot.sound`. [Here](provenance/source-order.tsv) are the exact new source Git/SHA and nominal direct imports. The proof and check files are byte-identical to the original verification package. Publication did not rebuild. `SHA256SUMS` covers the normal files published here rather than the original archive.

## Independent replay

Use a fresh extraction, a checkout of shalunov/math at d395aff5f108e051d8d24cee511785c03e90b793, and the pinned Mathlib checkout with its stock dependencies built. Use the exact Lean release on PATH. Set MATH_REPO and MATHLIB to those two absolute directories. Run from the extraction root using Bash. The provider verifier reads source only. Supply authenticated matching public objects including any module sidecars in public/ if available. The loop compiles missing providers in dependency order with their own source directory as Lean root.

    set -euo pipefail
    sha256sum -c SHA256SUMS
    lean --version
    test "$(lean --githash)" = eb6cafb7290e8bd5f2937522d8d804f58f02bafc
    test "$(git -C "$MATHLIB" rev-parse HEAD)" = 56a005855ea17e0b0958f73ec801ae140b0a1679
    mkdir -p public obj
    export LEAN_PATH="$PWD/obj:$PWD/public:$MATHLIB/.lake/build/lib/lean"
    for dep in "$MATHLIB"/.lake/packages/*
    do
      export LEAN_PATH="$LEAN_PATH:$dep/.lake/build/lib/lean"
    done
    python3 checks/public_inputs.py "$MATH_REPO" > provider-paths.txt
    while IFS= read -r p
    do
      o="public/$(basename "$p" .lean).olean"
      if ! test -f "$o"
      then
        lean --root="$(dirname "$p")" -j3 -o "$o" "$p"
      fi
    done < provider-paths.txt
    opts=(-j3 -DwarningAsError=true -DautoImplicit=false -DrelaxedAutoImplicit=false)
    while IFS= read -r file
    do
      lean --root=src "${opts[@]}" -o "obj/$(basename "$file" .lean).olean" "src/$file"
    done < order.txt
    lean "${opts[@]}" --run checks/Kernel.lean
    lean "${opts[@]}" --run checks/Order.lean > replay-order.tsv
    # Compare the provider and declaration identities to the included receipts.


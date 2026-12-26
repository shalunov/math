# Theorem 3.2.1, Canonical equivalences — internal consumer

**Conditional. No complete numbered result is claimed.** This package contains the new proof of the internal classification and the reduction to one common binary ordinal projection. The printed statement and proof are [Canonical-Equivalences.tex, lines 193–257](https://github.com/shalunov/math/blob/6fcbf322f7427c66d562949b1380a8b2cf5c36c9/invariants-and-universality/Source/Canonical-Equivalences.tex#L193-L257), with the two readings at lines 14–28 and columns and shapes at lines 47–52. The Git blob is 1d028a0c2a0ed9245c28009f3adf898ee71ba9a0.

## Exact boundary

The terminal declaration in src/CE321AD.lean is

```lean
theorem CE321.eqcanon_internal_of_ordinal_projection (M : IU823FO.Model.{u})
    (source : IU823FO.AD M → CE321.OrdinalProjection M) :
    IU823FO.AD M → CE321.Conclusion M
```

The remaining input is an actual producer of that source type from §3.1.1. It must work over the same possibly nonstandard model M. Its precise consumer interface is in src/CECopy.lean, lines 67–83. It asks for one map with a Borel lift, preserving joint shapes and giving constancy of coded binary readouts on distinct input positions of nonempty internally finite index sets. The internal sigma algebra test uses all internally coded sigma algebras containing the coordinate generators on enumerations with blanks. Adapting any other upstream representation of finite positions or Borel codes is still required. No claim of access to an upstream development or the ordinary CE.eqcanon_zfc declaration is made. Neither the protected ordinary proof nor a proof combining the two readings is part of this package.

CE321.from_coherent also accepts the earlier boundary of one actual Copy and equality on equal joint shapes. CE321.mixed and CE321.common_copy prove the consumer reduction to the binary projection. All map, arity, quotient and isomorphism tables are model objects. Reading arbitrary input codes by IU823FO.read permits every internal map represented by its graph. The equations concern evaluation on the stated domain. For output coding the common answer set in the converse is the internal power set of the tagged tuple domain.

## Correspondence with the printed argument

* CEObjects, CEFinite, CERel, CEPowers and CEAccepted use definable separation, replacement, Kuratowski finiteness and induction in M. The greatest kernel is obtained by multiplying the finite family of all reflexive accepted relations, which includes the accepted equivalences. This gives an idempotent product immediately. Laws.stabilize additionally gives a model-coded repeated-squaring trace that reaches a fixed point.
* CESupply, CEShape and CETriple realize every compatible edge and triple with disjoint infinite supplies of singleton reals indexed by the internal pairing operation. Joint shapes are least meet-closed relations containing the actual columns and both endpoints. CEAnswers derives the laws from simultaneous equality, including the two downward-closure triangles.
* CEQuotient, CEBook, CEConverse, CETransport, CEArbitrary, CEGroupoid and CERecovery build the class and operation graphs, encode permitted isomorphisms, identify their full preimages, and construct answer classes for arbitrary coded quotient presentations. System.recover and System.testIso express recovery. CEFilters and CERecovery give principal-filter tests on real columns, separation and arity-wise finite codes.
* CEProfile and CECompress identify repeated positions by a joint-shape profile, including coincidences across sides. CEReadouts, CEOrder and CEIndex code all mixed binary tests and prove that their index has an internal well-order. CECopy treats empty inputs separately. CE321AD assembles all of these results for one map.

## Source and verification

The [public source order](https://github.com/shalunov/math/blob/c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32/invariants-and-universality/lean/preserved-codex/823/source-order.tsv) supplies exactly the first eight modules through IU823Pair. See receipt/pins.tsv for paths, Git blobs, SHA-256 and direct imports. The two authorized base objects were checked against their original source bytes and object hashes before import. The source release is c7e3d17e4b4a9972e2fd427c2da244c82fbe8d32 in shalunov/math. Its lean-toolchain blob is a6aff065db2882c535684f8c5bcd4f16e9a23915, and lake-manifest.json blob 3316f7c70744059914cf66cb228a68621300f39b pins Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The used import closure is stock Lean plus the eight public modules. No Mathlib module and no §8.2.3 theorem module is needed.

Use stock Lean 4.35.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Linux x86-64. With the compatible objects in obj/ and the stock binaries on PATH, python3 replay.py checks the object pins, then the 24 changed sources in order and the audit. It writes to verify/ and receipt/ in that working directory. Use a fresh working directory. The archive deliberately omits all dependency sources, binaries and cache files. SHA256SUMS covers the original delivered files. Compiler and separate verbose named leanchecker logs are under receipt/checks. The real signatures, expanded interfaces and theorem-by-theorem axiom checks are in receipt/audit.log. The checker replays only the named target's declarations against its imports.

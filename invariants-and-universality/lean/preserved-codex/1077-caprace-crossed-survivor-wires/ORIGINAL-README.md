# Crossed Raw/Bank wires on surviving routes

This finite incidence result supports §10.7.7. The endpoint IU1077WireReadback.lean contains wire_saturation, survivor_wires and crossed_sites in IU1077.Cap.Development.Incidence.Sewing.Pattern. It uses the original D.Occ, D.Address and D.Survivor.

## Mathematical content

1. IU1077WirePositions defines wirePos only for an occurrence in the original routeOcc list. Nodup proves uniqueness of this Fin position. The endpoints are at zero and at the odd length of routeWord.
2. IU1077WireLetters uses the original route_step_read and the exact indexed certificate letters. Even steps are raw, odd steps are bank. IU1077WireNeighbors proves that every coloured neighbour is the next or preceding entry with the corresponding colour. The two internal neighbours are distinct and have opposite colours. The endpoints have no bank edge.
3. IU1077WireComponent proves the equivalence between literal RawBank adjacency and consecutive positions on the route. Using the frozen membership closure and actual steps, the original Raw/Bank component of the initial site is exactly the routeOcc list as a set. The original two-site result identifies its free members.
4. IU1077WireInvariant defines Crossed on D.Occ × Bool. False means before and true means after. Each actual raw or bank edge flips the side in both directions. On a surviving route, parity of the position XOR side is invariant. The bit requires a membership proof.
5. IU1077WireReach constructs a walk through the true coloured prefix to any prescribed endpoint. The equivalence closure connects exactly the points in the same list with equal bit, even when the destination was initially supplied without a membership witness. IU1077WirePartition proves that the two nonempty classes are disjoint, exhaust the lifted component, and each contain exactly one side of each visited occurrence.
6. IU1077WireSites uses the original orientation and component_sites. For addresses a and d and sides b and c, crossed reachability holds exactly when d = a and c = b, or d = pair a and c is the opposite of b. The one-edge case has the single raw letter, just the two free occurrences, and no bank step or interior.

No boundary successor, local adjacency or root weld is used as a crossed generator. This result makes no assertion about T or switch quotients, PreWeld, Joint, polarized stem-only components, topology, Euler, CAT, hyperbolicity, group existence or completion of §10.7.7.

## Inputs and evidence

The direct inputs are under invariants-and-universality/lean/preserved-codex in shalunov/math.

* Commit b2f10801e8501e10b3ceee9792b30002679d6f7e, 1077-caprace-raw-bank-component-orbits/src/IU1077ComponentReadback.lean, Git blob d1c51fca87668a573f3274c92c273c3ce8b8f4e3.
* Commit b0b20d209d894a7753cfe473ebc1e994e50b2120, 1077-caprace-oriented-surviving-chains/src/IU1077RouteReadback.lean, Git blob 3d536aa81a6ab3ef2f403e3f2468467458851d40.

The two prior manifests are pinned in components-inputs.tsv and routes-inputs.tsv. The two frozen inventories agree on all 190 common rows. The combined inventory keeps them once, then the rest of the components branch followed by the remaining page and route inputs. All 264 original object digests matched before compilation. The frozen log includes 91 nominal source and object checks. No predecessor was rebuilt.

The new src Git tree is 0414272396f69a5993aa2ee4a0ca2a3e90e8dac8. WireHeads.lean and heads.log record the joint input check. The order file lists nine new mathematical modules followed by the audit. Each has its own strict trust-zero compiler and independent named leanchecker receipt. The audit checked 57 named theorem types and axiom reports and expanded closure and standard axiom checks over 91 declarations. The allowed axioms are propext, Classical.choice and Quot.sound. The toolchain was Lean 4.35.0 with Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679.

The following commands check the file, source, import, object and receipt bindings without running Lean.

    sha256sum --check --strict SHA256SUMS
    python3 verify-receipts.py

For a fresh build use a separate directory with src, order and verify.sh, with the pinned lean and leanchecker on PATH and the frozen input closure and Mathlib dependencies on LEAN_PATH. Run bash verify.sh there. It creates new logs and its own object directory. The original logs retain absolute paths to the original build. This archive excludes compiled objects.

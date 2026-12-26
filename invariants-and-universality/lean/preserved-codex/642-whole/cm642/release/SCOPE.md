# Ternary harmonic quotient components

This is partial proof work for §6.4.2. It does not establish the printed theorem or either Jónsson negative. The only new Lean source is src/IU642TernaryComponents.lean. Its declarations are in InvariantsUniversality.Chapter6.CM202. The inputs and proof evidence for §4.8.2 remain in place.

## Checked mathematics

* Lines 25–722 prove the simultaneous block construction. The summable-change Polish group from the existing harmonic proof gives uniform small image distances for late single flips on a subcylinder. First crossing by consecutive flips gives the required lower bound and limits the overshoot. A finite-family Baire argument stabilizes all branch prefixes together. Fusion gives a continuous injection into the fixed compact image. Harmonic equivalence is preserved and reflected.
* Lines 736–793 give marker_copy, block_copy and lifted_compact. At input bit n the manuscript block index is n+1. The stronger error bound is (1/2)^(n+3). Lines 1528–1566 prove word coherence and the literal marker mass bound.
* Lines 958–1027 prove first_loses, selector, uniformize and LiftGame.lift. These use determinacy of one specified countable-move game for the given injection. A least legal matching move is locally constant at each valid step on a dense Gδ. This obtains a continuous lift directly.
* Test.reduction_iff at line 1159 gives two countable well-foundedness tests on the actual Gδ domain. Blocks.test_range and Blocks.test_dist give finite-word tests for containment in a fixed closed set and the distance bounds. The tables have real codes.
* Lines 1254–1515 prove the change-of-representatives and permutation laws, give a surjection on the closed parameter interval, handle the default case and verify pairwise distinctness under positive limiting fractions. There is one unordered readout, also defined on finite sets.
* family_from_game at line 1606 gives the single fixed family under the game premise. realize at line 1584 reads an individual parameter given the frequency limit. Neither theorem has been advertised as the unconditional internal assertion.

## Remaining work

There is no first-order ZF + AD interpretation here. A faithful model must supply internal game and function codes, determinacy for the specified games for internal injections, and the L[p] coding and absoluteness argument. The metatheoretic well-foundedness tests alone do not perform that transfer. The protected arithmetic proof has not been repeated. The precise missing frequency statement for the displayed construction is Frequencies (output g t) (proportions t) for Blocks m g and t in [1/2,3/4]. The internal universal restriction and both internal Jónsson negations remain open.

## Evidence

The files in receipts retain the actual strict compile, named replay, telescope, axiom audit, import resolutions and run rows with hashes. The inherited order column in inputs.tsv is the original donor manifest identifier. The rows themselves follow the fresh load order in resolution.stdout. The latter also contains the new module. All 5070 dependency object paths and digests matched the original manifest. For all 274 project dependencies both source and object hashes were compared before and after the new checks. No earlier theorem was replayed. The environment script names the existing warm project locations. The Python driver documents how the receipts were produced. Its local inputs are required for that exact run. No original dependency source, object, private archive or old receipt is packaged as a build input.

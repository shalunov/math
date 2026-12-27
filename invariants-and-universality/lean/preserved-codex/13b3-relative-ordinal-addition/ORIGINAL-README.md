# Ordinal addition in the bounded relative level

This component concerns the ordinal addresses used at lines 3325–3333 and 3360–3370 of Geometry-of-Measure-Extensions.tex, revision 6fcbf322f7427c66d562949b1380a8b2cf5c36c9 of shalunov/math. The scope ends at addition. No claim is made about later coding operations, forcing, sharps or a numbered statement.

The single direct project import is IUActualRelativeCoherentOrder, Git 440101361b7de704068381527d4a84de9ed3c7a2. The new declarations are in IU.CardinalFoundation.Relative.Internal. World is the original bundled level observation with W.X equal to W.level W.A W.κ.ord, the inaccessible hypothesis, goodness and bounded predicate. Formula realization uses structureOn W.A W.X.

## Interface

- addRows a d is the literal ZFSet of pairs of i.toZFSet and (a+i).toZFSet over i < d. mem_addRows and pair_mem_addRows give the external membership tests. addRows_zero and addRows_succ include the empty domain and single-row extension.
- World.add_lt and World.sum_mem bound each summand result and place it in X. World.addStep_iff checks the zero, successor and nonzero limit recursion. At a limit a member of a value occurs in one earlier value.
- addHistoryFormula takes the graph, left summand and exclusive right-index cut. World.addHistoryFormula_iff (line 261) accounts for arbitrary inputs. World.addHistoryFormula_toZFSet (line 280) gives the external membership biconditional for all sets. No additional entries are allowed.
- World.addRows_mem (line 310) proves that the specified graph belongs to X by induction and X's functional Replacement with the left summand as the only parameter. Each terminal pair is witnessed by a shorter graph with one row appended. World.unique_addHistory and World.bounded_addHistory record the guard and uniqueness results.
- addFormula takes the output, left summand and right summand. World.addFormula_iff (line 383), World.addFormula_toZFSet (line 398) and World.unique_add (line 403) give the exact value, reject nonordinal inputs and prove unique existence. DP.adds and DP.addHistory allow composition in the original formula calculus.

## Evidence

The ordered.tsv manifest under evidence records all fourteen sources, Git blobs, SHA-256 digests, object hashes and project dependencies. The first eight public pins include owner-confirmed schema and History paths. Positions 9–13 use the original checked order checkpoint and identifiers, without inferring any subsequent publication path. Their source and object hashes were verified before and after this work. Only the source in position 14 is new.

Pinned Lean 4.35.0 eb6cafb7290e8bd5f2937522d8d804f58f02bafc and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. preflight.py checks retained inputs. verify.sh records strict trust-zero compilation with both implicit options disabled, kernel checking enabled and warnings fatal, native compilation, one named kernel replay of the new module and its import-only audit. The original audit checks all 37 declarations and expands nine key endpoints. validate.py verifies the receipts and writes the order and axiom tables. No predecessor was rebuilt or replayed.

The portable handoff omits the four compiler products in out. Their original hashes remain in SHA256SUMS and the strict receipt. The archive has a separate checksum index over every included member except that index itself. The original source, evidence, scripts and checkpoint manifest are preserved unchanged.

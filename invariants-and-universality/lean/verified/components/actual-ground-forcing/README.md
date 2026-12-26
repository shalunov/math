# Actual set-forcing ground definitions

This early checked source provides an internally coded forcing order in a given transitive set, generic filters, hereditary names, well-founded evaluation and its extension, and the recursive atomic equality and membership predicates. It also defines the ground membership table. It does not prove that the table belongs to the ground model, atomic truth/readback, or any complete numbered book result.

The [byte-exact source](IUActualGroundForcing.lean) imports only Mathlib's ZFC Basic and Rank modules. The [original early transcript](early.log) documents strict compilation and checking a fresh import in Lean 4.35.0 with Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`, and the standard axiom trio for all three audited declarations. This early transcript does not claim separate stock kernel replay.

import SharpParsedSyntax
import SharpTruthUnique
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U D Rank A L R Q H Entry : V.obj}
variable {S S' W W' : V.obj}

/-- The exact internally collected Def sets agree regardless of how
the ranked Tarski iteration was carried out. The real internal assignment
product, marked atomic table and entry graph are unchanged. -/
theorem sharp_def_table_unique
    (rank : V.Map Rank D V.omega) (children : sharpChildren V D Rank L R H)
    (s : ∀ p, V.mem p S ↔ V.mem p D ∧ sharpTruthStep V A L R Q H S p)
    (s' : ∀ p, V.mem p S' ↔ V.mem p D ∧ sharpTruthStep V A L R Q H S' p)
    (w : ∀ B, V.mem B W ↔ ∃ i, V.mem i D ∧ ∀ x, V.mem x B ↔
      V.mem x U ∧ ∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d S)
    (w' : ∀ B, V.mem B W' ↔ ∃ i, V.mem i D ∧ ∀ x, V.mem x B ↔
      V.mem x U ∧ ∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d S') :
    W = W' := by
  obtain rfl := sharp_tarski_unique rank children s s'
  exact V.laws.ext W W' fun B => (w B).trans (w' B).symm

end IU13B2.Dyadic.InternalTree.Loom

import SharpEvaluationDomain
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

/-- Literal truth of the three supported atomic operations, reading
indices from the decoded syntax and values from the actual assignment.
The third atom is the unary distinguished parameter predicate. -/
def sharpAtomic (V : ZFCModel.{0}) (EqL EqR MemL MemR Mark Par c g : V.obj) : Prop :=
  (∃ i j x, V.atPair EqL c i ∧ V.atPair EqR c j ∧ V.atPair g i x ∧ V.atPair g j x) ∨
  (∃ i j x y, V.atPair MemL c i ∧ V.atPair MemR c j ∧
    V.atPair g i x ∧ V.atPair g j y ∧ V.mem x y) ∨
  (∃ i x, V.atPair Mark c i ∧ V.atPair g i x ∧ V.mem x Par)

theorem sharp_atomic_graph (V : ZFCModel.{0}) (D EqL EqR MemL MemR Mark Par : V.obj) :
    ∃ A, ∀ p, V.mem p A ↔ V.mem p D ∧
      (∃ c g, p = V.ordered c g ∧ sharpAtomic V EqL EqR MemL MemR Mark Par c g) := by
  obtain ⟨A,a⟩ := V.cut D
    (push EqL (push EqR (push MemL (push MemR (push Mark (V.env Par))))))
    (fun s => ∃ c g, s 0 = V.ordered c g ∧
      sharpAtomic V (s 1) (s 2) (s 3) (s 4) (s 5) (s 6) c g)
    (by unfold sharpAtomic; int16410)
  exact ⟨A,a⟩

theorem sharp_quantifier_mask (V : ZFCModel.{0}) (D F : V.obj) :
    ∃ Q, ∀ p, V.mem p Q ↔ V.mem p D ∧
      (∃ c g b, p = V.ordered c g ∧ V.atPair F c b) := by
  obtain ⟨Q,hQ⟩ := V.cut D (V.env F)
    (fun s => ∃ c g b, s 0 = V.ordered c g ∧ V.atPair (s 1) c b)
    (by int16410)
  exact ⟨Q,hQ⟩

end IU13B2.Dyadic.InternalTree.Loom

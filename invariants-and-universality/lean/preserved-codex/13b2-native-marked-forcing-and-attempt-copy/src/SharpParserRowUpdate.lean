import SharpRootFrameMatching
set_option autoImplicit false
set_option warningAsError true
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U Par Entry : V.obj}

theorem sharp_row_read_after_push (G : SharpTruthFrame V U Par)
    (input : ∀ i x d, V.mem i G.D → V.mem x U → V.mem d G.D →
      (V.atPair Entry (V.ordered i x) d ↔ ∃ c g t, i = V.ordered c g ∧
        d = V.ordered c t ∧ sharpAssignmentPush V g t x))
    {c a t x : V.obj} (hc : V.mem c G.C)
    (ha : V.mem a G.E) (ht : V.mem t G.E) (hx : V.mem x U)
    (push : sharpAssignmentPush V a t x) :
    (∃ d, V.atPair Entry (V.ordered (V.ordered c a) x) d ∧ V.mem d G.S) ↔
      V.mem (V.ordered c t) G.S := by
  have di := (G.nodes _).mpr ⟨c,a,hc,ha,rfl⟩
  have dt := (G.nodes _).mpr ⟨c,t,hc,ht,rfl⟩
  constructor
  · rintro ⟨d,h,ds⟩
    have dd := ((G.truth d).mp ds).1
    obtain ⟨c',a',t',eq,rfl,pu⟩ := (input _ _ _ di hx dd).mp h
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
    have t' := (sharp_node_decode G.nodes dd rfl).2
    have e := sharp_assignment_push_unique (G.env _ ha) (G.env _ t') (G.env _ ht) pu push
    exact e ▸ ds
  · intro s
    exact ⟨_,(input _ _ _ di hx dt).mpr ⟨c,a,t,rfl,rfl,push⟩,s⟩

end IU13B2.Dyadic.InternalTree.Loom

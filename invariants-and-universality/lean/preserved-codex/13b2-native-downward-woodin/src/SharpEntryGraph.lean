import SharpQuantifierGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom
variable {V : ZFCModel.{0}} {U Codes E D : V.obj}

/-- Actual readout from a formula-with-parameters and point to its
evaluation node. Slot zero gets the point, preserving every
previously assigned parameter in the shifted slots. -/
theorem sharp_entry_graph (allAssignments : ∀ e, V.mem e E ↔ V.Map e V.omega U)
    (nodes : V.Product Codes E D) :
    ∃ Entry,
      (∀ i x d, V.mem i D → V.mem x U → V.mem d D →
        (V.atPair Entry (V.ordered i x) d ↔ ∃ c g t, i = V.ordered c g ∧
          d = V.ordered c t ∧ sharpAssignmentPush V g t x)) ∧
      ∀ i x, V.mem i D → V.mem x U →
        ∃ d, V.mem d D ∧ V.atPair Entry (V.ordered i x) d ∧
          ∀ d', V.atPair Entry (V.ordered i x) d' → d' = d := by
  obtain ⟨P,hP⟩ := V.cartesian D U
  obtain ⟨Entry,hEntry⟩ := V.relate P D (push V.empty (V.env V.omega))
    (fun s => ∃ i x c g t, s 0 = V.ordered i x ∧ i = V.ordered c g ∧
      s 1 = V.ordered c t ∧ V.atPair t (s 2) x ∧
      ∀ n m y, V.mem n (s 3) → m = V.succ n → V.atPair g n y → V.atPair t m y)
    (by
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply ZFCModel.D.some
      apply (ZFCModel.D.orderedEq V 5 4 3).both
      apply (ZFCModel.D.orderedEq V 4 2 1).both
      apply (ZFCModel.D.orderedEq V 6 2 0).both
      apply (ZFCModel.D.atPair V 0 10 3).both
      apply ZFCModel.D.every
      apply ZFCModel.D.every
      apply ZFCModel.D.every
      exact (ZFCModel.D.atom V 2 14).imp ((ZFCModel.D.succEq V 1 2).imp
        ((ZFCModel.D.atPair V 4 2 0).imp (ZFCModel.D.atPair V 3 1 0))))
  change V.Rel P D Entry (fun p d => ∃ i x c g t, p = V.ordered i x ∧
    i = V.ordered c g ∧ d = V.ordered c t ∧ sharpAssignmentPush V g t x) at hEntry
  have read (i x d : V.obj) (hi : V.mem i D) (hx : V.mem x U) (hd : V.mem d D) :
      V.atPair Entry (V.ordered i x) d ↔ ∃ c g t, i = V.ordered c g ∧
        d = V.ordered c t ∧ sharpAssignmentPush V g t x := by
    refine (hEntry.2 _ _ ((hP _).mpr ⟨i,x,hi,hx,rfl⟩) hd).trans ?_
    constructor
    · rintro ⟨i',x',c,g,t,eq,h,d,w⟩
      obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) eq
      exact ⟨c,g,t,h,d,w⟩
    · rintro ⟨c,g,t,h,d,w⟩
      exact ⟨i,x,c,g,t,rfl,h,d,w⟩
  refine ⟨Entry,read,?_⟩
  intro i x hi hx
  obtain ⟨c,g,hc,hg,rfl⟩ := (nodes _).mp hi
  obtain ⟨t,ht,w⟩ := sharp_assignment_push_exists hx ((allAssignments g).mp hg)
  have hd := (nodes _).mpr ⟨c,t,hc,(allAssignments t).mpr ht,rfl⟩
  refine ⟨V.ordered c t,hd,(read _ _ _ hi hx hd).mpr ⟨c,g,t,rfl,rfl,w⟩,?_⟩
  intro d' he
  obtain ⟨p',q',_,hq',eq⟩ := hEntry.1 _ he
  obtain ⟨_,rfl⟩ := ordered_inj (M := V) eq
  obtain ⟨c',g',t',e,rfl,w'⟩ := (read _ _ _ hi hx hq').mp he
  obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
  obtain ⟨c₀,t₀,_,te,e'⟩ := (nodes _).mp hq'
  obtain ⟨_,rfl⟩ := ordered_inj (M := V) e'
  exact congrArg (V.ordered c)
    (sharp_assignment_push_unique ((allAssignments g).mp hg) ((allAssignments t').mp te) ht w' w)

end IU13B2.Dyadic.InternalTree.Loom

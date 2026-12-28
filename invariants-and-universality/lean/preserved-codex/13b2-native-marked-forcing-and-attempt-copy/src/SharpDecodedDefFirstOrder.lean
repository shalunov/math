import SharpDefFirstOrder
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9500000
open IU16410 IU16410.ZFCModel
namespace IU13B2.Dyadic.InternalTree.Loom

def sharpAssignmentPushAt (V : ZFCModel.{0}) (Omega Empty g f x : V.obj) : Prop :=
  V.atPair f Empty x ∧ ∀ n m y, V.mem n Omega →
    m = V.succ n → V.atPair g n y → V.atPair f m y

def sharpDecodedDefAt (V : ZFCModel.{0})
    (Omega Empty U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W : V.obj) : Prop :=
    ∃ E D Rank A L R Q H Entry S T,
      (∀ g, V.mem g E ↔ V.Map g Omega U) ∧ V.Product Codes E D ∧
      V.Map Rank D Omega ∧ (∀ i j, V.mem i D → (V.atPair L i j ∨ V.atPair R i j ∨ V.atPair H i j) → V.mem j D ∧ ∀ a b, V.atPair Rank j a → V.atPair Rank i b → V.mem a b) ∧
      (∀ p, V.mem p A ↔ V.mem p D ∧
        (∃ c g, p = V.ordered c g ∧ sharpAtomic V EqL EqR MemL MemR Mark Par c g)) ∧
      (∀ p, V.mem p Q ↔ V.mem p D ∧ (∃ c g b, p = V.ordered c g ∧ V.atPair Bdy c b)) ∧
      V.Rel D D L (fun p q => ∃ c c' e,
        p = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair Fl c c') ∧
      V.Rel D D R (fun p q => ∃ c c' e,
        p = V.ordered c e ∧ q = V.ordered c' e ∧ V.atPair Fr c c') ∧
      (∀ p q, V.mem p D → V.mem q D →
        (V.atPair H p q ↔ ∃ c c' e t x, p = V.ordered c e ∧ q = V.ordered c' t ∧
          V.atPair Bdy c c' ∧ V.mem x U ∧ sharpAssignmentPushAt V Omega Empty e t x)) ∧
      (∀ i x d, V.mem i D → V.mem x U → V.mem d D →
        (V.atPair Entry (V.ordered i x) d ↔ ∃ c g t, i = V.ordered c g ∧
          d = V.ordered c t ∧ sharpAssignmentPushAt V Omega Empty g t x)) ∧
      (∀ p, V.mem p S ↔ V.mem p D ∧ sharpTruthStep V A L R Q H S p) ∧
      (∀ i x, V.mem i D → V.mem x U → ∃ d, V.mem d D ∧
        V.atPair Entry (V.ordered i x) d ∧
        ∀ d', V.atPair Entry (V.ordered i x) d' → d' = d) ∧
      (∀ i x, V.mem i D → V.mem x U →
        (V.atPair T i x ↔ ∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d S)) ∧
      (∀ B, V.mem B W ↔ ∃ i, V.mem i D ∧ ∀ x, V.mem x B ↔
        V.mem x U ∧ ∃ d, V.atPair Entry (V.ordered i x) d ∧ V.mem d S)

private theorem nested_at (V : ZFCModel.{0}) (g i x d : Nat) :
    V.D (fun s => V.atPair (s g) (V.ordered (s i) (s x)) (s d)) := by
  have f : V.D (fun s => ∃ p, p = V.ordered (s i) (s x) ∧ V.atPair (s g) p (s d)) := by
    apply D.some
    apply D.both
    · apply D.orderedEq
    · apply D.atPair
  apply D.congr f
  intro s
  exact ⟨fun ⟨_,e,h⟩ => e ▸ h,fun h => ⟨_,rfl,h⟩⟩

theorem sharp_decoded_def_at_definable (V : ZFCModel.{0})
    (om em u c el er ml mr mk par fl fr bdy w : Nat) :
    V.D (fun s => sharpDecodedDefAt V (s om) (s em) (s u) (s c) (s el) (s er) (s ml)
      (s mr) (s mk) (s par) (s fl) (s fr) (s bdy) (s w)) := by
  unfold sharpDecodedDefAt Sets.Product Rel sharpAtomic sharpAssignmentPushAt sharpTruthStep
  repeat first
    | apply D.graph
    | apply nested_at
    | apply D.orderedEq
    | apply D.atom
    | apply D.atPair
    | apply D.equal
    | apply D.succEq
    | apply D.both
    | apply D.iff
    | apply D.either
    | apply D.imp
    | apply D.some
    | apply D.every

theorem sharp_decoded_def_at_exact (V : ZFCModel.{0})
    (U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W : V.obj) :
    sharpDecodedDefAt V V.omega V.empty U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W ↔
      sharpDecodedDef V U Codes EqL EqR MemL MemR Mark Par Fl Fr Bdy W := by
  constructor
  · rintro ⟨E,D,Rank,A,L,R,Q,H,Entry,S,T,g,p,rk,ch,rest⟩
    exact ⟨E,D,Rank,A,L,R,Q,H,Entry,S,T,g,p,rk,fun i j hi e => by
      obtain ⟨hj,row⟩ := ch i j hi e
      exact ⟨hj,row _ _ (rk.2 j hj).2 (rk.2 i hi).2⟩,rest⟩
  · rintro ⟨E,D,Rank,A,L,R,Q,H,Entry,S,T,g,p,rk,ch,rest⟩
    exact ⟨E,D,Rank,A,L,R,Q,H,Entry,S,T,g,p,rk,fun i j hi e => by
      obtain ⟨hj,sub⟩ := ch i j hi e
      exact ⟨hj,fun a b aj bi => (map_at rk aj).symm ▸ (map_at rk bi).symm ▸ sub⟩,rest⟩

end IU13B2.Dyadic.InternalTree.Loom

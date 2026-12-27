import IU13BGmTopology

/-! A winning strategy for I responds to every unskipped play of the
square. The resulting single graph belongs to M. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}
variable {W A P t : M.obj}

def fromSquare (M : ZFCModel.{u}) (P t A W : M.obj) :=
  ∃ f, outOfSquare M P t f ∧ ∀ a b, real M a → real M b →
    (M.mem (M.app f (M.ordered a b)) W ↔ ¬ M.atPair A a b)

theorem from_I (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (p : ∀ W, M.mem W t ↔ CantorOpen M W) (h : winsI M W A S) :
    fromSquare M P t A W := by
  obtain ⟨R,r⟩ := M.relate P (M.power M.omega) (push S (M.env M.omega))
    (fun s => ∃ a b, s 0 = M.ordered a b ∧
      ∀ i, M.mem i (s 3) → followsI M (s 2) i (s 1) (s 3) a b)
    (by unfold followsI
        repeat first | apply playBit_def | apply D.some | apply D.both | apply D.orderedEq |
          apply D.every | apply D.imp | apply D.atom | apply D.iff)
  change M.Rel P (M.power M.omega) R (fun q x => ∃ a b, q = M.ordered a b ∧
    againstI M S x M.omega a b) at r
  obtain ⟨f,m,k⟩ := select r (fun q hq => by
    obtain ⟨a,b,ha,hb,rfl⟩ := (z _).mp hq
    obtain ⟨x,hx,l⟩ := responseI S (real_omega M) ha hb
    exact ⟨x,hx,a,b,rfl,l⟩)
  have actual (a b) (ha : real M a) (hb : real M b) :
      againstI M S (M.app f (M.ordered a b)) M.omega a b := by
    obtain ⟨_,_,eq,l⟩ := k _ ((z _).mpr ⟨a,b,ha,hb,rfl⟩)
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) eq
    exact l
  refine ⟨f,square_source z p m ?_,?_⟩
  · intro a b c d n ha hb hc hd hn s q
    have syn : agree M n (M.app f (M.ordered a b)) M.omega a b
        (M.app f (M.ordered c d)) M.omega c d :=
      synchronize (ord_mem M.omega_ord hn)
        (.inr ⟨S,fun i hi => ⟨actual _ _ ha hb i (M.omega_ord.1 _ hn _ hi),
          actual _ _ hc hd i (M.omega_ord.1 _ hn _ hi)⟩⟩) (.inl ⟨.self _ _ _,s,q⟩)
    exact syn.1
  · intro a b ha hb
    have hx := (m.2 _ ((z _).mpr ⟨a,b,ha,hb,rfl⟩)).1
    have bad := h.2 _ _ _ _ hx (real_omega M) ha hb
      ((M.laws.power_spec _ _).mp ha) ((M.laws.power_spec _ _).mp hb) (actual _ _ ha hb)
    constructor
    · exact fun y u => bad ⟨a,b,unskipped ha hb,⟨fun _ => u,fun _ => y⟩⟩
    · intro u
      apply Classical.byContradiction
      intro y
      exact bad ⟨a,b,unskipped ha hb,⟨fun v => (y v).elim,fun v => (u v).elim⟩⟩

end IU13B.ModelBT.Wadge

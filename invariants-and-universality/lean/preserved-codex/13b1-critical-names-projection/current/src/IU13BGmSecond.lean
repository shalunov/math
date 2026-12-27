import IU13BGmFirst

/-! A winning strategy for II gives a total map into the square. A
neighborhood determining the first n answers may depend on the input. -/
namespace IU13B.ModelBT.Wadge
open IU16410 IU16410.ZFCModel
universe u
variable {M : ZFCModel.{u}}
variable {S H U V i n m x e u v x' e' u' v' : M.obj}
variable {W A P t : M.obj}

def toSquare (M : ZFCModel.{u}) (P t W A : M.obj) :=
  ∃ f, intoSquare M P t f ∧ ∀ x a b, real M x → M.app f x = M.ordered a b →
    (M.mem x W ↔ M.atPair A a b)

def action (M : ZFCModel.{u}) (w X H U V x p : M.obj) :=
  ∃ e u v a b, M.mem e X ∧ M.mem u X ∧ M.mem v X ∧
    (∀ i, M.mem i w → followsII M H U V i x e u v) ∧ output M w e u v a b ∧
    p = M.ordered a b

theorem action_def (M : ZFCModel.{u}) (w X H U V x p : Nat) :
    M.D (fun s => action M (s w) (s X) (s H) (s U) (s V) (s x) (s p)) := by
  unfold action followsII
  repeat first | apply output_def | apply playBit_def | apply D.some | apply D.both |
    apply D.orderedEq | apply D.succEq | apply D.every | apply D.imp | apply D.atom | apply D.iff

theorem from_II (z : M.Product (M.power M.omega) (M.power M.omega) P)
    (p : ∀ W, M.mem W t ↔ CantorOpen M W) (h : winsII M W A H U V) :
    toSquare M P t W A := by
  obtain ⟨R,r⟩ := M.relate (M.power M.omega) P
    (push M.omega (push (M.power M.omega) (push H (push U (M.env V)))))
    (fun s => action M (s 2) (s 3) (s 4) (s 5) (s 6) (s 0) (s 1))
    (by apply action_def)
  change M.Rel (M.power M.omega) P R (action M M.omega (M.power M.omega) H U V) at r
  obtain ⟨f,m,k⟩ := select r (fun x hx => by
    obtain ⟨e,u,v,he,hu,hv,l⟩ := responseII H U V hx
    obtain ⟨a,b,w,_⟩ := h.2.2.2 x e u v hx he hu hv l
    obtain ⟨j,r,s,t⟩ := w
    exact ⟨_,(z _).mpr ⟨a,b,(M.laws.power_spec _ _).mpr s.1,(M.laws.power_spec _ _).mpr t.1,
      rfl⟩,e,u,v,a,b,he,hu,hv,l,⟨j,r,s,t⟩,rfl⟩)
  have actual (x a b) (hx : real M x) (eq : M.app f x = M.ordered a b) :
      ∃ e u v, real M e ∧ real M u ∧ real M v ∧ againstII M H U V x e u v ∧
        output M M.omega e u v a b := by
    obtain ⟨e,u,v,_,_,he,hu,hv,l,w,s⟩ := k x hx
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := M) (eq.symm.trans s)
    exact ⟨e,u,v,he,hu,hv,l,w⟩
  refine ⟨f,square_target z p m ?_,?_⟩
  · intro x a b n hx eq hn
    obtain ⟨e,u,v,he,_,_,l,j,q,r,s⟩ := actual x a b hx eq
    have hi := (M.laws.power_spec _ _).mp he _ (q.1.2 _ hn).1
    refine ⟨_,hi,?_⟩
    intro x' a' b' hx' eq' d
    obtain ⟨e',u',v',he',_,_,l',w'⟩ := actual x' a' b' hx' eq'
    have syn : agree M (M.app j n) x e u v x' e' u' v' :=
      synchronize (ord_mem M.omega_ord hi) (.inl d)
        (.inr ⟨H,U,V,fun i t => ⟨l i (M.omega_ord.1 _ hi _ t),l' i (M.omega_ord.1 _ hi _ t)⟩⟩)
    exact emission_local q r s he he' w' hn syn.2.1 syn.2.2.1 syn.2.2.2
  · intro x a b hx eq
    obtain ⟨e,u,v,he,hu,hv,l,w⟩ := actual x a b hx eq
    obtain ⟨_,_,w',q⟩ := h.2.2.2 _ _ _ _ hx he hu hv l
    obtain ⟨rfl,rfl⟩ := output_unique he w w'
    exact q

end IU13B.ModelBT.Wadge

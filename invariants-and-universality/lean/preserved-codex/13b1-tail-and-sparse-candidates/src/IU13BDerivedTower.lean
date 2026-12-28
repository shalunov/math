import IU13BDerivedCoherent

namespace IU13B1.Derived
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
variable {M : ZFCModel.{0}} {X N j A B U a b d f g t R S Y H κ δ l z : M.obj}
set_option maxHeartbeats 2300000

def Edges (M : ZFCModel.{0}) (κ R : M.obj) :=
  ∀ t, M.mem t R → ∃ x y, M.mem x κ ∧ M.mem y κ ∧ t = M.ordered x y

def Converges (M : ZFCModel.{0}) (κ R U : M.obj) :=
  ∀ f, M.Map f M.omega (M.power κ) →
    (∀ i, M.mem i M.omega → M.mem (M.app f i) (M.app U i)) →
    ∃ b, M.Map b M.omega κ ∧ ∀ i, M.mem i M.omega →
      M.mem (M.app b i) (M.app f i) ∧ M.atPair R (M.app b i) (M.app b (M.succ i))

theorem convergence {B : M.obj} (w : Inaccessible M δ)
    (c : M.mem κ δ) (o : M.mem M.omega κ) (h : System M δ A κ l H N j B)
    (li : M.InfiniteCard l) (d₀ : M.mem l δ) (d₁ : M.mem d l) (kd : M.mem κ d)
    (q : Edges M κ R) (m : M.Map a M.omega d)
    (e : ∀ i, M.mem i M.omega → M.atPair (M.app j R) (M.app a i) (M.app a (M.succ i)))
    (u : ∀ i, M.mem i M.omega → M.app U i = M.app B (M.app a i)) : Converges M κ R U := by
  obtain ⟨v,t,s,sub,_,rows,_,_,_⟩ := h
  have nd := w.1.1
  have od := ord_mem li.1.1 d₁
  have ox := next_ordinal nd
  have lt := below_top (below_top d₀)
  have inN : M.mem a N := by
    apply sub
    apply Emb.small_relation v ox li lt d₁
    intro z hz
    obtain ⟨x,hx,rfl⟩ := m.1 _ hz
    exact ⟨_,_,od.1 _ kd _ (t.ord.1 _ o _ hx),(m.2 _ hx).1,rfl⟩
  have inside : M.mem R (M.app H (M.succ δ)) :=
    v.sub_top ox (below_top (at_top _ _)) _ (Emb.small_relation v ox
      ⟨w.1,.inr w.2.1⟩ (below_top (at_top _ _)) c q)
  have ma : M.Map a M.omega (M.app j κ) :=
    ⟨m.1,fun i hi => ⟨t.elem.map_trans t.target t.point t.ord.1 _ s _
      (li.1.1.1 _ d₁ _ (m.2 _ hi).1),(m.2 _ hi).2⟩⟩
  intro f mf large
  refine realize t o inside mf inN ma e ?_
  intro i hi
  have l' := large i hi
  rw [u i hi] at l'
  exact (((rows.2 _ (ma.2 _ hi).1).1 _).mp l').2

end IU13B1.Derived

import TreeSelect
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}
variable {E F R L P N D₀ Q p q r d s t u v w n m l : V.obj}

variable {W : Stock V} {J B₀ : V.obj}
variable {α β γ δ ε ζ η θ ι κ μ ν ξ ο ρ σ τ φ ψ : V.obj}

open Fragment FirstTrace IU11121.Forcing IU11121.Extension
variable {forms : List Formula}

structure Criteria (V : ZFCModel.{0}) (H A : V.obj) : Prop where
  tests : Requests V (Test V) A
  forks : Requests V (Fork V) A
  offer : Finds3 V H (Offer V (pres V).edges) A
  reject : Finds3 V H (RejectChild V (pres V).edges) A

theorem criteria (h : Universe V k χ H) (p : V.mem (pres V).carrier H) :
    Enough V H (Criteria V H) := by
  have s := request h p (Test V) (dTest V)
  have t := request h p (Fork V) (dFork V)
  have u := find3 V H (Offer V) (pres V).edges (dOffer V)
  have v := find3 V H (RejectChild V) (pres V).edges (dRejectChild V)
  exact ((s.both t).both (u.both v)).apply fun _ _ w =>
    ⟨w.1.1,w.1.2,w.2.1,w.2.2⟩

def EqualAt (V : ZFCModel.{0}) (E F x y : V.obj) :=
  ∃ t, V.mem t F ∧ Bisim V E t x y

def Found (V : ZFCModel.{0}) (E F x y : V.obj) :=
  ∃ t, V.mem t F ∧ Seek V E t x y

structure Atomic (W : Stock V) (H A U f p F g : V.obj) (forms : List Formula) : Prop where
  hull : ChosenHull W H A U f p F g forms
  criteria : Criteria V H A



namespace Atomic
variable (h : Atomic W H A U f p F g forms)
include h

theorem old (k : V.mem t F) : V.mem t A ∧ Valid V t :=
  h.hull.ready.candidate.slice.entry.mp (h.hull.master.filter.sub _ k)

theorem lower_two (k : V.mem t F) (l : V.mem u F) :
    ∃ v, V.mem v F ∧ Refines (first V) v t ∧ Refines (first V) v u := by
  obtain ⟨v,m,b,c⟩ := h.hull.master.filter.directed _ _ k l
  have a := (h.old m).2
  exact ⟨_,m,⟨a,(h.old k).2,b⟩,a,(h.old l).2,c⟩

theorem restrict (l : V.mem t F) (u : V.mem a A) (d : Refines (first V) t a) : V.mem a F :=
  h.hull.master.filter.weaker _ _ l (h.hull.ready.candidate.slice.entry.mpr ⟨u,d.2.1⟩) d.2.2

theorem visit {D : Ter V} (r : Requests V D A) (m : V.mem x A) (n : V.mem y A)
    (k : ∀ {t}, Valid V t → ∃ q, Refines (first V) q t ∧ D (pres V).edges q x y) :
    ∃ t, V.mem t F ∧ D (pres V).edges t x y := by
  obtain ⟨B,b,d⟩ := r x y m n
  have dense : DenseIn V (pres V).carrier B := by
    refine ⟨fun _ z => ((d _).mp z).1,?_⟩
    intro p w
    obtain ⟨q,l,y⟩ := k (((pres V).valid _).mp w)
    exact ⟨_,(d _).mpr ⟨((pres V).valid _).mpr l.1,y⟩,l.2.2⟩
  obtain ⟨_,u,v⟩ := h.hull.ready.candidate.slice.meets h.hull.schedule b dense
  have z := h.hull.master
  exact ⟨_,row_in_filter z.master.desc z.rows z.generates _ u,((d _).mp v).2⟩

theorem contradiction (d : Deny V (pres V).edges t x y) (z : V.mem t F)
    (u : Found V (pres V).edges F x y) : False := by
  obtain ⟨_,r,e⟩ := u
  obtain ⟨_,_,k,l⟩ := h.lower_two z r
  exact d _ (((pres V).edge _ _).mpr k)
    ((seek_iff k.1).mpr (((seek_iff (h.old r).2).mp e).mono l))

theorem find (m : V.mem x A) (n : V.mem y A) :
    Found V (pres V).edges F x y ↔
      ∃ b, V.mem b A ∧ Read.Live V F y b ∧ EqualAt V (pres V).edges F x b := by
  have s := h.hull.ready.candidate.slice
  have d := s.d
  constructor
  · rintro ⟨t,l,i,u⟩
    obtain ⟨b,r,rfl,i₀,w,i₁⟩ := u
    have a := s.trans _ (d.hull.inside _ n) _ w
    obtain ⟨i,e,b',r',rfl,j,z,k⟩ := h.criteria.offer d.hull.pairs t x y (h.old l).1 m n
      ⟨_,a,b,r,rfl,i₀,w,i₁⟩
    obtain ⟨u,v⟩ := d.unpack e
    exact ⟨_,u,⟨_,h.restrict l v (((pres V).edge _ _).mp j),z⟩,_,l,k⟩
  rintro ⟨b,_,⟨q,r,w⟩,t,l,k⟩
  obtain ⟨u,e,a,c⟩ := h.lower_two r l
  exact ⟨_,e,_,b,q,rfl,((pres V).edge _ _).mpr a,w,lower (pres V) k c⟩
end Atomic

end IU13B2.Dyadic.InternalTree

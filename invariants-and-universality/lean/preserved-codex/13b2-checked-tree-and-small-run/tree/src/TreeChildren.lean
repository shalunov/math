import TreeSeen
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

namespace Atomic
variable (h : Atomic W H A U f p F g forms)
include h

theorem symmetry (z : EqualAt V (pres V).edges F x y) : EqualAt V (pres V).edges F y x := by
  obtain ⟨_,e,k⟩ := z
  exact ⟨_,e,symmetric (pres V) (h.old e).2 k⟩

theorem children (b : V.mem a A) (n : V.mem y A)
    (z : EqualAt V (pres V).edges F x y) (r : Read.Live V F x a) :
    Found V (pres V).edges F a y := by
  obtain ⟨u,l,d|d⟩ := h.visit h.criteria.tests b n (test_decide a y)
  · exact ⟨_,l,d⟩
  obtain ⟨p₀,k,e⟩ := z
  obtain ⟨t,m,v⟩ := r
  obtain ⟨_,j,r₁,r₂⟩ := h.lower_two k m
  obtain ⟨_,_,r₃,r₄⟩ := h.lower_two l j
  obtain ⟨q,b',w,⟨t',v',u'⟩,e'⟩ := (bisim_step (pres V) (h.old k).2 e).1
    _ _ (r₄.trans r₁) ⟨_,r₄.trans r₂,v⟩
  exact (d q (((pres V).edge _ _).mpr (w.trans r₃))
    ⟨_,b',t',rfl,((pres V).edge _ _).mpr v',u',e'⟩).elim

theorem no_break (m : V.mem x A) (n : V.mem y A)
    (sub : ∀ a, V.mem a A → Read.Live V F x a → Found V (pres V).edges F a y)
    (k : V.mem t F) (b : Breaks V (pres V).edges t x y) : False := by
  have s := h.hull.ready.candidate.slice
  obtain ⟨_,a,u,rfl,e,w,l⟩ := b
  have v := s.trans _ (s.d.hull.inside _ m) _ w
  obtain ⟨_,z,_,_,rfl,i,j,o⟩ := h.criteria.reject s.d.hull.pairs _ _ _
    (h.old k).1 m n ⟨_,v,a,u,rfl,e,w,l⟩
  obtain ⟨r₁,r₂⟩ := s.d.unpack z
  exact h.contradiction o k (sub _ r₁ ⟨_,h.restrict k r₂ (((pres V).edge _ _).mp i),j⟩)

theorem extensional (m : V.mem x A) (n : V.mem y A)
    (l : ∀ a, V.mem a A → Read.Live V F x a → Found V (pres V).edges F a y)
    (r : ∀ b, V.mem b A → Read.Live V F y b → Found V (pres V).edges F b x) :
    EqualAt V (pres V).edges F x y := by
  obtain ⟨_,k,e|e|e⟩ := h.visit h.criteria.forks m n (fork_decide x y)
  · exact ⟨_,k,e⟩
  · exact (h.no_break m n l k e).elim
  exact (h.no_break n m r k e).elim
end Atomic

end IU13B2.Dyadic.InternalTree

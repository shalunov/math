import TreeChildren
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

theorem rule (e : Read.Evaluation V U F R v) (m : V.mem x A) (z : V.obj) :
    V.mem z (V.app v (V.app f x)) ↔
      ∃ y, V.mem y A ∧ Read.Live V F x y ∧ V.app v (V.app f y) = z := by
  have d := h.hull.ready.candidate.slice.d
  rw [e.rule _ (d.maps.1.2 _ m).1]
  have row (a t) (n : V.mem a A) (k : V.mem t F) :
      V.atPair (V.app f x) (V.app f a) t ↔ V.atPair x a t := by
    obtain ⟨l,w⟩ := h.old k
    have r := d.graph_entry m n l
    rwa [d.assignment w l] at r
  constructor
  · rintro ⟨u,⟨t,k,l⟩,j⟩
    obtain ⟨a,n,rfl⟩ := d.maps.2 u (Read.stays e.trans (d.maps.1.2 _ m).1 ⟨_,k,l⟩)
    exact ⟨_,n,⟨_,k,(row _ _ n k).mp l⟩,j⟩
  rintro ⟨a,n,⟨t,k,l⟩,j⟩
  exact ⟨_,⟨_,k,(row _ _ n k).mpr l⟩,j⟩

theorem step (e : Read.Evaluation V U F R v) (m : V.mem x A)
    (ih : ∀ a, V.mem a A → Read.Live V F x a → ∀ b, V.mem b A →
      (EqualAt V (pres V).edges F a b ↔ V.app v (V.app f a) = V.app v (V.app f b)))
    (n : V.mem y A) :
    EqualAt V (pres V).edges F x y ↔ V.app v (V.app f x) = V.app v (V.app f y) := by
  constructor
  · intro r
    apply V.laws.ext
    intro z
    rw [h.rule e m,h.rule e n]
    constructor
    · rintro ⟨a,u,j,rfl⟩
      obtain ⟨b,l,t,g⟩ := (h.find u n).mp (h.children u n r j)
      exact ⟨_,l,t,((ih _ u j _ l).mp g).symm⟩
    rintro ⟨b,l,t,rfl⟩
    obtain ⟨a,u,j,g⟩ := (h.find l m).mp (h.children l m (h.symmetry r) t)
    exact ⟨_,u,j,(ih _ u j _ l).mp (h.symmetry g)⟩
  intro r
  apply h.extensional m n
  · intro a u j
    have z := (h.rule e m _).mpr ⟨_,u,j,rfl⟩
    rw [r,h.rule e n] at z
    obtain ⟨b,l,t,d⟩ := z
    exact (h.find u n).mpr ⟨_,l,t,(ih _ u j _ l).mpr d.symm⟩
  intro b l t
  have z := (h.rule e n _).mpr ⟨_,l,t,rfl⟩
  rw [← r,h.rule e m] at z
  obtain ⟨a,u,j,d⟩ := z
  exact (h.find l m).mpr ⟨_,u,j,h.symmetry ((ih _ u j _ l).mpr d)⟩
end Atomic

end IU13B2.Dyadic.InternalTree

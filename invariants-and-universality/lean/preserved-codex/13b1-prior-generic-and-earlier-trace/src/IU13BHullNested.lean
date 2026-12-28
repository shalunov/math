import IU13BHullStable

namespace IU13B1.Hulls
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection IU16410.CohenRealization
open IU13B.ModelBT IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective IU16410.ZFCModel.Columns13B1
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.Rise
open IU13B2.Dyadic.InternalTree.Construction IU11121.Forcing IU11121.Extension
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K S a b f j k χ x y z : V.obj}
variable {E F R L P D Q p q r d t u v n l T : V.obj}
variable {G : Set V.obj} {φ ψ : Formula}
set_option maxHeartbeats 4000000

open IU13B1.TraceName IU13B2.Dyadic.FirstTrace
variable {J I E' : V.obj} {Z : Set V.obj}



open InternalTree.SyntaxAll IU13B1.Tail IU13B.ModelBT.Wadge.Projective.Short

open IU13B1.Sparse IU13B2.Dyadic.Fragment
variable {s W N O Z₀ F₀ : V.obj} {l₀ : List Formula}

open IU13B2.Dyadic.InternalTree.Reading IU13B2.Dyadic.StemCode
variable {π τ μ ν ρ σ : V.obj} {Ω Ω' : IU11121.Forcing.Order V.toSets}
variable {M : Presentation Ω} {B₀ : Presentation Ω'} {G₀ : Set V.obj}


structure Source (M : Presentation Ω) (a d p τ H A U f b π s r v X Y Z₀ W t j : V.obj)
    (l₀ : List Formula) : Prop where
  high : ∃ k χ, Universe V k χ H
  main : Setup M H A U f V.omega b π τ s r v X Y Z₀ l₀
  position : V.mem a d
  low : V.mem a A
  top : V.mem d A
  cond : V.mem p A
  spine : Spine V A a d W t j

theorem source (M : Presentation Ω) (i : V.mem a d) (o : V.Ordinal d) (p τ : V.obj)
    (l : List Formula) (params : List V.obj) :
    ∃ H A U f b π s r v X Y Z₀ W t j,
      Source M a d p τ H A U f b π s r v X Y Z₀ W t j l ∧ ∀ x ∈ params, V.mem x A := by
  obtain ⟨k,χ,H,A,U,f,b,π,s,r,v,X,Y,Z₀,h,m,c⟩ := Reading.setup M V.omega τ (V.refl_bound _)
    l (a :: d :: p :: params)
  obtain ⟨W,t,j,u⟩ := spine o i m.collapse.hull.count (c a (by simp))
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨⟨k,χ,h⟩,m,i,c a (by simp),c d (by simp),
    c p (by simp),u⟩,fun x z => c x (by simp [z])⟩

theorem Source.restrictions (w : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
    (h : Packet V A d p) :
    ∃ q, Packed V W j f p q ∧
      (∀ z, V.mem z A → (V.atPair q V.empty (V.app f z) ↔ V.atPair p a z)) ∧
      ∀ x, V.mem x W → ∃ u y, Bank13B2.Prefix V p x u ∧ Bank13B2.Prefix V q (V.app j x) y ∧
        V.mem u A ∧ Packed V W j f u y := by
  obtain ⟨q,k⟩ := pack w.spine w.main.collapse h
  refine ⟨q,k,?_,?_⟩
  · intro z m
    have e : V.mem a W := (w.spine.coords _).mpr ⟨w.low,w.position,not_self V _⟩
    rw [←w.spine.first]
    exact k.entry w.spine w.main.collapse h e m
  intro x h₀
  obtain ⟨u,u₀⟩ := prefix_exists V p x
  obtain ⟨y,y₀⟩ := prefix_exists V q (V.app j x)
  exact ⟨_,_,u₀,y₀,w.main.closed p x u w.cond ((w.spine.coords _).mp h₀).1 u₀,
    k.prefix w.spine h₀ u₀ y₀⟩

end IU13B1.Hulls

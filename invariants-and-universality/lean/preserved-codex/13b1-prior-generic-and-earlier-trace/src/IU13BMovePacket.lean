import IU13BMoveDecisions

namespace IU13B1.Motion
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

variable {R₁ S₁ D₁ K₁ T₁ A₁ U₁ H₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj}
variable {l₁ : List Formula}

variable {A₀ : Stock V} {w m h i c e C' a' p' q' : V.obj} {yes : Bool} {θ : Formula}

variable (o : Desk A₀ T X P Q S)


include o in
theorem Desk.packet (ha : V.mem a P) (ij : V.mem J T) (il : V.mem L T)
    (g : Cross.Packet A₀ a s J L) :
    ∃ b, V.mem b P ∧ V.sub a b ∧ V.sub L b ∧ Triple A₀ (V.ordered b (V.ordered s J)) := by
  obtain ⟨v,r,d⟩ := add_packet (o.roster.ok ha) g
  obtain ⟨i,z,_,⟨Y,h,m⟩,y⟩ := (o.roster.entries _).mp ha
  have c := o.roster.model
  let b := V.sUnion (V.pair a L)
  have x : V.sub b v := fun _ k => ((union_iff _ _ _ _).mp k).elim (r.2.2 _) (d _)
  have l : V.sub a b := fun _ e => (union_iff _ _ _ _).mpr (.inl e)
  have e : V.sub L b := fun _ u => (union_iff _ _ _ _).mpr (.inr u)
  have vb : V.mem b P := by
    apply (o.roster.entries _).mpr
    have j := (A₀.handsets _).mp g.1.2.1
    have val : Valid V v := r.1
    refine ⟨c.merge i il,?_,fun _ _ _ h₁ h₂ => val.2.1 _ _ _ (x _ h₁) (x _ h₂),
      ⟨_,small_union c h (o.cuts.finite ij j.2),?_⟩,fun _ u f₀ => l _ (y _ u f₀)⟩
    · intro k u
      rcases (union_iff _ _ _ _).mp u with h₀|h₀
      · exact z k h₀
      obtain ⟨w,b₀,rfl⟩ := g.2.1.1 _ h₀
      have h₁ := components c.transitive (c.transitive _ il _ h₀)
      exact ⟨_,_,(o.roster.points _).mpr ⟨h₁.1,j.1 _ b₀⟩,
        (o.roster.points _).mpr ⟨h₁.2,(g.2.1.2 _ b₀).1⟩,rfl⟩
    intro u
    rw [union_iff,m]
    constructor
    · rintro (⟨a₁,b₁⟩|j₁)
      · exact ⟨a₁,l _ b₁⟩
      exact ⟨_,e _ (g.2.1.2 _ j₁).2⟩
    rintro ⟨z',h₀⟩
    exact ((union_iff _ _ _ _).mp h₀).imp (fun g₀ => ⟨_,g₀⟩) (fun b₀ => (pair_domain g.2.1 b₀).1)
  exact ⟨b,vb,l,e,(triple_iff _ _ _ _).mpr
    ⟨o.roster.ok vb,g.1,fun _ u => ⟨_,e _ (g.2.1.2 _ u).2⟩⟩⟩

end IU13B1.Motion

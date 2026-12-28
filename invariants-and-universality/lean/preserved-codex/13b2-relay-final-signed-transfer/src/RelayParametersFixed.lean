import RelayBank
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open SyntaxAll Fragment IU11121.Forcing.Syntax
variable {φ ψ : Formula} {D₀ J Z : V.obj} {I : Set V.obj}
variable {O : IU11121.Forcing.Order V.toSets}
variable {R₀ Q₀ N₀ Y₀ U₀ S₀ : V.obj}
variable {s₀ : Cross.Stage V P L T D₀ Q₀ R₀ V.empty}
variable {B₀ F₀ C₀ : V.obj} {β : Prop}
variable {L' K' U' : V.obj}
variable {α β₀ δ ρ Ω : V.obj}
variable {η μ ν ξ γ γ' a₀ b₀ p₀ q₀ u₀ v₀ f₀ g₀ X₁ Y₁ A₁ L₁ K₁ : V.obj}
variable {H₀ : Frame V δ X Y A f L K π}
variable {F₁ : V.obj}
variable {W₀ : ZFCModel.{0}} {a₁ b₁ n₁ m₁ : V.obj}

variable {M : Presentation O} {χ : V.obj} {forms : List Formula} {r₀ : Nat → V.obj}
variable {G₀ : E.obj}
open IU11121.Forcing
open IU11121.Hull
variable {l : List Formula} {s₁ : Cross.Stage V P L T D₀ Q R a}

theorem PrefixView.old_value (v : PrefixView s₁ k χ H A U f D forms l e G G₀)
    (i : V.mem x A) :
    ∃ b, V.mem b A ∧ Checked V s₁.site.carrier x b ∧ localValue e G₀ f b = collapsed e f x := by
  obtain ⟨j,R',z,t⟩ := v.w.cuts _ _ v.pos s₁.left
  have y := (own_local v.w.c v.large.transitive v.w.dense j v.w.oldOrder).mp v.gen
  let M := t.showOrder (cut_order s₁.it.orderOn s₁.left)
  have a₀ : NameSlice M H A U f forms (Reading.Trace V A G) :=
    ⟨v.large.transitive,v.w.c,(v.w.requests _ _ j z).1,t.filter y⟩
  have vis' : Visible e G₀ (ownFilter V A f (Reading.Trace V A G)) := by
    have s : ownFilter V A f (Reading.Trace V A G) = ownFilter V A f G := by
      ext x
      exact ⟨fun ⟨_,h,⟨_,r⟩,k⟩ => ⟨_,h,r,k⟩,fun ⟨_,h,r,k⟩ => ⟨_,h,⟨h,r⟩,k⟩⟩
    exact s.symm ▸ v.visible
  obtain ⟨b,m,u⟩ := (v.old _ j).1 _ i
  have c : s₁.site.carrier = Q := graph_carrier _
  exact ⟨_,m,c.symm ▸ u,a₀.checked vis' v.old j i m u⟩

theorem PrefixView.parameters (v : PrefixView s₁ k χ H A U f D forms l e G G₀) :
    ∃ r : Nat → V.obj, (∀ i, V.mem (r i) A) ∧
      localValue e G₀ f (r 0) = E.omega ∧ localValue e G₀ f (r 1) = E.empty ∧
      ∀ I, ∀ g' : Generic (internalOrder s₁.it.orderOn) I,
        (s₁.before g').name (r 0) = (s₁.world g').omega ∧
        (s₁.before g').name (r 1) = (s₁.world g').empty := by
  have n := v.w.c.hull.nat
  have m := V.laws.infinity.1.1
  obtain ⟨w,i,q,u⟩ := v.old_value n
  obtain ⟨b,j,t,z⟩ := v.old_value (v.w.c.hull.digits _ m)
  unfold collapsed at u z
  rw [v.w.c.omega,e.natural] at u
  rw [v.w.c.digit m,e.zero] at z
  refine ⟨push w (V.env b),?_,u,z,?_⟩
  · rintro (_|i')
    · exact i
    exact j
  intro I g'
  let a := s₁.before g'
  let p := checkInclusion s₁.site a
  exact ⟨(check_eq _ a q).symm.trans p.natural,(check_eq _ a t).symm.trans p.zero⟩

end IU13B2.Dyadic.InternalTree.Loom

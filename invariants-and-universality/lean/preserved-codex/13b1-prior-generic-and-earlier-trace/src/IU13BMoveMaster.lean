import IU13BMoveInduced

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
variable (m₀ : Frame A₀ P Q C' E)


theorem identity_view (V : ZFCModel.{0}) (C' : V.obj) :
    ∃ R, ∀ G, Pull V C' R G = View V C' G := by
  obtain ⟨R,r⟩ := V.relate C' C' (V.env C') (fun e => e 0 = e 1) (by int16410)
  change V.Rel C' C' R Eq at r
  refine ⟨R,fun G => ?_⟩
  ext p
  constructor
  · rintro ⟨h,q,j,e⟩
    obtain ⟨_,_,_,i,k⟩ := r.1 _ e
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) k
    exact ⟨h,((r.2 _ _ h i).mp e).symm ▸ j⟩
  exact fun l => ⟨l.1,_,l.2,(r.2 _ _ l.1 l.1).mpr rfl⟩

include o m₀
theorem master (small : Count V T) (i : V.mem t C') (cp : V.mem C' T) (ep : V.mem E T) :
    ∃ p, Pushes A₀ p t ∧ ∀ {G}, Generic (tripleOrder A₀) G → p ∈ G →
      Induced V T C' E (View V C' G) ∧ t ∈ View V C' G := by
  obtain ⟨a,s,J,h,_,u,rfl⟩ := m₀.split i
  obtain ⟨F,_,_,z⟩ := first_coordinate_master o.roster small h
  have v := lower_hand u z.refines
  have c₀ : Pushes A₀ (V.ordered (V.sUnion F) (V.ordered s J)) (V.ordered a (V.ordered s J)) :=
    ⟨v,u,(step_simple _ _ _ _ _).mpr
    ⟨z.refines.2.2,((step_simple _ _ _ _ _).mp ((tripleOrder A₀).refl _ v)).2⟩⟩
  exact ⟨_,c₀,fun g k => ⟨trace o m₀ g z.filter k cp ep,i,g.weaker _ k _ c₀⟩⟩

theorem run (d : Decoded V yes θ w x y T C' E r K f U b t) :
    ∃ p, Pushes A₀ p t ∧ ∀ {G}, Generic (tripleOrder A₀) G → p ∈ G →
      Induced V T C' E (View V C' G) ∧ t ∈ View V C' G := by
  obtain ⟨F,i,l,_⟩ := d.internal
  obtain ⟨_,j,_,_,_,_,cp,ep,_⟩ := d
  exact master o m₀ (sym_bound j) (l.valid _ i) cp ep

end IU13B1.Motion

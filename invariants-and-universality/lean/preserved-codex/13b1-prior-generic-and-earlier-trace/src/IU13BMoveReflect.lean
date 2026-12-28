import IU13BMoveTable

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


include o m₀
theorem coherence (d : V.mem D T) (g : DenseOn V C' E D) (z : FilterOver V T P F) :
    ∃ a B, V.mem a F ∧ V.mem B T ∧ Register V P Q S D a B ∧
      ¬Cross.Failure A₀ a B := by
  obtain ⟨a,B,h,i,j⟩ := o.mark d z
  have w := z.sub _ h
  obtain ⟨f,v,x⟩ := roster_index o.roster w
  have e := ((o.roster.entries _).mp w).1
  have l : InternalTree.Settled A₀ T X Q S a f B :=
    ⟨o.ops,o.roster.space,o.roster.points,o.labels,o.stems,o.bank,e,
      o.roster.ok w,v,x,i,fun _ b => ((o.labels _).mp (j.1 _ b)).2⟩
  refine ⟨_,_,h,i,j,?_⟩
  intro u
  obtain ⟨s,J,L,k,q,r,b⟩ := (downward l).mp u
  have win : Window V T X := ⟨o.ops.toBasis,o.roster.points⟩
  obtain ⟨f₁,n₁⟩ := (Fragment.defeat A₀).mp ((win.defeat o.labels e i k q r).mp b)
  obtain ⟨t,K,y,c⟩ := m₀.packet_row w g j q r k f₁ o
  exact n₁ _ _ y (.inr c)

end IU13B1.Motion

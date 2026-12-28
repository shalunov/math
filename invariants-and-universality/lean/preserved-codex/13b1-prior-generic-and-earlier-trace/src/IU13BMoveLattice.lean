import IU13BMoveOuter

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


theorem pull_comparison (pr : V.sub p a) (av : Valid V a) (j : RowAt A₀ p s J)
    (e₀ : Compare V V.omega (C V) a u H s J) (e₁ : Compare V V.omega (C V) a u H t K)
    (st : V.sub s t) :
    Compare V V.omega (C V) p t (V.sUnion (V.pair K J)) s J := by
  obtain ⟨_,_,c₀⟩ := (triple_iff _ _ _ _).mp j
  apply revert_compare av pr c₀
  refine ⟨st,fun _ i₀ => (union_iff _ _ _ _).mpr (.inr i₀),?_⟩
  intro x hx
  obtain ⟨y,v,b₀,q₀⟩ := e₀.2.2 _ hx
  exact ⟨_,v,b₀,fun i hi h₀ z hz l => q₀ i hi h₀ _ hz (Out.mono e₁.1 l)⟩

theorem merge_comparison (e₀ : Compare V V.omega (C V) a u H s J)
    (e₁ : Compare V V.omega (C V) a u H t K) (st : V.sub s t) :
    Compare V V.omega (C V) a u H t (V.sUnion (V.pair K J)) := by
  refine ⟨e₁.1,fun _ l => ((union_iff _ _ _ _).mp l).elim (e₁.2.1 _) (e₀.2.1 _),?_⟩
  intro x hx
  rcases (union_iff _ _ _ _).mp hx with b₀|b₀
  · exact e₁.2.2 _ b₀
  obtain ⟨y,v,j,l⟩ := e₀.2.2 _ b₀
  refine ⟨y,v,j,fun i hi h₀ => l i hi ?_⟩
  rintro ⟨w₀,m,y₁⟩
  exact h₀ ⟨_,m,Out.mono st y₁⟩

end IU13B1.Motion

import IU13BMoveReflect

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


abbrev RowAt (A₀ : Stock V) (p s J : V.obj) := Triple A₀ (V.ordered p (V.ordered s J))
abbrev Pushes (A₀ : Stock V) (u v : V.obj) := Refines (tripleOrder A₀) u v

theorem expanded (i : RowAt A₀ p s J) (j : RowAt A₀ q t K)
    (h : Valid V r) (a₁ : V.sub p r) (b₁ : V.sub q r)
    (c₁ : Compare V V.omega (C V) r s (V.sUnion (V.pair J K)) t K) :
    let z := V.ordered r (V.ordered s (V.sUnion (V.pair J K)))
    Pushes A₀ z (V.ordered p (V.ordered s J)) ∧ Pushes A₀ z (V.ordered q (V.ordered t K)) := by
  obtain ⟨_,u,v⟩ := (triple_iff _ _ _ _).mp i
  obtain ⟨_,y,w₀⟩ := (triple_iff _ _ _ _).mp j
  have l : RowAt A₀ r s (V.sUnion (V.pair J K)) := by
    refine (triple_iff _ _ _ _).mpr
      ⟨h,⟨u.1,merge_family A₀.handsets u.2.1 y.2.1,u.2.2⟩,?_⟩
    intro x hx
    rcases (union_iff _ _ _ _).mp hx with k|k
    · obtain ⟨z,e₁⟩ := v _ k
      exact ⟨z,a₁ _ e₁⟩
    obtain ⟨z,e₁⟩ := w₀ _ k
    exact ⟨z,b₁ _ e₁⟩
  refine ⟨⟨l,i,(step_simple _ _ _ _ _).mpr ⟨a₁,(edge_pair _ _ _ _ _ _ _ _).mpr
    ⟨refl s,fun _ m => (union_iff _ _ _ _).mpr (.inl m),?_⟩⟩⟩,
    ⟨l,j,(step_simple _ _ _ _ _).mpr ⟨b₁,(edge_pair _ _ _ _ _ _ _ _).mpr c₁⟩⟩⟩
  intro x k
  obtain ⟨z,e₁⟩ := v _ k
  exact ⟨z,(inputs h (a₁ _ e₁)).2,a₁ _ e₁,fun _ _ no _ m n₀ => (no ⟨_,m,n₀⟩).elim⟩

theorem open_step (l : Pushes A₀ (V.ordered a (V.ordered s J)) (V.ordered b (V.ordered t K))) :
    V.sub b a ∧ Compare V V.omega (C V) a s J t K := by
  obtain ⟨u,v⟩ := (step_simple _ _ _ _ _).mp l.2.2
  exact ⟨u,(edge_pair _ _ _ _ _ _ _ _).mp v⟩

end IU13B1.Motion

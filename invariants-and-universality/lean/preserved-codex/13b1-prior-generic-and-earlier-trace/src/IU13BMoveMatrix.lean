import IU13BMoveRead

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


theorem matrix (V : ZFCModel.{0}) (C' d π v : V.obj) : ∃ b, Matrix V C' d π v b := by
  obtain ⟨B,l,m⟩ := family (x := V.omega) (fun i _ => labels_total V C' i)
  obtain ⟨b,r⟩ := V.relate (V.sUnion (V.sUnion B)) C'
    (push V.omega (push d (push π (push v (V.env B)))))
    (fun e => ∃ i n, V.mem i (e 2) ∧ V.mem n (e 2) ∧ V.atPair (e 3) n (e 1) ∧
      Bit V (e 4) (e 5) i n ∧ V.atPair (e 6) i (e 0))
    (by unfold Bit Address; int16410)
  refine ⟨b,B,l,m,?_⟩
  intro z p h
  constructor
  · intro a₀
    obtain ⟨_,_,i,_,e⟩ := r.1 _ a₀
    obtain ⟨rfl,rfl⟩ := ordered_inj (M := V) e
    exact (r.2 _ _ i h).mp a₀
  rintro ⟨i,n,j,n₁,a₀,c₁,m₁⟩
  exact (r.2 _ _ (second_bound m₁) h).mpr ⟨i,n,j,n₁,a₀,c₁,m₁⟩

end IU13B1.Motion

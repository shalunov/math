import IU13BTowerActual

namespace IU13B1.Overlap
open IU13B1.Hulls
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


theorem common (sys : System V P L T D φ ψ) (M : Presentation Ω) 
    (i : V.mem a d) (o : V.Ordinal d) (p τ : V.obj)
    (l : List Formula) (params : List V.obj) :
    ∃ H A U f b π s r v X Y Z₀ W t j,
      Source M a d p τ H A U f b π s r v X Y Z₀ W t j l ∧ 
      Rise.Ready V P L A ∧ (∀ x ∈ params, V.mem x A) ∧
      ∀ z J, V.mem z A → V.mem z V.omegaTwo → Cut V P z J →
        ∀ x, V.mem x J → V.mem x A →
          ∃ q, V.atPair L q x ∧ Reading.Master V J L A q := by
  obtain ⟨k,χ,H,A,U,f,b,π,s,r,v,X,Y,Z₀,h,m,u,c⟩ := Rise.prepare_full sys M V.omega τ
    (V.refl_bound _) l (a :: d :: p :: params)
  obtain ⟨W,t,j,s₀⟩ := spine o i m.collapse.hull.count (c a (by simp))
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,⟨⟨k,χ,h⟩,m,i,c a (by simp),c d (by simp),
    c p (by simp),s₀⟩,u,fun x z => c x (by simp [z]),?_⟩
  intro z J hz uz k₀ x j₀ x₀
  have w := Rise.every_cut sys u uz hz
  exact w J k₀ x j₀ x₀

end IU13B1.Overlap

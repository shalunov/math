import IU13BOverlapAssembly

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


variable {A₀ : Stock V}
variable (w : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable {U₀ ρ₀ : V.obj}

variable {sys : System V P L T D φ ψ} {cut : Cut V P t J}
  (asmb : Assembly M A₀ sys Q R a d p τ U₀ ρ₀ H A U f b π s r v X Y Z₀ W t j J q μ
    R₁ S₁ D₁ K₁ σ l₀ cut)

def United (M : Presentation Ω) (B₀ : Presentation Ω') 
    (A₀ : Stock V) (Q R p τ U₀ ρ₀ A b π v S₁ K₁ q σ : V.obj)
    (l₁ : List Formula) (params : List V.obj) :=
    ∃ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁,
      Setup B₀ H₁ A₁ U₁ f₁ t b₁ π₁ σ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ ∧
      V.sub A A₁ ∧ V.mem S₁ A₁ ∧ V.mem K₁ A₁ ∧
      (∀ x ∈ params, V.mem x A₁) ∧
      ∃ l z, Serves B₀ A₁ b₁ π₁ σ s₁ r₁ v₁ X₁ Y₁ q l ∧ Refines Ω z p ∧
        ∀ {Z}, Generic Ω Z → z ∈ Z →
          ∃ F, Generic (tripleOrder A₀) F ∧ Pull V U₀ ρ₀ F = Motion.View V U₀ Z ∧
          ∃ G, ∃ g : Generic Ω' G, l ∈ G ∧ q ∈ G ∧ Starts V Q R G F ∧
            Scans M B₀ Z g A A₁ b π v U₀ S₁ K₁ f₁ τ σ

include asmb in
theorem Assembly.joined {q' : V.obj} (u : Refines (internalOrder (cut_order sys.iter.orderOn cut)) q' q)
    (l₁ : List Formula) (params : List V.obj) :
    United (t := t) M (Cross.graph (cut_order sys.iter.orderOn cut)) A₀
      Q R p τ U₀ ρ₀ A b π v S₁ K₁ q' σ l₁ params := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,_,_,_,i₀,i₁,m',rst⟩ :=
    two asmb.source sys cut asmb.copy asmb.feed (q := q')
      (fun l k' => asmb.lift l (k'.trans u)) u.1 l₁ params
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,h.data,h.covers.1,i₀,i₁,m',rst⟩

end IU13B1.Overlap

import IU13BOverlapScan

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

include w in
theorem two (sys : System V P L T D φ ψ) (cut : Cut V P t J)
    (c : CopyName (Cross.graph (cut_order sys.iter.orderOn cut)) A f b π v μ R₁ S₁ D₁ K₁ σ)
    (feed : Feeds (Cross.graph (cut_order sys.iter.orderOn cut)) A₀ Q R A f U₀ ρ₀ μ)
    (join : ∀ l, Refines (internalOrder (cut_order sys.iter.orderOn cut)) l q →
      Joins Ω (internalOrder (cut_order sys.iter.orderOn cut)) A₀
        (fun Z F => Pull V U₀ ρ₀ F = Motion.View V U₀ Z) Q R p l)
    (hq : V.mem q J) (l₁ : List Formula) (params : List V.obj) :
    let B' := Cross.graph (cut_order sys.iter.orderOn cut)
    let O' := internalOrder (cut_order sys.iter.orderOn cut)
    ∃ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁,
      Next B' A U W D₁ t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ ∧
      Rise.Ready V P L A₁ ∧ V.mem f A₁ ∧ V.mem j A₁ ∧ V.mem S₁ A₁ ∧ V.mem K₁ A₁ ∧
      (∀ x ∈ params, V.mem x A₁) ∧
      ∃ l z, Serves B' A₁ b₁ π₁ σ s₁ r₁ v₁ X₁ Y₁ q l ∧ Refines Ω z p ∧
        ∀ {Z}, Generic Ω Z → z ∈ Z →
          ∃ F, Generic (tripleOrder A₀) F ∧ Pull V U₀ ρ₀ F = Motion.View V U₀ Z ∧
          ∃ G, ∃ g : Generic O' G, l ∈ G ∧ q ∈ G ∧ Starts V Q R G F ∧
            Scans M B' Z g A A₁ b π v U₀ S₁ K₁ f₁ τ σ := by
  intro B' O'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,u,i₁,i₂,i₃,i₄,list,l,sv⟩ :=
    register_cut w sys cut c hq l₁ params
  obtain ⟨z,k',u'⟩ := join l sv.2.1
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,u,i₁,i₂,i₃,i₄,list,l,z,sv,k',?_⟩
  intro Z zz hz
  obtain ⟨F,y,e,G,g,m',st⟩ := u' zz hz
  exact ⟨F,y,e,G,g,m',g.weaker _ m' _ sv.2.1,st,
    readings w c feed h i₃ i₄ zz y e g st (master_hits B' sv.1 g m')⟩

end IU13B1.Overlap

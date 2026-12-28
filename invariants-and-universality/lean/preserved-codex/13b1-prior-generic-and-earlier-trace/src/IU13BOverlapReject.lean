import IU13BOverlapTwo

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

variable {C' h₀ f' u' : V.obj}

structure Denial (M : Presentation Ω) (C' f' u' q σ x y : V.obj) : Prop where
  left : real V x
  right : real V y
  rejects : ∀ {G}, ∀ g : Generic Ω G, q ∈ G →
    (extension M g).atPair (g.name f') (check M g x) (check M g y) ∧
      ¬((extension M g).atPair (g.name u') (g.name σ) (check M g x) ↔ V.atPair C' x y)

include w in
theorem rejection (sys : System V P L T D φ ψ) (cut : Cut V P t J)
    (c : CopyName (Cross.graph (cut_order sys.iter.orderOn cut)) A f b π v μ R₁ S₁ D₁ K₁ σ)
    (feed : Feeds (Cross.graph (cut_order sys.iter.orderOn cut)) A₀ Q R A f U₀ ρ₀ μ)
    (join : ∀ l, Refines (internalOrder (cut_order sys.iter.orderOn cut)) l q →
      Joins Ω (internalOrder (cut_order sys.iter.orderOn cut)) A₀
        (fun Z F => Pull V U₀ ρ₀ F = Motion.View V U₀ Z) Q R p l)
    (rej : Reject (Cross.graph (cut_order sys.iter.orderOn cut)) C' f' u' q σ)
    (l₁ : List Formula) (params : List V.obj) :
    let B' := Cross.graph (cut_order sys.iter.orderOn cut)
    let O' := internalOrder (cut_order sys.iter.orderOn cut)
    ∃ x y q', Refines O' q' q ∧ Denial B' C' f' u' q' σ x y ∧
    ∃ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁,
      Next B' A U W D₁ t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ ∧
      Rise.Ready V P L A₁ ∧ V.mem f A₁ ∧ V.mem j A₁ ∧ V.mem S₁ A₁ ∧ V.mem K₁ A₁ ∧
      V.mem x A₁ ∧ V.mem y A₁ ∧ V.mem q' A₁ ∧ (∀ x ∈ params, V.mem x A₁) ∧
      ∃ l z, Serves B' A₁ b₁ π₁ σ s₁ r₁ v₁ X₁ Y₁ q' l ∧ Refines Ω z p ∧
        ∀ {Z}, Generic Ω Z → z ∈ Z →
          ∃ F, Generic (tripleOrder A₀) F ∧ Pull V U₀ ρ₀ F = Motion.View V U₀ Z ∧
          ∃ G, ∃ g : Generic O' G, l ∈ G ∧ q' ∈ G ∧ Starts V Q R G F ∧
            Scans M B' Z g A A₁ b π v U₀ S₁ K₁ f₁ τ σ := by
  intro B' O'
  obtain ⟨x,y,hx,hy,q',le,no⟩ := rej
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,h,u,i₁,i₂,i₃,i₄,ls,rst⟩ :=
    two w sys cut c feed (q := q') (fun l k' => join l (k'.trans le)) le.1 l₁
      (x :: y :: q' :: params)
  exact ⟨x,y,q',le,⟨hx,hy,no⟩,_,_,_,_,_,_,_,_,_,_,_,_,h,u,i₁,i₂,i₃,i₄,ls _ (by simp),
    ls _ (by simp),ls _ (by simp),fun x k => ls _ (by simp [k]),rst⟩

end IU13B1.Overlap

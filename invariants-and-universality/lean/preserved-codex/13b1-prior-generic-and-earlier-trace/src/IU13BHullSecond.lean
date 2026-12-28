import IU13BHullProjection

namespace IU13B1.Hulls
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


structure Next (B₀ : Presentation Ω') (A U W D₁ t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ : V.obj)
    (l₁ : List Formula) : Prop where
  high : ∃ k χ, Universe V k χ H₁
  data : Setup B₀ H₁ A₁ U₁ f₁ t b₁ π₁ σ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁
  contains : V.mem A A₁ ∧ V.mem U A₁ ∧ V.mem W A₁ ∧ V.mem D₁ A₁
  covers : V.sub A A₁ ∧ V.sub U A₁ ∧ V.sub W A₁ ∧ V.sub D₁ A₁
  serve : ∀ p, V.mem p B₀.carrier → V.mem p A₁ →
    ∃ q, Serves B₀ A₁ b₁ π₁ σ s₁ r₁ v₁ X₁ Y₁ p q

theorem second (w : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
    (sys : System V P L T D φ ψ) (cut : Cut V P t J)
    (c : Count V D₁) (σ : V.obj) (l₁ : List Formula) (params : List V.obj) :
    let B₀ := Cross.graph (cut_order sys.iter.orderOn cut)
    ∃ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁,
      Next B₀ A U W D₁ t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ ∧
      Rise.Ready V P L A₁ ∧ V.mem t A₁ ∧ ∀ x ∈ params, V.mem x A₁ := by
  intro B₀
  have e := V.laws.omegaTwo_spec
  obtain ⟨k,χ,H₁,A₁,U₁,f₁,b₁,π₁,s₁,r₁,v₁,X₁,Y₁,Z₁,u,m,h,r₀,i,z⟩ :=
    cut_reader sys (e.1.1.1 _ e.2.1 _ w.spine.short) cut B₀ t σ (below_one w.spine.short)
      l₁ (A :: U :: W :: D₁ :: params)
  have y := m.collapse.hull.elements
  have m₀ := w.main.collapse
  exact ⟨_,_,_,_,_,_,_,_,_,_,_,_,⟨⟨_,_,u⟩,m,⟨h _ (by simp),h _ (by simp),
    h _ (by simp),h _ (by simp)⟩,⟨y _ (h _ (by simp)) m₀.hull.count,
    y _ (h _ (by simp)) m₀.count,y _ (h _ (by simp)) w.spine.small,y _ (h _ (by simp)) c⟩,
    fun p a₀ => z p ((B₀.valid _).mp a₀)⟩,r₀,i,fun x a₀ => h x (by simp [a₀])⟩

end IU13B1.Hulls

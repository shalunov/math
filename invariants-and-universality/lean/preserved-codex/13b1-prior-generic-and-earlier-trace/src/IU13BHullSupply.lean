import IU13BHullSimultaneous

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


variable (w : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
    (c : CopyName B₀ A f b π v μ R₁ S₁ D₁ K₁ σ)
    (h₂ : Next B₀ A U W D₁ t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)

include w c h₂ in
theorem under (i : V.mem S₁ A₁) (k : V.mem K₁ A₁)
    (i₀ : V.mem q B₀.carrier) (a₀ : V.mem q A₁) :
    ∃ l, Refines Ω' l q ∧ Reading.Master V B₀.carrier B₀.edges A₁ l ∧
      ∀ {G₀}, ∀ g : Generic Ω' G₀, l ∈ G₀ →
        let F := Collected V A₁ f₁ G₀
        q ∈ G₀ ∧ LocalFilter V B₀.carrier B₀.edges A₁ (Reading.Trace V A₁ G₀) ∧
        (∀ x, x ∈ Inner V A S₁ f₁ F ↔ V.mem x A ∧
          g.mem (check B₀ g (V.app f x)) (g.name μ)) ∧
        real (extension B₀ g) (g.name σ) ∧
        ∀ n, V.mem n V.omega → (g.mem (check B₀ g n) (g.name σ) ↔
          Bank13B2.read V F (V.app f₁ K₁) n) := by
  obtain ⟨l,m,r,_⟩ := h₂.serve q i₀ a₀
  refine ⟨l,r,m,?_⟩
  intro G₀ g u F
  have z₀ := master_hits B₀ m g u
  obtain ⟨x,y⟩ := through w c h₂ i k g z₀
  exact ⟨g.weaker _ u _ r,trace_filter (graph_order B₀) h₂.data.tests h₂.data.old
    (to_meets B₀ g) z₀,x,(c.word g).1,y⟩

include w in
theorem prepare_short (sys : System V P L T D φ ψ) (cut : Cut V P t J)
    (μ : V.obj) (l₁ : List Formula) (params : List V.obj) :
    let B₀ := Cross.graph (cut_order sys.iter.orderOn cut)
    ∃ R₁ S₁ D₁ K₁ σ,
      CopyName B₀ A f b π v μ R₁ S₁ D₁ K₁ σ ∧
      ∃ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁,
        Next B₀ A U W D₁ t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ ∧
        V.mem f A₁ ∧ V.mem j A₁ ∧ V.mem S₁ A₁ ∧ V.mem K₁ A₁ ∧ V.mem t A₁ ∧
        Rise.Ready V P L A₁ ∧ ∀ x ∈ params, V.mem x A₁ := by
  intro B₀
  obtain ⟨R₁,S₁,D₁,K₁,σ,u⟩ := copy_name B₀ w.main.collapse.maps.1
    w.main.collapse.hull.count b π v μ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,z,h,m,n⟩ := second w sys cut u.size σ l₁
    (f :: j :: S₁ :: K₁ :: params)
  exact ⟨_,_,_,_,_,u,_,_,_,_,_,_,_,_,_,_,_,_,z,n _ (by simp),n _ (by simp),
    n _ (by simp),n _ (by simp),m,h,fun x e => n x (by simp [e])⟩

end IU13B1.Hulls

import IU13BCausalCandidate

namespace IU13B1.Causal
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
open IU13B1.Hulls IU13B1.Overlap
variable {u₀ b₀ q₀ J₀ d₀ q₁ t₀ c₀ t₁ a₀ p₀ τ₀ σ₀ ξ θ : V.obj}

open IU13B1.Supports
variable {i c m w : V.obj}
variable {δ : Rule}
variable {o : V.obj}
variable {β : V.obj}
variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable (tr : Translation M B₀ d A U f b π v W j K β μ R S D T σ)
variable {Ω₁ : IU11121.Forcing.Order V.toSets} {M₁ : Presentation Ω₁}
variable {h : V.obj}
variable (nxt : Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
variable {U₀ ρ₀ f₀ f' u' g' z' C' B' τ' t' U' : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}

def Joined (Ω : IU11121.Forcing.Order V.toSets) (N : Presentation Ω') (A₀ : Stock V)
    (Rel : Set V.obj → Set V.obj → Prop) (Q R p q A U W k : V.obj) :=
  ∀ y, Refines Ω' y q → ∀ σ l₁ (args : List V.obj),
    ∃ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁,
      Next N A U W V.omega k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ ∧
      V.mem y A₁ ∧ (∀ x ∈ args, V.mem x A₁) ∧
      ∃ l z, Serves N A₁ b₁ π₁ σ s₁ r₁ v₁ X₁ Y₁ y l ∧ Refines Ω z p ∧
        ∀ {Z}, Generic Ω Z → z ∈ Z → ∃ F, Generic (tripleOrder A₀) F ∧ Rel Z F ∧
          ∃ G, Generic Ω' G ∧ l ∈ G ∧ y ∈ G ∧ Starts V Q R G F ∧ Hits V N.carrier N.edges A₁ G

theorem choose_hull [Countable V.obj] (sys : System V P L T D φ ψ)
    (s₀ : Cross.Stage V P L T D Q R V.empty) (m₀ : Mounted s₀ X Y U H)
    (M : Presentation Ω) (i : V.mem a d) (o : V.Ordinal d)
    (old : Opens Ω A₀ Rel p) (live : Insists Ω A₀ Rel p)
    (τ : V.obj) (l₀ : List Formula) (params : List V.obj) :
    ∃ H' A U' f b π s r v X' Y' Z₀ W t j,
      Source M a d p τ H' A U' f b π s r v X' Y' Z₀ W t j l₀ ∧
      Rise.Ready V P L A ∧ (∀ x ∈ params, V.mem x A) ∧
      ∃ q c, V.mem c V.omegaOne ∧ V.mem t c ∧
        ∀ k J, V.sub c k → V.mem k V.omegaOne → ∀ cut : Cut V P k J,
          V.mem q J ∧ Joined Ω (Cross.graph (cut_order sys.iter.orderOn cut))
            A₀ Rel Q R p q A U' W k := by
  obtain ⟨_,w⟩ := cut_exists V P V.omegaOne
  let N := Cross.graph (cut_order sys.iter.orderOn w)
  obtain ⟨u,_⟩ := labels_total V N.carrier τ
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,src,e,h,q,c,_,_,_,_,_,_,hc,tc,run⟩ :=
    linked sys s₀ m₀ M w i o old live τ u l₀ params
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,src,e,h,q,c,hc,tc,?_⟩
  intro k J b l cut
  obtain ⟨v,_,n⟩ := run k J b l cut
  refine ⟨v,?_⟩
  intro y r σ l₁ args
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,nx,_,y₀,k₁,u,z,sv,j,w'⟩ := n y r σ l₁ args
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,nx,y₀,k₁,u,z,sv,j,?_⟩
  intro Z g hz
  obtain ⟨_,g₀,d,_,g₁,b₁,y₁,t,h',_⟩ := w' g hz
  exact ⟨_,g₀,d,_,g₁,b₁,y₁,t,h'⟩

end IU13B1.Causal

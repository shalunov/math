import IU13BCausalBuild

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
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}

def ComparedAt (M : Presentation Ω) (N : Presentation Ω')
    (p q h C' f₀ Q R k d A U f b π v W j l : V.obj) (l₁ : List Formula) :=
  ∃ K β μ R' S' D' T' σ ν x y q' f' u',
    Translation M N d A U f b π v W j K β μ R' S' D' T' σ ∧
    (∀ {G}, ∀ g : Generic Ω' G, Admits N g h ν ∧ (Admits N g h σ → g.name ν = g.name σ)) ∧
    Refines Ω' q' q ∧ BaseGraph N Q R f' ∧ Evaluator N h V.empty (V.succ V.one) V.empty u' ∧
    Denial N C' f' u' q' ν x y ∧
    ∃ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁,
      Next N A U W D' k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ (forms l₁) ∧
      V.mem q' A₁ ∧ V.mem x A₁ ∧ V.mem y A₁ ∧ V.mem j A₁ ∧ V.mem f A₁ ∧
      ∃ u z I, Serves N A₁ b₁ π₁ σ s₁ r₁ v₁ X₁ Y₁ q' u ∧ Refines Ω z p ∧
        ∀ {Z}, ∀ gen : Generic Ω Z, z ∈ Z →
          (extension M gen).atPair (gen.name f₀) (check M gen x) (check M gen y) ∧
          ∃ G, ∃ g : Generic Ω' G, u ∈ G ∧ q' ∈ G ∧
            CandidateAt N A₁ U₁ f₁ q' l I g ∧
            Inner V A S' f₁ (Collected V A₁ f₁ G) = Rows N g M.carrier A W β ∧
            (∀ n, V.mem n V.omega → (g.mem (check N g n) (g.name σ) ↔
              Bank13B2.read V (Collected V A₁ f₁ G) (V.app f₁ T') n)) ∧
            (∀ a b, real V a → real V b →
              ((extension M gen).atPair (gen.name f₀) (check M gen a) (check M gen b) ↔
              (extension N g).atPair (g.name f') (check N g a) (check N g b))) ∧
            ¬((extension N g).atPair (g.name u') (g.name ν) (check N g x) ↔ V.atPair C' x y)

def Prepared (M : Presentation Ω) (sys : System V P L T D φ ψ)
    (a d p τ h C' f₀ Q R : V.obj) (l₀ : List Formula) :=
  ∃ H A U f b π s r v X Y Z₀ W t j q c,
    Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀ ∧
    Rise.Ready V P L A ∧ V.mem c V.omegaOne ∧ V.mem t c ∧
    (∀ x, V.mem x M.carrier → V.mem x A → Hulls.Packet V A d x) ∧
    ∀ k J, V.sub c k → V.mem k V.omegaOne → ∀ cut : Cut V P k J,
      V.mem q J ∧ ∀ l B, V.Map l V.omega B → ∀ l₁,
        ComparedAt M (Cross.graph (cut_order sys.iter.orderOn cut))
          p q h C' f₀ Q R k d A U f b π v W j l l₁

end IU13B1.Causal

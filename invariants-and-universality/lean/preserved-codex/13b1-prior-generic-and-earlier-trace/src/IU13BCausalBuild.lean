import IU13BCausalTrial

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

theorem build [Countable V.obj] (sys : System V P' L' T' D' φ ψ)
    (hk : V.mem k V.omegaTwo) (cut : Cut V P' k J)
    (src : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
    (copy : Translation M (Cross.graph (cut_order sys.iter.orderOn cut))
      d A U f b π v W j K β μ R S D T σ)
    (serve : Joined Ω (Cross.graph (cut_order sys.iter.orderOn cut)) A₀ Rel Q' R' p q A U W k)
    (le : Refines (internalOrder (cut_order sys.iter.orderOn cut)) q' q)
    (ml : V.Map l V.omega B) (l₁ : List Formula) (args : List V.obj) :
    let N := Cross.graph (cut_order sys.iter.orderOn cut)
    let O' := internalOrder (cut_order sys.iter.orderOn cut)
    ∃ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁,
      Next N A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ (forms l₁) ∧
      V.mem q' A₁ ∧ (∀ x ∈ args, V.mem x A₁) ∧ V.mem j A₁ ∧ V.mem f A₁ ∧
      ∃ u z I, Serves N A₁ b₁ π₁ σ s₁ r₁ v₁ X₁ Y₁ q' u ∧ Refines Ω z p ∧
        ∀ {Z}, Generic Ω Z → z ∈ Z → ∃ F, Generic (tripleOrder A₀) F ∧ Rel Z F ∧
          ∃ G, ∃ g : Generic O' G, u ∈ G ∧ q' ∈ G ∧ Starts V Q' R' G F ∧
            Hits V N.carrier N.edges A₁ G ∧ CandidateAt N A₁ U₁ f₁ q' l I g ∧
            Inner V A S f₁ (Collected V A₁ f₁ G) = Rows N g M.carrier A W β ∧
            ∀ n, V.mem n V.omega → (g.mem (check N g n) (g.name σ) ↔
              Bank13B2.read V (Collected V A₁ f₁ G) (V.app f₁ T) n) := by
  intro N O'
  obtain ⟨c₁,c₂,ag⟩ := agenda V P' L'
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,nx,y,h,u,z,sv,zp,out⟩ :=
    serve q' le σ (forms l₁) (c₁ :: c₂ :: l :: S :: D :: T :: j :: f :: args)
  have nx' := cover nx (h D (by simp)) copy.realName.size
  obtain ⟨_,_,ht⟩ := nx'.high
  obtain ⟨I,make⟩ := candidate sys hk cut ht.transitive nx'.data ag
    (h c₁ (by simp)) (h c₂ (by simp)) ml (h l (by simp)) y
  refine ⟨_,_,_,_,_,_,_,_,_,_,_,_,nx',y,fun x e => h x (by simp [e]),
    h j (by simp),h f (by simp),u,z,I,sv,zp,?_⟩
  intro Z gen m
  obtain ⟨F,g₀,eq,G,g,hg,qg,st,hit⟩ := out gen m
  exact ⟨F,g₀,eq,G,g,hg,qg,st,hit,make g hit qg,through src copy nx'
    (h S (by simp)) (h T (by simp)) g hit⟩

end IU13B1.Causal

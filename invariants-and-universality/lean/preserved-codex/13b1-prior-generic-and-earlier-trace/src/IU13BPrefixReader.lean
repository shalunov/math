import IU13BPrefixObey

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
variable {φ₀ ψ₀ : Formula} {u₁ v₂ : V.obj}


def RecordedAt (N : Presentation Ω') (A S T σ r l : V.obj) (I' : Set V.obj)
    (g : Generic Ω' G) :=
  ∃ A₁ U₁ f₁ I, V.isTrans U₁ ∧ Count V U₁ ∧
    CandidateAt N A₁ U₁ f₁ r l I g ∧ Inner V A S f₁ (Collected V A₁ f₁ G) = I' ∧
      ∀ n, V.mem n V.omega → (g.mem (check N g n) (g.name σ) ↔
        Bank13B2.read V (Collected V A₁ f₁ G) (V.app f₁ T) n)

include w₀ in
theorem serving [Countable V.obj] (sys : System V P' L' T' D' φ ψ)
    (hk : V.mem k V.omegaOne) (cut : Cut V P' k J)
    (copy : Translation M (Cross.graph (cut_order sys.iter.orderOn cut)) d A U f b π v W j K β μ R S D T σ)
    (hr : V.mem r₁ J) (ml : V.Map l V.omega B) :
    let N := Cross.graph (cut_order sys.iter.orderOn cut)
    let O' := internalOrder (cut_order sys.iter.orderOn cut)
    ∃ u, Refines O' u r₁ ∧ ∀ {G}, ∀ g : Generic O' G, u ∈ G →
      RecordedAt N A S T σ r₁ l (Rows N g M.carrier A W β) g := by
  intro N O'
  have h := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ hk
  obtain ⟨c₁,c₂,ag⟩ := agenda V P' L'
  obtain ⟨_,_,H₁,A₁,U₁,f₁,b₁,π₁,s₁,r',v₁,X₁,Y₁,Z₁,u,data,a₁,_,_,serve⟩ :=
    cut_reader sys h cut N k σ (below_one hk) (forms []) [A,U,W,r₁,c₁,c₂,l,S,D,T]
  have el := data.collapse.hull.elements
  have m₁ := w₀.main.collapse
  have nx : Next N A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r' v₁ X₁ Y₁ Z₁ (forms []) :=
    ⟨⟨_,_,u⟩,data,⟨a₁ _ (by simp),a₁ _ (by simp),a₁ _ (by simp),a₁ _ (by simp)⟩,
      ⟨el _ (a₁ _ (by simp)) m₁.hull.count,el _ (a₁ _ (by simp)) m₁.count,
        el _ (a₁ _ (by simp)) w₀.spine.small,el _ (a₁ _ (by simp)) copy.realName.size⟩,
      fun p hp => serve p ((N.valid _).mp hp)⟩
  obtain ⟨I,make⟩ := candidate sys h cut u.transitive data ag
    (a₁ _ (by simp)) (a₁ _ (by simp)) ml (a₁ _ (by simp)) (q := r₁) (a₁ _ (by simp))
  obtain ⟨z,sv⟩ := serve r₁ hr (a₁ _ (by simp))
  refine ⟨z,sv.2.1,?_⟩
  intro G g hz
  have hit := master_hits N sv.1 g hz
  exact ⟨_,_,_,I,data.collapse.transitive,data.collapse.count,
    make g hit (g.weaker _ hz _ sv.2.1),through w₀ copy nx (a₁ _ (by simp)) (a₁ _ (by simp)) g hit⟩

end IU13B1.Causal

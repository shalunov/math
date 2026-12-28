import IU13BCausalTrace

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

theorem every_index [Countable V.obj] (sys : System V P L T D φ ψ)
    (i : V.mem k V.omegaTwo) (cut : Cut V P k J)
    (c : Fragment.Collapse V H A U f l₀)
    (g : Generic (internalOrder (cut_order sys.iter.orderOn cut)) G)
    (m : V.Map l V.omega B) (u : V.mem l A) :
    V.Map (V.app f l) V.omega U ∧ Wide.Test V J l (V.app f l) G (Collected V A f G) := by
  obtain ⟨b,e⟩ := roster_image c m u
  refine ⟨b,?_⟩
  intro n hn
  have eq : V.app (V.app f l) n ∈ Collected V A f G ↔ V.app l n ∈ G := by
    have r : n ∈ Stream V (V.app f l) (Collected V A f G) ↔ n ∈ Stream V l G := by rw [e]
    exact ⟨fun y => (r.mp ⟨hn,y⟩).2,fun y => (r.mpr ⟨hn,y⟩).2⟩
  refine eq.trans ⟨fun z => ⟨g.valid _ z,fun _ h => ⟨_,z,h⟩⟩,?_⟩
  exact fun z => (Guard.cut_entries sys i cut g z.1).mpr z.2

def CandidateAt (B₀ : Presentation Ω') (A U f q l w : V.obj) (g : Generic Ω' G) :=
  let C' := V.app f B₀.carrier
  let E' := V.app f B₀.edges
  let F := Collected V A f G
  Induced V U C' E' F ∧ V.app f q ∈ F ∧
    Visible (checkInclusion B₀ g) (g.name w) F ∧
    V.Map (V.app f l) V.omega U ∧ Wide.Test V B₀.carrier l (V.app f l) G F ∧
    ∀ x Y, V.Map x V.omega Y → V.mem x A →
      Wide.Test V B₀.carrier x (V.app f x) G F

end IU13B1.Causal

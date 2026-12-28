import IU13BCausalEnumeration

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

theorem candidate [Countable V.obj] (sys : System V P L T D φ ψ)
    (i : V.mem k V.omegaTwo) (cut : Cut V P k J)
    (u : V.isTrans H)
    (setup₀ : Setup (Cross.graph (cut_order sys.iter.orderOn cut))
      H A U f k b π σ s r v X Y Z₀ (forms l₀))
    (ag : Supports.Agenda V P L z w) (hz : V.mem z A) (hw : V.mem w A)
    (m : V.Map l V.omega B) (hl : V.mem l A) (hq : V.mem q A) :
    let N := Cross.graph (cut_order sys.iter.orderOn cut)
    ∃ I, ∀ {G}, ∀ g : Generic (internalOrder (cut_order sys.iter.orderOn cut)) G,
      Hits V N.carrier N.edges A G → q ∈ G → CandidateAt N A U f q l I g := by
  intro N
  have c := setup₀.collapse
  obtain ⟨pow,t,rs,tr⟩ := on_cut sys.iter cut N u c setup₀.old ag hz hw
  obtain ⟨_,I,y,e⟩ := recorder N c setup₀.old
  refine ⟨I,?_⟩
  intro G g hit mem
  have h := trace_filter (graph_order N) setup₀.tests setup₀.old (to_meets N g) hit
  have vis := y g
  rw [e g] at vis
  obtain ⟨t₀,_⟩ := every_index sys i cut c g m hl
  have e₀ : J = N.carrier := V.laws.ext _ _ fun x => (N.valid x).symm
  have test (x Y) (j : V.Map x V.omega Y) (l : V.mem x A) :
      Wide.Test V N.carrier x (V.app f x) G (Collected V A f G) := by
    rw [←e₀]
    exact (every_index sys i cut c g j l).2
  exact ⟨Supports.induced N u c setup₀.old setup₀.edges pow rs tr h,
    ⟨q,mem,hq,rfl⟩,vis,t₀,test _ _ m hl,test⟩

theorem cover (y : Next B₀ A U W V.omega k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
    (m : V.mem D A₁) (d : Count V D) :
    Next B₀ A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ :=
  ⟨y.high,y.data,⟨y.contains.1,y.contains.2.1,y.contains.2.2.1,m⟩,
    ⟨y.covers.1,y.covers.2.1,y.covers.2.2.1,y.data.collapse.hull.elements _ m d⟩,y.serve⟩

end IU13B1.Causal

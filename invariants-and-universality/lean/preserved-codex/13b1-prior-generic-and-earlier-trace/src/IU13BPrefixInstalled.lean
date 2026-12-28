import IU13BPrefixLater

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


variable (sys : System V P' L' T' D' φ ψ)
    (s₀ : Cross.Stage V P' L' T' D' Q' R' V.empty)
    (m₀ : Mounted s₀ X₁ Y₁ U₁ H₁)

include w₀ m₀ in
theorem install [Countable V.obj]
    (old : Opens Ω A₀ Rel p) (live : Insists Ω A₀ Rel p)
    (ch : ChosenAt V φ P' L' T' D' M.carrier W f j d K p t q) :
    ∃ m, V.mem m P' ∧ early V m t ∧
      (∀ i w, i ≠ V.empty → V.atPair q i w → V.atPair m i w) ∧
      ∀ k J, V.sub t k → V.mem k V.omegaTwo → ∀ cut : Cut V P' k J,
        let O' := internalOrder (cut_order sys.iter.orderOn cut)
        V.mem m J ∧ ∀ y, Refines O' y m → Joins Ω O' A₀ Rel Q' R' p y := by
  obtain ⟨c,hc,slot⟩ := old
  obtain ⟨r₀,u,hr,h₀,h₁⟩ := every_slot s₀ m₀ c hc
  obtain ⟨hr',er⟩ := (s₀.right _).mp hr
  obtain ⟨m,m₁,e,mr,keep⟩ := overlay sys w₀.spine.short w₀.spine.positive ch hr' er
  refine ⟨m,m₁,e,keep,?_⟩
  intro k J tk hk cut O'
  refine ⟨(cut _).mpr ⟨m₁,early_mono tk e⟩,?_⟩
  intro y hy
  apply Overlap.transfer sys s₀ m₀ A₀ cut hk (tk _ w₀.spine.positive) c slot live hy.1
  intro G F g yg st
  have weak := ((meeting_iff _).mp g).weak
  have mg := weak _ _ yg m₁ hy.2.2
  exact h₁ ▸ (st _ hr).mp (weak _ _ mg hr' mr) u h₀

end IU13B1.Causal

import IU13BCausalRow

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

include w₀ tr in
theorem all_terms (g : Generic Ω' G) (q₀ : V.mem q M.carrier → V.mem q A → Hulls.Packet V A d q) :
    let E := extension B₀ g
    let e := checkInclusion B₀ g
    q ∈ Rows B₀ g M.carrier A W β ↔ V.mem q A ∧ V.mem q M.carrier ∧
      ∀ i u, V.mem i W → V.atPair q i u →
        ∃ I, InducedBelow B₀ g M.carrier A W f β i I ∧
          Slot E (filterObj B₀ g) E.omega (e.j (V.app j i)) I (e.j (V.app f u)) := by
  intro E e
  refine and_congr_right fun m => and_congr_right fun y => ?_
  refine (pass_iff e).trans ?_
  have go (i u) (hi : V.mem i W) (l : V.atPair q i u) :=
    entry w₀ tr g hi ((q₀ y m).location _ _ l).2.2
  constructor
  · intro h i u hi l
    obtain ⟨I,z,k⟩ := go _ _ hi l
    exact ⟨_,z,k.mp (h _ _ hi l)⟩
  intro h i u hi l
  obtain ⟨I,z,k⟩ := go _ _ hi l
  obtain ⟨J,t,r⟩ := h _ _ hi l
  have eq : I = J := E.laws.ext _ _ fun x => (z x).trans (t x).symm
  exact k.mpr (eq.symm ▸ r)

end IU13B1.Causal

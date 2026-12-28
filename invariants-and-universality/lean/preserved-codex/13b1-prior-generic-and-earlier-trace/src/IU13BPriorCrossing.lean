import IU13BPriorMisread

namespace IU13B1.Prior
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

variable {o : V.obj}
variable {β : V.obj}

open IU13B1.Causal
variable {W' : ZFCModel.{0}} {T' X' Y' A' H' F' I' B' E'₀ : V.obj}
variable {V' : ZFCModel.{0}} {B'₀ : Stock V}

variable (w₀ : Source M a d p τ H A U f b π s r v X Y Z₀ W t j l₀)
variable {U₀ ρ₀ f₀ f' u' g' z' C' h : V.obj} {A₀ : Stock V}
variable {Rel : Set V.obj → Set V.obj → Prop}
variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (sys : System V P' L' T' D' φ ψ)
    (s₀ : Cross.Stage V P' L' T' D' Q' R' V.empty)
    (m₀ : Mounted s₀ X₁ Y₁ U₁ H₁)

def Crossing (M : Presentation Ω) (sys : System V P' L' T' D' φ ψ) (cut : Cut V P' k J)
    (hk : V.mem k V.omegaOne) (a d p c t A U f b π v W j h C' f₀ l τ ξ : V.obj) :=
  let N := Cross.graph (cut_order sys.iter.orderOn cut)
  ∃ K β μ R S D T σ q m r i y₀ x y yes H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁,
    Translation M N d A U f b π v W j K β μ R S D T σ ∧
    ChosenAt V φ P' L' T' D' M.carrier W f j d K p t q ∧
    (∀ i w, i ≠ V.empty → V.atPair q i w → V.atPair m i w) ∧
    Refines (internalOrder (cut_order sys.iter.orderOn cut)) r m ∧
    Next N A U W D k σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁ ∧
    Rise.Ready V P' L' A₁ ∧ V.mem S A₁ ∧ V.mem T A₁ ∧ V.mem r A₁ ∧
    real V x ∧ real V y ∧ ¬sign yes (V.atPair C' x y) ∧ Contrary N h x r T yes U₁ f₁ ∧
    Refines Ω y₀ c ∧
    ∀ {Z}, ∀ z : Generic Ω Z, y₀ ∈ Z →
      (extension M z).atPair (z.name f₀) (check M z x) (check M z y) ∧
      ¬Matches M N A S f₁ U₁ r z ∧
      ∃ G, ∃ g : Generic (internalOrder sys.iter.orderOn) G,
        let hz := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ hk
        let z' := segment_generic sys.iter hz cut g
        CandidateAt N A₁ U₁ f₁ r l i z' ∧
        Inner V A S f₁ (Collected V A₁ f₁ (segment V G J)) = Rows N z' M.carrier A W β ∧
        FirstCut M N z' Z A W β a ∧
        Afterwards sys cut hz g M.carrier W f j a d K β p m ∧
        ∃ (N₁ : ZFCModel.{0}) (l' : Inclusion (extension M z) N₁)
          (e' : Inclusion (extension N z') N₁), Countable N₁.obj ∧
          (∀ x, e'.j ((checkInclusion N z').j x) = (compose (checkInclusion M z) l').j x) ∧
          (∃ n, V.mem n V.omega ∧ ¬(z.mem (check M z n) (z.name τ) ↔
            Bank13B2.read V (Collected V A₁ f₁ (segment V G J)) (V.app f₁ T) n)) ∧
          ∃ q' i' u, V.mem a i' ∧ Fault M N z z' A W β q' i' u ∧
            Conflict M N z z' l' e' A W f j ξ β i' u

end IU13B1.Prior

import IU13BPriorAnchor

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

include w₀ m₀ in
theorem over_master [Countable V.obj] (le : Refines Ω c p)
    (old : Opens Ω A₀ Rel c) (live : Insists Ω A₀ Rel c)
    (ch : ChosenAt V φ P' L' T' D' M.carrier W f j d K p t q)
    (hk : V.mem k V.omegaTwo) (tk : V.sub t k) (cut : Cut V P' k J) :
    ∃ m, V.mem m J ∧ (∀ i w, i ≠ V.empty → V.atPair q i w → V.atPair m i w) ∧
      ∀ y, Refines (internalOrder (cut_order sys.iter.orderOn cut)) y m →
        Joins Ω (internalOrder (cut_order sys.iter.orderOn cut)) A₀ Rel Q' R' c y := by
  obtain ⟨op,h⟩ := anchor le old live
  obtain ⟨m,_,_,rows,joint⟩ := install w₀ sys s₀ m₀ op h ch
  obtain ⟨a,z⟩ := joint k J tk hk cut
  exact ⟨m,a,rows,fun _ v => restrict_join (z _ v)⟩

def OverCone (M : Presentation Ω) (sys : System V P' L' T' D' φ ψ) (cut : Cut V P' k J)
    (hk : V.mem k V.omegaTwo) (h C' f₀ Q' R' a d A U f b π v W j p t l c : V.obj) :=
  let N := Cross.graph (cut_order sys.iter.orderOn cut)
  ∃ q m q' K β μ R S D T σ ν x y f' u' y₀,
    Translation M N d A U f b π v W j K β μ R S D T σ ∧
    ChosenAt V φ P' L' T' D' M.carrier W f j d K p t q ∧
    (∀ i w, i ≠ V.empty → V.atPair q i w → V.atPair m i w) ∧
    Refines (internalOrder (cut_order sys.iter.orderOn cut)) q' m ∧
    Refines Ω y₀ c ∧
    BaseGraph N Q' R' f' ∧ Evaluator N h V.empty (V.succ V.one) V.empty u' ∧
    real V x ∧ real V y ∧
    ∀ {Z}, ∀ z : Generic Ω Z, y₀ ∈ Z →
      (extension M z).atPair (z.name f₀) (check M z x) (check M z y) ∧
      ∃ G, ∃ g : Generic (internalOrder sys.iter.orderOn) G,
        let z' := segment_generic sys.iter hk cut g
        let E := extension N z'
        m ∈ segment V G J ∧ q' ∈ segment V G J ∧
        RecordedAt N A S T σ q' l (Rows N z' M.carrier A W β) z' ∧
        FirstCut M N z' Z A W β a ∧
        Afterwards sys cut hk g M.carrier W f j a d K β p m ∧
        (∀ x y, real V x → real V y →
          ((extension M z).atPair (z.name f₀) (check M z x) (check M z y) ↔
            E.atPair (z'.name f') (check N z' x) (check N z' y))) ∧
        Admits N z' h ν ∧ (Admits N z' h σ → z'.name ν = z'.name σ) ∧
        ¬ (E.atPair (z'.name u') (z'.name ν) (check N z' x) ↔ V.atPair C' x y)

end IU13B1.Prior

import IU13BPairExchange

namespace IU13B1.PairedCuts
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

open IU13B1.Prior

open IU13B1.Gap


variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (ordr : OrderOn V P L) (other : OrderOn V P' L')
variable (src : Source (Cross.graph ordr) a d p τ H A U f b π s r v X Y Z₀ W t j l₀)

variable {α γ δ ι : V.obj}
variable (sys : System V P' L' T' D' φ ψ) (ct : Cut V P' t J)
variable (trn : Translation (Cross.graph ordr) (Cross.graph (cut_order sys.iter.orderOn ct)) d A U f b π v W j K β μ R S D T σ)
    (nx : Next (Cross.graph (cut_order sys.iter.orderOn ct)) A U W D t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
    (bk : ReadBack (Cross.graph ordr) ((Cross.graph (cut_order sys.iter.orderOn ct))).carrier W t j A₁ U₁ f₁ ι α γ δ)
    (z' : Generic (internalOrder ordr) Z)


variable {η : V.obj}


def Continues (ordr : OrderOn V P L) (other : OrderOn V P' L')
    (A W f j d K A₁ t f₁ ι α q : V.obj) :=
  ∀ i, V.mem i t → ∀ b, Bank13B2.Prefix V q i b →
  ∀ p, V.mem p P' → V.mem p A₁ → Rise.Fits V L' i b p →
    ∃ y, Adjustable other A₁ y t ∧ Bank13B2.Prefix V y i b ∧ Refines (internalOrder other) y p ∧
      ∀ Z, ∀ {G}, Generic (internalOrder other) G → q ∈ G →
        ∃ Y, Generic (internalOrder other) Y ∧ y ∈ Y ∧
          (∀ x, early V x i → (x ∈ Y ↔ x ∈ G)) ∧
          ∀ k, V.sub (V.app j k) i →
            JoinedAt ordr other A W f j d K A₁ t f₁ ι α q k Z G →
            JoinedAt ordr other A W f j d K A₁ t f₁ ι α y k Z Y

include sys ct in
theorem continued [Countable V.obj] (ht : V.mem t V.omegaTwo) (lim : NoLast V t)
    (rd : Rise.Ready V P' L' A₁) (coords : V.sub t A₁)
    (r : Adjustable (cut_order sys.iter.orderOn ct) A₁ q t) :
    Continues ordr (cut_order sys.iter.orderOn ct) A W f j d K A₁ t f₁ ι α q := by
  intro i l b pr p mp pa fit
  obtain ⟨y,u,v,w⟩ := r.2 _ l (coords _ l) _ pr _ mp pa fit
  have pro := cut_projection sys.iter (ord_mem V.laws.omegaTwo_spec.1.1 ht) ct
  exact ⟨y,flexible sys ct ht lim rd u,v,w,fun _ {_} g m =>
    exchange_later ordr _ pro (V.laws.omegaTwo_spec.1.1.1 _ ht _ l) pr v g m w.1⟩

end IU13B1.PairedCuts

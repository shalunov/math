import IU13BPairContinues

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


def LimitRule (ordr : OrderOn V P L) (other : OrderOn V P' L')
    (A W f j d K A₁ t f₁ ι α q : V.obj) :=
  ∀ {Z G}, Generic (internalOrder ordr) Z → Generic (internalOrder other) G → q ∈ G →
    ∀ i, V.mem i W → NoLast V (V.app j i) →
    (∀ k, V.mem k W → V.mem k i → ∃ v, V.mem v W ∧ V.mem k v ∧ V.mem v i ∧
      JoinedAt ordr other A W f j d K A₁ t f₁ ι α q v Z G) →
    JoinedAt ordr other A W f j d K A₁ t f₁ ι α q i Z G

include src trn nx bk in
theorem close_limits [Countable V.obj] (prof : ProfileAt ordr A W c a d)
    (entry : ReadsAll ordr A W η) (q : V.obj) :
    LimitRule ordr (cut_order sys.iter.orderOn ct) A W f j d K A₁ t f₁ ι α q := by
  have ht := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ src.spine.short
  obtain ⟨_,_,rr⟩ := short_reads sys ct A₁ ht
  have pro := cut_projection sys.iter (ord_mem V.laws.omegaTwo_spec.1.1 ht) ct
  intro Z G z g m i iw lim
  exact paired_limit ordr _ src trn prof.next prof.limit prof.small prof.proj bk
    nx.data.collapse z g pro m entry rr nx.data.closed nx.data.coords iw lim

end IU13B1.PairedCuts

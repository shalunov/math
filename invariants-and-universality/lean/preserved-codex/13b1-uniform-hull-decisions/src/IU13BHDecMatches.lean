import IU13BHDecSeparate

namespace IU13B1.HullDecisions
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

open IU13B1.PairedCuts
variable {B₁ D₀ g₁ h : V.obj}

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

include src trn nx bk z' in
theorem separate_matches [Countable V.obj] (prof : ProfileAt ordr A W c a d)
    (entry : ReadsAll ordr A W η)
    (unif : UniformAt (cut_order sys.iter.orderOn ct) A₁ t q)
    (mc : Reading.Master V ((Cross.graph (cut_order sys.iter.orderOn ct))).carrier ((Cross.graph (cut_order sys.iter.orderOn ct))).edges A₁ q)
    (wt : ∀ i, V.mem i t → Window (cut_order sys.iter.orderOn ct) A₁ q i)
    (tb : ContainsTests V J L' t A₁) (co : CompleteAt (Cross.graph (cut_order sys.iter.orderOn ct)) A₁ U₁ f₁)
    (sa : V.mem S A₁) (mp : V.mem p' J) (pa : V.mem p' A₁) (le : V.atPair L' q p')
    (cal : Calendar V J L' S W A A₁)
    (runs : Separate ordr (cut_order sys.iter.orderOn ct) A W f j d K A₁ t f₁ ι α q Z) :
    Matches (Cross.graph ordr) (Cross.graph (cut_order sys.iter.orderOn ct)) A S f₁ U₁ p' z' := by

  let o' := cut_order sys.iter.orderOn ct
  let N := Cross.graph o'
  have sp := src.spine
  have lim := spine_limit sp prof.small prof.limit prof.next src.position
  have top := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ sp.short
  have pr := cut_projection sys.iter (ord_mem V.laws.omegaTwo_spec.1.1 top) ct
  have l := separate_views ordr _ src trn prof.small bk nx.data.collapse z' pr ((N.valid _).mp mc.1) runs
  let F := Rows (Cross.graph ordr) z' N.carrier A₁ t γ
  have up (y) (ya : V.mem y A₁) (my : V.mem y J)
      (all : ∀ i, V.mem i t → ∀ x, Bank13B2.Prefix V y i x → x ∈ F) : y ∈ F :=
    (all_prefixes sys.iter ct nx sp z' ((N.valid _).mpr my) ya lim).mpr
      (fun _ w => all _ (sp.onto.1.2 _ w).1)
  have ef := separate_earlier sys ct nx sp z' l mc wt
  have hits : Reading.Hits V J L' A₁ F := by
    intro X xa dense
    obtain ⟨a,af,aa,ax,_⟩ :=
      one_witness _ l prof.small sp pr unif nx.data.closed nx.data.coords up xa dense
    exact ⟨a,af,aa,ax⟩
  have fil := back_filter sys ct nx sp z' lim tb ef hits
  exact matched sys ct nx sp bk z' lim tb co sa ((N.valid _).mpr mp) pa ef hits
    (separate_contains sys ct nx sp z' l pa mp le)
    (separate_trace ordr _ src trn prof.next prof.limit prof.small prof.proj _ fil z'
      (entry z') l pr unif nx.data.closed nx.data.coords up cal)

end IU13B1.HullDecisions

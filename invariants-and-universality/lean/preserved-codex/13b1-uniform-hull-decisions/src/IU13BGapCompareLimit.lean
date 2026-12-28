import IU13BGapCouple

namespace IU13B1.Gap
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


variable {P' L' T' D' Q' R' S' h' p' q' x' y' : V.obj}
variable (ordr : OrderOn V P L) (other : OrderOn V P' L')
variable (src : Source (Cross.graph ordr) a d p τ H A U f b π s r v X Y Z₀ W t j l₀)

variable {α γ δ ι : V.obj}
variable (sys : System V P' L' T' D' φ ψ) (ct : Cut V P' t J)
variable (trn : Translation (Cross.graph ordr) (Cross.graph (cut_order sys.iter.orderOn ct)) d A U f b π v W j K β μ R S D T σ)
    (nx : Next (Cross.graph (cut_order sys.iter.orderOn ct)) A U W D t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)
    (bk : ReadBack (Cross.graph ordr) ((Cross.graph (cut_order sys.iter.orderOn ct))).carrier W t j A₁ U₁ f₁ ι α γ δ)
    (z' : Generic (internalOrder ordr) Z)

include src trn nx bk z' in
theorem compare_limit [Countable V.obj] (prof : ProfileAt ordr A W c a d)
    (cz : c ∈ Z)
    (time : Timely V J L' A₁ q t)
    (mc : Reading.Master V ((Cross.graph (cut_order sys.iter.orderOn ct))).carrier ((Cross.graph (cut_order sys.iter.orderOn ct))).edges A₁ q)
    (wt : ∀ i, V.mem i t → Window (cut_order sys.iter.orderOn ct) A₁ q i)
    (tb : ContainsTests V J L' t A₁) (co : CompleteAt (Cross.graph (cut_order sys.iter.orderOn ct)) A₁ U₁ f₁)
    (sa : V.mem S A₁) (mp : V.mem p' J) (pa : V.mem p' A₁) (le : V.atPair L' q p')
    (cal : Calendar V J L' S W A A₁)
    (runs : Coherent ordr (cut_order sys.iter.orderOn ct) A W f j d K A₁ t f₁ ι α q Z G₀) :
    Matches (Cross.graph ordr) (Cross.graph (cut_order sys.iter.orderOn ct)) A S f₁ U₁ p' z' := by
  have top := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ src.spine.short
  have pr := cut_projection sys.iter (ord_mem V.laws.omegaTwo_spec.1.1 top) ct
  have l := cofinal ordr _ src trn prof.small bk nx.data.collapse z' pr
    ((((Cross.graph (cut_order sys.iter.orderOn ct))).valid _).mp mc.1) runs
  exact limit_matches ordr src sys ct trn nx bk z' prof cz time mc wt tb co sa mp pa le cal l

include src trn nx bk z' in
theorem initial_pair (prof : ProfileAt ordr A W c a d)
    (g : Generic (internalOrder (cut_order sys.iter.orderOn ct)) G)
    (qg : q ∈ G)
    (l : FirstCut (Cross.graph ordr) (Cross.graph (cut_order sys.iter.orderOn ct)) g Z A W β a)
    (r : FirstCut (Cross.graph (cut_order sys.iter.orderOn ct)) (Cross.graph ordr) z' G A₁ t γ V.empty) :
    JoinedAt ordr (cut_order sys.iter.orderOn ct) A W f j d K A₁ t f₁ ι α q (V.succ a) Z G := by
  have top := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ src.spine.short
  have pr := cut_projection sys.iter (ord_mem V.laws.omegaTwo_spec.1.1 top) ct
  have wa := (src.spine.coords _).mpr ⟨src.low,src.position,not_self⟩
  have w := active_next src.spine prof.small prof.limit prof.next src.position wa
  refine couple_here ordr _ src trn prof.small prof.proj bk nx.data.collapse z' g pr qg w
    (first_fit l) ?_
  rw [spine_next src.spine prof.small prof.limit prof.next src.position wa,src.spine.first]
  exact first_fit r

end IU13B1.Gap

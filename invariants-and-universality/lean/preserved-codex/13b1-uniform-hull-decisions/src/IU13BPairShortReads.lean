import IU13BPairUniversal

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


include sys ct in
theorem short_reads [Countable V.obj] (A₁ : V.obj) (ht : V.mem t V.omegaTwo) :
    ∃ η, Entries (Cross.graph (cut_order sys.iter.orderOn ct)) η ∧
      ReadsAll (cut_order sys.iter.orderOn ct) A₁ t η := by
  let N := Cross.graph (cut_order sys.iter.orderOn ct)
  obtain ⟨η,h⟩ := PairedCuts.entries N
  refine ⟨η,h,?_⟩
  intro G g
  ext p
  constructor
  · rintro ⟨pa,mp,e⟩
    have m := (N.valid _).mp mp
    refine ⟨pa,(Guard.cut_entries sys ht ct g m).mpr ?_⟩
    intro y hy
    obtain ⟨x,u,rfl⟩ := ((sys.iter.conditions _).mp ((ct _).mp m).1).1.1 _ hy
    have xt := ((ct _).mp m).2 x ⟨u,hy⟩
    exact (h g x u).mp ((pass_iff (checkInclusion N g)).mp e _ _ xt hy)
  rintro ⟨pa,pg⟩
  exact ⟨pa,(N.valid _).mpr (g.valid _ pg),(pass_iff (checkInclusion N g)).mpr
    (fun _ _ _ l => (h g _ _).mpr ⟨p,pg,l⟩)⟩

end IU13B1.PairedCuts

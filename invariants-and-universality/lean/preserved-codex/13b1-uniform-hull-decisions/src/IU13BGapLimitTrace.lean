import IU13BGapDeny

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
variable (trn : Translation (Cross.graph ordr) (Cross.graph other) d A U f b π v W j K β μ R S D T σ)

    (sh : ∀ x, V.mem x (Cross.graph ordr).carrier → V.mem x A → Hulls.Packet V A d x)
    (next : ClosedNext V A) (lim : NoLast V d) (top : V.mem d V.omegaTwo)
    (proj : Projections V P L)

variable (V₀ : Set V.obj) (flt : Reading.LocalFilter V (Cross.graph other).carrier (Cross.graph other).edges A₁ V₀)
variable (gi : Generic (internalOrder ordr) Z)
variable (pos : ∀ c ∈ V₀, V.mem c P')
variable (lx : ∀ c ∈ V₀, ∀ r ∈ V₀, ∃ x ∈ V₀, V.atPair L' x c ∧ V.atPair L' x r)
variable {η : V.obj}


def Calendar (V : ZFCModel.{0}) (P' L' S W A A₁ : V.obj) :=
  ∀ p, V.mem p A → ∃ I, V.mem I A₁ ∧ Decision V P' L' S W p I

include src trn proj top next lim gi flt in
theorem limit_trace [Countable V.obj]
    (faith : Rows (Cross.graph ordr) gi (Cross.graph ordr).carrier A W η = Reading.Trace V A Z)
    (hit : Visits (Cross.graph ordr) other A W β j t q A₁ Z V₀)
    (pr : Projections V P' L') (instant : Timely V P' L' A₁ q t)
    (cls : Reading.ClosedPrefixes V A₁) (all : V.sub t A₁)
    (up : ∀ p, V.mem p A₁ → V.mem p P' →
      (∀ i, V.mem i t → ∀ x, Bank13B2.Prefix V p i x → x ∈ V₀) → p ∈ V₀)
    (cal : Calendar V P' L' S W A A₁) :
    Pull V A S V₀ = Reading.Trace V A Z := by
  let N := Cross.graph other
  have pos₀ : ∀ c ∈ V₀, V.mem c P' :=
    fun _ y => (N.valid _).mp (flt.inside _ y).2
  have dir : ∀ c ∈ V₀, ∀ r ∈ V₀, ∃ x ∈ V₀, V.atPair L' x c ∧ V.atPair L' x r := by
    intro c m r n
    obtain ⟨x,y,e,r'⟩ := flt.directed _ m _ n
    exact ⟨x,y,((N.edge _ _).mp e).2.2,((N.edge _ _).mp r').2.2⟩
  ext x
  by_cases xa : V.mem x A
  · by_cases xp : V.mem x (Cross.graph ordr).carrier
    · obtain ⟨B,ba,sel⟩ := cal x xa
      have dense₀ := decision_dense ordr other src trn next lim top proj xp xa sel
      obtain ⟨c,m,cb,l⟩ := simultaneous other hit src.spine pr instant cls all up ba dense₀
      rcases ((sel _).mp cb).2 with h|⟨h,i,y,iw,e,k⟩
      · have hh := affirmative ordr other src trn next lim top proj gi faith xp xa h l
        exact ⟨fun _ => ⟨xa,hh⟩,fun _ => ⟨xa,c,m,h⟩⟩
      obtain ⟨Y,g,u,w⟩ := l _ iw
      exact iff_of_false (excludes ordr other trn V₀ pos₀ dir xa m h)
        (fun z => negative ordr other src trn top proj gi xp xa iw e k g u w z.2)
    exact iff_of_false (fun z => xp (allows ordr other src trn V₀ flt z))
      (fun z => xp (((Cross.graph ordr).valid _).mpr (gi.valid _ z.2)))
  exact iff_of_false (fun z => xa z.1) (fun z => xa z.1)

end IU13B1.Gap

import IU13BHDecWitness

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
variable (trn : Translation (Cross.graph ordr) (Cross.graph other) d A U f b π v W j K β μ R S D T σ)

    (sh : ∀ x, V.mem x (Cross.graph ordr).carrier → V.mem x A → Hulls.Packet V A d x)
    (next : ClosedNext V A) (lim : NoLast V d) (top : V.mem d V.omegaTwo)
    (proj : Projections V P L)

variable (V₀ : Set V.obj) (flt : Reading.LocalFilter V (Cross.graph other).carrier (Cross.graph other).edges A₁ V₀)
variable (gi : Generic (internalOrder ordr) Z)
variable (pos : ∀ c ∈ V₀, V.mem c P')
variable (lx : ∀ c ∈ V₀, ∀ r ∈ V₀, ∃ x ∈ V₀, V.atPair L' x c ∧ V.atPair L' x r)
variable {η : V.obj}


include src trn proj top next lim gi flt in
theorem separate_trace [Countable V.obj]
    (faith : Rows (Cross.graph ordr) gi (Cross.graph ordr).carrier A W η = Reading.Trace V A Z)
    (hit : ShortViews (Cross.graph ordr) other A W β j q A₁ Z V₀)
    (pr : Projections V P' L') (instant : UniformAt other A₁ t q)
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
      obtain ⟨c,m,_,cb,l⟩ := one_witness other hit top src.spine pr instant cls all up ba dense₀
      rcases ((sel _).mp cb).2 with h|⟨h,i,y,iw,e,k⟩
      · have hh := affirmative ordr other src trn next lim top proj gi faith xp xa h l
        exact ⟨fun _ => ⟨xa,hh⟩,fun _ => ⟨xa,c,m,h⟩⟩
      obtain ⟨Y,g,u,w⟩ := l _ iw
      exact iff_of_false (excludes ordr other trn V₀ pos₀ dir xa m h)
        (fun z => negative ordr other src trn top proj gi xp xa iw e k g u w z.2)
    exact iff_of_false (fun z => xp (allows ordr other src trn V₀ flt z))
      (fun z => xp (((Cross.graph ordr).valid _).mpr (gi.valid _ z.2)))
  exact iff_of_false (fun z => xa z.1) (fun z => xa z.1)


variable {α γ δ ι η ρ' : V.obj}

variable (sys : System V P L T D φ ψ) (ct : Cut V P t J)
    (nx : Next (Cross.graph (cut_order sys.iter.orderOn ct)) A U W D₁ t σ H₁ A₁ U₁ f₁ b₁ π₁ s₁ r₁ v₁ X₁ Y₁ Z₁ l₁)

    (sp : Spine V A a d W t j)
variable (z' : Generic Ω Z)

variable (ap : ShortViews M (cut_order sys.iter.orderOn ct) A W β j q A₁ Z (Rows M z' (Cross.graph (cut_order sys.iter.orderOn ct)).carrier A₁ t γ))

include nx sp ap in
theorem separate_earlier
    (mc : Reading.Master V (Cross.graph (cut_order sys.iter.orderOn ct)).carrier (Cross.graph (cut_order sys.iter.orderOn ct)).edges A₁ q)
    (wt : ∀ i, V.mem i t → Window (cut_order sys.iter.orderOn ct) A₁ q i) :
    EarlierFilters V J L t A₁ (Rows M z' (Cross.graph (cut_order sys.iter.orderOn ct)).carrier A₁ t γ) := by
  intro k kt Q ck
  obtain ⟨i,iw,rfl⟩ := sp.onto.2 _ kt
  obtain ⟨G,g,m,a,_⟩ := ap _ iw
  refine local_view sys ct nx sp z' g mc wt m kt ?_ ck
  intro p e
  constructor
  · intro h
    exact ⟨h.1,(a _ h.1 (((Cross.graph (cut_order sys.iter.orderOn ct)).valid _).mp h.2.1) e).mp h⟩
  rintro ⟨pa,pg⟩
  exact (a _ pa (g.valid _ pg) e).mpr pg

include nx sp ap in
theorem separate_contains (pa : V.mem p A₁) (mp : V.mem p J)
    (le : V.atPair L q p) :
    ∀ i, V.mem i W → ∀ x, Bank13B2.Prefix V p (V.app j i) x → x ∈ (Rows M z' (Cross.graph (cut_order sys.iter.orderOn ct)).carrier A₁ t γ) := by
  have top := V.laws.omegaTwo_spec.1.1.1 _ V.laws.omegaTwo_spec.2.1 _ sp.short
  have o := ord_mem V.laws.omegaTwo_spec.1.1 top
  have sub := V.laws.omegaTwo_spec.1.1.1 _ top
  have pr := cut_projection sys.iter o ct
  intro i iw x e
  have kt := (sp.onto.1.2 _ iw).1
  obtain ⟨G,g,m,a,_⟩ := ap _ iw
  have pg := g.weaker _ m _ ⟨g.valid _ m,mp,le⟩
  have r := pr.restrict _ (sub _ kt) _ _ mp e
  exact (a _ (nx.data.closed _ _ _ pa (nx.data.coords _ kt) e) r.1 (prefix_early e)).mpr
    (g.weaker _ pg _ ⟨mp,r.1,r.2.1⟩)


end IU13B1.HullDecisions

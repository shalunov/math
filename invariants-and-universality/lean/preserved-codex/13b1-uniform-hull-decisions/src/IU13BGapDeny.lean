import IU13BGapAffirm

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


include src trn proj top gi in
theorem negative (hp : V.mem p₀ (Cross.graph ordr).carrier) (pa : V.mem p₀ A)
    (iw : V.mem i W) (e : Bank13B2.Prefix V p₀ i x) (no : Denies V P' L' S x c)
    (g : Generic (internalOrder other) G) (cg : c ∈ G)
    (fit : Fit (Cross.graph ordr) (Cross.graph other) g A W β i Z) :
    p₀ ∉ Z := by
  intro h
  have ⟨xp,xa⟩ := long_closed ordr src top proj hp pa iw e
  have im := V.laws.omegaTwo_spec.1.1.1 _ top _ ((src.spine.coords _).mp iw).2.1
  have rest := proj.restrict _ im _ _ (gi.valid _ h) e
  have xz := gi.weaker _ h _ ⟨gi.valid _ h,rest.1,rest.2.1⟩
  have r := (fit _ xp xa (prefix_early e)).mpr xz
  rw [←Causal.rows src trn g] at r
  refine excludes ordr other trn G g.valid ?_ xa cg no r
  intro u ug v' vg
  obtain ⟨y,yg,uy,vy⟩ := g.directed _ ug _ vg
  exact ⟨y,yg,uy.2.2,vy.2.2⟩

include src trn flt in
theorem allows [Countable V.obj] (h : p₀ ∈ Pull V A S V₀) :
    V.mem p₀ (Cross.graph ordr).carrier := by
  obtain ⟨pa,x,r,y⟩ := h
  have xp := ((Cross.graph other).valid _).mp (flt.inside _ r).2
  obtain ⟨Y,g,m⟩ := IU11121.Forcing.generate (internalOrder other) (p := x) xp
  have z : p₀ ∈ Pull V A S Y := ⟨pa,x,m,y⟩
  rw [Causal.rows src trn g] at z
  exact z.2.1

end IU13B1.Gap

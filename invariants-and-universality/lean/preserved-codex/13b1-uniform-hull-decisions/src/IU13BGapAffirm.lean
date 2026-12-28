import IU13BGapVisits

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

include trn pos lx in
theorem excludes (pa : V.mem p₀ A) (m : c ∈ V₀)
    (no : Denies V P' L' S p₀ c) :
    p₀ ∉ Pull V A S V₀ := by
  rintro ⟨_,r,u,sr⟩
  obtain ⟨x,y,r₀,r₁⟩ := lx _ m _ u
  let N := Cross.graph other
  exact no x (pos _ y) r₀ (trn.realName.cones.lower (graph_order N) pa
    ((N.valid _).mpr (pos _ u)) ((N.valid _).mpr (pos _ y))
    ((N.edge _ _).mpr ⟨pos _ y,pos _ u,r₁⟩) sr)

include src trn proj top next lim gi in
theorem affirmative (faith : Rows (Cross.graph ordr) gi (Cross.graph ordr).carrier A W η = Reading.Trace V A Z)
    (hp : V.mem p₀ (Cross.graph ordr).carrier) (pa : V.mem p₀ A) (yes : V.atPair S p₀ c)
    (ok : ∀ i, V.mem i W → ∃ Y, ∃ g : Generic (internalOrder other) Y,
      c ∈ Y ∧ Fit (Cross.graph ordr) (Cross.graph other) g A W β i Z) :
    p₀ ∈ Z := by
  have h : p₀ ∈ Rows (Cross.graph ordr) gi (Cross.graph ordr).carrier A W η := by
    apply (by_segments ordr ordr src next lim top proj gi hp pa).mpr
    intro i iw x e
    obtain ⟨Y,g,cg,fit⟩ := ok _ iw
    have r : p₀ ∈ Pull V A S Y := ⟨pa,c,cg,yes⟩
    rw [Causal.rows src trn g] at r
    have ⟨xp,xa⟩ := long_closed ordr src top proj hp pa iw e
    rw [faith]
    exact ⟨xa,(fit _ xp xa (prefix_early e)).mp
      ((by_segments ordr other src next lim top proj g hp pa).mp r _ iw _ e)⟩
  rw [faith] at h
  exact h.2

end IU13B1.Gap

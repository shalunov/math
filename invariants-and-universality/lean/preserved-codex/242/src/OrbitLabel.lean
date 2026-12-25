import PowerDefs
import IUBorelCategoryStock
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.Algebra.MulAction

/-! §2.4.2, L965–972. The essential closed image of an actual orbit map on V.
Residual statements restricted to open V are written as implications on the
ambient group. No continuity of the Borel homomorphism is required. -/
namespace InvariantsUniversality.ThirdOrbit
open Set Filter Topology TopologicalSpace MeasureTheory BorelCategory
universe u v w
variable {T : Type u} {G : Type v} {Y : Type w}
  [TopologicalSpace G] [TopologicalSpace Y]

/-- Every neighborhood has nonmeager inverse image inside V. -/
def label (V : Set G) (p : G → Y) : Set Y :=
  {y | ∀ U ∈ 𝓝 y, ¬ IsMeagre (p ⁻¹' U ∩ V)}

variable {V : Set G} {p : G → Y}

theorem label_closed (V : Set G) (p : G → Y) : IsClosed (label V p) := by
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  change ¬ ∀ U ∈ 𝓝 y, ¬ IsMeagre (p ⁻¹' U ∩ V) at hy
  push Not at hy
  obtain ⟨U,hU,m⟩ := hy
  obtain ⟨W,sub,oW,hw⟩ := mem_nhds_iff.mp hU
  exact mem_of_superset (oW.mem_nhds hw) fun _ hz h => h U
    (mem_of_superset (oW.mem_nhds hz) sub) m

variable [SecondCountableTopology Y]

theorem label_residual (V : Set G) (p : G → Y) :
    ∀ᶠ g in residual G, g ∈ V → p g ∈ label V p := by
  obtain ⟨U,b⟩ := exists_seq_basis Y
  have avoid : ∀ᶠ g in residual G, ∀ n, IsMeagre (p ⁻¹' U n ∩ V) →
      g ∉ p ⁻¹' U n ∩ V := by
    apply eventually_countable_forall.mpr
    intro n
    by_cases h : IsMeagre (p ⁻¹' U n ∩ V)
    · exact (show ∀ᶠ g in residual G, g ∉ p ⁻¹' U n ∩ V from h).mono fun _ hg _ => hg
    · exact Eventually.of_forall fun _ hh => (h hh).elim
  filter_upwards [avoid] with g hg hV W hw hm
  obtain ⟨O,sub,oO,hO⟩ := mem_nhds_iff.mp hw
  obtain ⟨_,⟨n,rfl⟩,hn,ns⟩ := b.exists_subset_of_mem_open hO oO
  apply hg n _ ⟨hn,hV⟩
  apply IsMeagre.mono _ hm
  intro g hg
  exact ⟨sub (ns hg.1),hg.2⟩

theorem label_hit {U : Set Y} (oU : IsOpen U) :
    (label V p ∩ U).Nonempty ↔ ¬ IsMeagre (p ⁻¹' U ∩ V) := by
  constructor
  · rintro ⟨y,hy,hu⟩
    exact hy U (oU.mem_nhds hu)
  · intro h
    by_contra he
    apply h
    dsimp [IsMeagre]
    filter_upwards [label_residual V p] with g hg
    exact fun hv => he ⟨p g,hg hv.2,hv.1⟩

theorem label_nonempty [BaireSpace G] (oV : IsOpen V) (ne : V.Nonempty) (p : G → Y) :
    (label V p).Nonempty := by
  simpa using (label_hit (V := V) (p := p) isOpen_univ).mpr
    (by simpa using not_isMeagre_of_isOpen oV ne)

/-- The hit test uses exactly the nonmeager-section quantifier on the group. -/
theorem label_hits_borel [PolishSpace G] [MeasurableSpace G] [BorelSpace G]
    [TopologicalSpace T] [PolishSpace T] [MeasurableSpace T] [BorelSpace T]
    [MeasurableSpace Y] [BorelSpace Y] {F : T → G → Y}
    (m : Measurable (Function.uncurry F)) (oV : IsOpen V) (U : Set Y) (oU : IsOpen U) :
    MeasurableSet {x | (label V (F x) ∩ U).Nonempty} := by
  simp only [label_hit oU]
  exact measurableSet_largeParameters (oU.measurableSet.preimage m) oV

/-- A Gδ component that contains the trace residually on V is residual in the
label. Both the trace and the cylinder are allowed to vary. -/
theorem label_piece {D : Set Y} (gd : IsGδ D)
    (h : ∀ᶠ g in residual G, g ∈ V → p g ∈ D) :
    ∀ᶠ y : ↥(label V p) in residual _, y.val ∈ D := by
  apply residual_of_dense_Gδ (gd.preimage continuous_subtype_val)
  intro y
  apply closure_subtype.mpr
  apply mem_closure_iff.mpr
  intro U oU hy
  by_contra hem
  apply y.property U (oU.mem_nhds hy)
  dsimp [IsMeagre]
  filter_upwards [h, label_residual V p] with g hg hc
  intro hv
  exact hem ⟨p g,hv.1,⟨⟨p g,hc hv.2⟩,hg hv.2,rfl⟩⟩

omit [SecondCountableTopology Y] in
theorem label_translate (e : G ≃ₜ G) (stable : ∀ g, e g ∈ V ↔ g ∈ V) (p : G → Y) :
    label V (p ∘ e) = label V p := by
  ext y
  constructor
  · intro h U hu hm
    apply h U hu
    apply IsMeagre.mono _ (hm.preimage_of_isOpenMap e.continuous e.isOpenMap)
    intro g hg
    exact ⟨hg.1,(stable g).mpr hg.2⟩
  · intro h U hu hm
    apply h U hu
    apply (hm.preimage_of_isOpenMap e.symm.continuous e.symm.isOpenMap).mono
    intro g hg
    refine ⟨?_,(stable (e.symm g)).mp ?_⟩
    · simpa only [mem_preimage, Function.comp_apply, e.apply_symm_apply] using hg.1
    · simpa only [e.apply_symm_apply] using hg.2

end InvariantsUniversality.ThirdOrbit

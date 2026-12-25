module
public import IU1183CollapseSpace
public import IU1183SmallHomotopy
import Mathlib.Topology.UrysohnsLemma
@[expose] public section
noncomputable section
open Set Function Filter Topology TopologicalSpace Metric
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183.Collapse
set_option maxHeartbeats 1200000
universe u v
variable {Y : Type u} [MetricSpace Y] {E : Type v} [NormedAddCommGroup E] {K : Set Y}

/-- Cut an avoiding map off outside a prescribed neighborhood. The control
on the path ensures that the transition region contributes no limit point
in K, even when the base is noncompact. -/
theorem local_avoid (hx : MetricExtensor.{u} Y) (hk : StrongZ K)
    (U : Set Y) (hU : IsOpen U) (hku : K ⊆ U)
    (D : Set (Y × Y)) (hD : ∀ y, D ∈ 𝓝 (y,y)) :
    ∃ b : Y → Y, Continuous b ∧ (∀ y, (y,b y) ∈ D) ∧
      (∀ y, y ∉ U → b y = y) ∧ Disjoint (closure (range b)) K := by
  obtain ⟨V,hV,hkv,hvu⟩ := normal_exists_closure_subset hk.1 hU hku
  obtain ⟨O,hO,hko,hov⟩ := normal_exists_closure_subset hk.1 hV hkv
  obtain ⟨t,ht0,ht1,ht⟩ := exists_continuous_zero_one_of_isClosed hU.isClosed_compl
    isClosed_closure (disjoint_left.mpr fun _ h h' => h (hvu h'))
  let c : Y → unitInterval := fun y => ⟨t y, ht y⟩
  have cc : Continuous c := t.continuous.subtype_mk _
  let B := (V ×ˢ (univ : Set Y)) ∪ (univ ×ˢ (closure O)ᶜ)
  have hB : IsOpen B := (hV.prod isOpen_univ).union (isOpen_univ.prod isClosed_closure.isOpen_compl)
  let W := {T : Set Y | IsOpen T ∧ T ×ˢ T ⊆ D ∩ B}
  have hw : ⋃₀ W = univ := by
    apply eq_univ_of_forall
    intro y
    have hy : (y,y) ∈ B := by
      by_cases hy : y ∈ closure O
      · exact Or.inl ⟨hov hy,mem_univ _⟩
      exact Or.inr ⟨mem_univ _,hy⟩
    obtain ⟨T,hT,hy',hsub⟩ := exists_nhds_square (inter_mem (hD y) (hB.mem_nhds hy))
    exact mem_sUnion.mpr ⟨T,⟨hT,hsub⟩,hy'⟩
  obtain ⟨L,hL,e0,e1,R,hR,hsmall⟩ := small_homotopy hx W (fun _ ht => ht.1) hw
  obtain ⟨a,ha,hnear,havoid⟩ := hk.2 R hR
  let b := fun y => L ((y,a y),c y)
  have hb : Continuous b := hL.comp ((continuous_id.prodMk ha).prodMk cc)
  have bd (y : Y) : (y,b y) ∈ D ∩ B := by
    obtain ⟨T,hT,f⟩ := hsmall _ (hnear y)
    have h := f 0
    rw [e0] at h
    exact hT.2 ⟨h,f _⟩
  refine ⟨b,hb,fun y => (bd y).1,?_,?_⟩
  · intro y hy
    have h : c y = 0 := Subtype.ext (ht0 hy)
    rw [show b y = L ((y,a y),c y) from rfl,h,e0]
  have hs : range b ⊆ closure (range a) ∪ Oᶜ := by
    rintro _ ⟨y,rfl⟩
    rcases (bd y).2 with h | h
    · have h1 : c y = 1 := Subtype.ext (ht1 (subset_closure h.1))
      left
      rw [show b y = L ((y,a y),c y) from rfl,h1,e1]
      exact subset_closure (mem_range_self y)
    exact Or.inr (fun h' => h.2 (subset_closure h'))
  have hc := closure_minimal hs (isClosed_closure.union hO.isClosed_compl)
  exact disjoint_left.mpr fun _ h hk' => (hc h).elim
    (fun h' => disjoint_left.mp havoid h' hk') (fun h' => h' (hko hk'))

/-- The zero-height copy of the base. -/
def base (K : Set Y) (E : Type v) [NormedAddCommGroup E] (y : Y) : Space K E :=
  ⟨(y,⟨(0,0),⟨le_rfl,zero_le_one⟩,Or.inr rfl⟩),radius_nonneg K y⟩

theorem continuous_base (K : Set Y) (E : Type v) [NormedAddCommGroup E] :
    Continuous (base K E) :=
  (continuous_id.prodMk continuous_const).subtype_mk _

theorem pr_base (K : Set Y) (E : Type v) [NormedAddCommGroup E] (y : Y) :
    pr (base K E y) = y := rfl

variable [NormedSpace ℝ E]

/-- Strong Z for the retained copy. Shrink the cone coordinate continuously
to zero before changing the base, and leave every other fibre unchanged
outside a neighborhood selected from the requested control. -/
theorem retained (hx : MetricExtensor.{u} Y) (hk : StrongZ K) :
    StrongZ (pr (K := K) (E := E) ⁻¹' K) := by
  refine ⟨hk.1.preimage continuous_pr, fun R hR => ?_⟩
  let T := {p : Y × Y | ∀ z w : Space K E, pr z = p.1 → pr w = p.2 → (z,w) ∈ R}
  let W := {y : Y | (y,y) ∈ interior T}
  have hW : IsOpen W := isOpen_interior.preimage (continuous_id.prodMk continuous_id)
  have hkw : K ⊆ W := by
    intro y hy
    obtain ⟨V,hV,hv,sub⟩ := exists_nhds_square (hR (base K E y))
    obtain ⟨U,hu,hs⟩ := over (base K E y) hy V (hV.mem_nhds hv)
    apply mem_interior_iff_mem_nhds.mpr
    refine Filter.mem_of_superset (prod_mem_nhds hu hu) ?_
    intro p hp z w hz hw
    exact sub ⟨hs (show pr z ∈ U by rw [hz]; exact hp.1),
      hs (show pr w ∈ U by rw [hw]; exact hp.2)⟩
  obtain ⟨U,hU,hku,huw⟩ := normal_exists_closure_subset hk.1 hW hkw
  let D := T ∪ ((closure U)ᶜ ×ˢ univ)
  have hD (y : Y) : D ∈ 𝓝 (y,y) := by
    by_cases hy : y ∈ closure U
    · exact Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp (huw hy)) subset_union_left
    exact Filter.mem_of_superset ((isClosed_closure.isOpen_compl.prod isOpen_univ).mem_nhds
      (show (y,y) ∈ (closure U)ᶜ ×ˢ univ from ⟨hy,mem_univ _⟩)) subset_union_right
  obtain ⟨b,hb,hnear,hfix,hmiss⟩ := local_avoid hx hk U hU hku D hD
  obtain ⟨c,hzero,hone,hc⟩ := exists_continuous_zero_one_of_isClosed
    isClosed_closure hW.isClosed_compl (disjoint_left.mpr fun _ h h' => h' (huw h))
  have le (z : Space K E) : c (pr z) * z.val.2.val.1 ≤ radius K (b (pr z)) := by
    by_cases h : pr z ∈ closure U
    · rw [show c (pr z) = 0 from hzero h,zero_mul]
      exact radius_nonneg _ _
    rw [hfix _ (fun h' => h (subset_closure h'))]
    exact (mul_le_of_le_one_left z.val.2.2.1.1 (hc _).2).trans z.2
  let f (z : Space K E) : Space K E :=
    ⟨(b (pr z),scale z.val.2 (c (pr z)) (hc _).1 ((le z).trans (min_le_left _ _))),le z⟩
  refine ⟨f,?_,?_,?_⟩
  · apply IsEmbedding.subtypeVal.continuous_iff.mpr
    refine (hb.comp continuous_pr).prodMk ?_
    apply IsEmbedding.subtypeVal.continuous_iff.mpr
    exact (c.continuous.comp continuous_pr).smul
      (continuous_subtype_val.comp continuous_subtype_val.snd)
  · intro z
    by_cases h : pr z ∈ closure U
    · exact ((hnear _).resolve_right (fun h' => h'.1 h)) z (f z) rfl rfl
    have hf : b (pr z) = pr z := hfix _ (fun h' => h (subset_closure h'))
    by_cases hw : pr z ∈ W
    · have ht : (pr z,pr z) ∈ T := interior_subset hw
      exact ht z (f z) rfl hf
    have eq : f z = z := by
      refine Subtype.ext (Prod.ext hf (Subtype.ext ?_))
      change c (pr z) • z.val.2.val = z.val.2.val
      rw [show c (pr z) = 1 from hone hw,one_smul]
    rw [eq]
    exact mem_of_mem_nhds (hR z)
  · have sub : range f ⊆ pr ⁻¹' closure (range b) := by
      rintro _ ⟨z,rfl⟩
      exact subset_closure (mem_range_self (pr z))
    have hc' := closure_minimal sub (isClosed_closure.preimage continuous_pr)
    exact disjoint_left.mpr fun _ h h' => disjoint_left.mp hmiss (hc' h) h'

#print axioms local_avoid
#print axioms continuous_base
#print axioms pr_base
#print axioms retained
end InvariantsAndUniversality.MeasureGeometry.Atomless1183.Collapse

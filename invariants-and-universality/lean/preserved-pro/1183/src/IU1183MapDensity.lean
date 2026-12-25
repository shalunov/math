module
public import IU1183MetricDensity
@[expose] public section
open MeasureTheory Set Function Filter Topology
open scoped Cardinal ENNReal symmDiff Classical
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open EventMeasureAlgebra

universe u v
variable {X : Type u} [MeasurableSpace X] {μ : Measure X} {J : Type v}

def LabelFn.constant (X : Type u) [MeasurableSpace X] (j : J) : LabelFn X J where
  val _ := j
  countable := (countable_singleton j).mono (by rintro _ ⟨_,rfl⟩; exact mem_singleton _)
  fiber k := by by_cases h : j = k <;> simp [h]

/-- Set one label on an event and retain the previous labels off that event. -/
def LabelFn.write (g : LabelFn X J) (s : Set X) (ms : MeasurableSet s) (j : J) :
    LabelFn X J where
  val x := if x ∈ s then j else g.val x
  countable := by
    apply (g.countable.insert j).mono
    rintro _ ⟨x,rfl⟩
    change (if x ∈ s then j else g.val x) ∈ insert j (range g.val)
    split
    · exact mem_insert _ _
    · exact mem_insert_of_mem _ (mem_range_self _)
  fiber k := by
    have h : {x | (if x ∈ s then j else g.val x) = k} =
        (s ∩ { _x : X | j = k}) ∪ (sᶜ ∩ {x | g.val x = k}) := by
      ext x
      by_cases hx : x ∈ s <;> simp [hx]
    rw [h]
    exact (ms.inter ((LabelFn.constant X j).fiber k)).union (ms.compl.inter (g.fiber k))

/-- A finite list of tests from D and labels. Earlier entries have priority. -/
def labelCode (D : Set (EventMeasureAlgebra μ)) (j₀ : J) (l : List (J × D)) :
    LabelFn X J :=
  l.foldr (fun p g => g.write p.2.val.rep p.2.val.rep_measurable p.1) (.constant X j₀)

variable [IsFiniteMeasure μ]

/-- On any finite set of requested labels, approximate the corresponding
fibers by elements of D, paying for each symmetric difference only once. -/
theorem labelCode_approx {D : Set (EventMeasureAlgebra μ)} (hD : Dense D) (j₀ : J)
    (f : LabelFn X J) (t : Finset J) (ε : ℝ) (hε : 0 < ε) :
    ∃ l : List (J × D), μ.real {x | f.val x ∈ t ∧ f.val x ≠ (labelCode D j₀ l).val x} < ε := by
  induction t using Finset.induction_on generalizing ε with
  | empty => exact ⟨[],by simpa using hε⟩
  | @insert j t _ ih =>
    obtain ⟨l,hl⟩ := ih _ (half_pos hε)
    obtain ⟨a,ha,ha'⟩ :=
      Metric.mem_closure_iff.mp (hD (ofSet μ (f.fiber j))) _ (half_pos hε)
    let b : D := ⟨a,ha⟩
    let L := (j,b) :: l
    have eq (x : X) : (labelCode D j₀ L).val x =
        if x ∈ a.rep then j else (labelCode D j₀ l).val x := rfl
    have hdiff : μ.real ({x | f.val x = j} ∆ a.rep) < ε / 2 := by
      rw [← event_dist_ofSet μ (f.fiber j) a.rep_measurable, event_ofRep]
      exact ha'
    refine ⟨L,?_⟩
    refine lt_of_le_of_lt ((measureReal_mono ?_ (measure_ne_top μ _)).trans
      (measureReal_union_le _ _)) ((add_lt_add hdiff hl).trans_eq (add_halves ε))
    rintro x ⟨hx,hne⟩
    rw [eq] at hne
    by_cases he : x ∈ a.rep
    · rw [ite_eq_left he] at hne
      exact Or.inl (mem_symmDiff.mpr (Or.inr ⟨he,hne⟩))
    rw [ite_eq_right he] at hne
    rcases Finset.mem_insert.mp hx with hj|ht
    · exact Or.inl (mem_symmDiff.mpr (Or.inl ⟨hj,he⟩))
    · exact Or.inr ⟨ht,hne⟩

/-- Countable range is used here, without imposing countability on J. -/
theorem labelCode_dense {D : Set (EventMeasureAlgebra μ)} (hD : Dense D) (j₀ : J) :
    DenseRange (fun l : List (J × D) => mkLabel μ (labelCode D j₀ l)) := by
  intro a
  obtain ⟨f,rfl⟩ := mkLabel_surj μ J a
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  let : Countable (range f.val) := f.countable.to_subtype
  let U (t : Finset (range f.val)) := ⋃ i ∈ t, {x | f.val x = i.1}
  have hm : Monotone U := fun _ _ h => iUnion₂_mono' fun j hj => ⟨j,h hj,Subset.rfl⟩
  have hcover : (⋃ t, U t) = univ := by
    apply eq_univ_of_forall
    intro x
    let i : range f.val := ⟨f.val x,mem_range_self _⟩
    exact mem_iUnion.mpr ⟨{i},mem_iUnion₂.mpr ⟨i,Finset.mem_singleton_self i,rfl⟩⟩
  have htend : Tendsto (fun t => μ.real (U t)) atTop (𝓝 (μ.real univ)) := by
    have h := tendsto_measure_iUnion_atTop (μ := μ) hm
    rw [hcover] at h
    exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h
  obtain ⟨t,ht⟩ := (htend.eventually (lt_mem_nhds (sub_lt_self _ (half_pos hε)))).exists
  have htail : μ.real (U t)ᶜ < ε / 2 := by
    have mU : MeasurableSet (U t) := t.measurableSet_biUnion (fun i _ => f.fiber i.1)
    rw [measureReal_compl mU]
    exact sub_lt_comm.mp ht
  obtain ⟨l,hl⟩ := labelCode_approx hD j₀ f (t.image Subtype.val) _ (half_pos hε)
  refine ⟨_,mem_range_self l,?_⟩
  rw [dist_mkLabel]
  refine lt_of_le_of_lt ((measureReal_mono ?_ (measure_ne_top μ _)).trans
    (measureReal_union_le _ _)) ((add_lt_add htail hl).trans_eq (add_halves ε))
  intro x hx
  by_cases he : x ∈ U t
  · obtain ⟨i,hi,hi'⟩ := mem_iUnion₂.mp he
    exact Or.inr ⟨Finset.mem_image.mpr ⟨i,hi,Eq.symm hi'⟩,hx⟩
  · exact Or.inl he

/-- The fiber of any fixed label is a continuous image onto the whole
event algebra as soon as there is a second label. -/
theorem labelFiber_onto (μ : Measure X) [IsFiniteMeasure μ] (j k : J) (hjk : j ≠ k) :
    ∃ F : MapSpace μ J → EventMeasureAlgebra μ, Continuous F ∧ Surjective F := by
  let F : MapSpace μ J → EventMeasureAlgebra μ :=
    Quotient.lift (s := labelSetoid μ J) (fun f => ofSet μ (f.fiber j)) (by
      intro f g h
      apply (ofSet_eq_iff μ _ _).mpr
      change f.val =ᵐ[μ] g.val at h
      filter_upwards [h] with x hx
      exact congrArg (· = j) hx)
  have he (f : LabelFn X J) : F (mkLabel μ f) = ofSet μ (f.fiber j) := rfl
  refine ⟨F,?_,?_⟩
  · apply LipschitzWith.continuous (K := 1)
    rw [lipschitzWith_iff_dist_le_mul]
    intro a b
    obtain ⟨f,rfl⟩ := mkLabel_surj μ J a
    obtain ⟨g,rfl⟩ := mkLabel_surj μ J b
    rw [he,he,event_dist_ofSet,NNReal.coe_one,one_mul,dist_mkLabel]
    refine measureReal_mono ?_ (measure_ne_top μ _)
    intro x hx
    rcases mem_symmDiff.mp hx with ⟨h,h'⟩|⟨h,h'⟩
    · exact fun e => h' (Eq.trans (Eq.symm e) h)
    · exact fun e => h' (Eq.trans e h)
  · intro a
    obtain ⟨s,ms,rfl⟩ := event_ofSet_exists a
    let f := (LabelFn.constant X k).write s ms j
    refine ⟨mkLabel μ f,?_⟩
    rw [he]
    apply (ofSet_eq_iff μ _ _).mpr
    refine Eventually.of_forall (fun x => propext ?_)
    change (if x ∈ s then j else k) = j ↔ x ∈ s
    by_cases h : x ∈ s <;> simp [h,hjk.symm]

/-- The density in the discrete-target instance of Niemiec's Theorem 4.4.
The two cardinal lifts express the maximum in the universe of the map space. -/
theorem mapSpace_density (ha : Splittable μ) (hp : 0 < μ univ) (J : Type v)
    [Nontrivial J] : metricDensity (MapSpace μ J) =
      max (Cardinal.lift.{u} #J) (Cardinal.lift.{v} (metricDensity (EventMeasureAlgebra μ))) := by
  obtain ⟨j,k,hjk⟩ := exists_pair_ne J
  apply le_antisymm
  · obtain ⟨D,hD,hd⟩ := (metricDensity_isLeast (EventMeasureAlgebra μ)).1
    have hi := aleph0_le_eventDensity ha hp
    rw [← hd] at hi ⊢
    have : Infinite D := Cardinal.aleph0_le_mk_iff.mp hi
    have hi' := Cardinal.aleph0_le_lift.{u,v}.mpr hi
    refine ((metricDensity_isLeast _).2 ⟨_,labelCode_dense hD j,rfl⟩).trans
      (Cardinal.mk_range_le.trans ?_)
    rw [Cardinal.mk_list_eq_max_mk_aleph0,Cardinal.mk_prod,
      Cardinal.mul_eq_max_of_aleph0_le_right _ hi',max_eq_left (hi'.trans (le_max_right _ _))]
    exact Cardinal.lift_eq_zero.not.mpr (Cardinal.mk_ne_zero_iff.mpr inferInstance)
  · apply max_le
    · let c (i : J) := mkLabel μ (LabelFn.constant X i)
      have sep (i j : J) (h : i ≠ j) : μ.real univ ≤ dist (c i) (c j) := by
        change μ.real univ ≤ μ.real { _x : X | i ≠ j}
        simp [h]
      have h := mk_le_metricDensity_of_separated (f := c)
        (show 0 < μ.real univ from ENNReal.toReal_pos hp.ne' (measure_ne_top μ _)) sep
      rwa [Cardinal.lift_umax.{v,u},Cardinal.lift_id'.{v,u}] at h
    · obtain ⟨F,hF,honto⟩ := labelFiber_onto μ j k hjk
      have h := metricDensity_le_of_denseRange hF honto.denseRange
      rwa [Cardinal.lift_umax.{u,v},Cardinal.lift_id'.{u,v}] at h

#print axioms labelCode_dense
#print axioms labelFiber_onto
#print axioms mapSpace_density
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

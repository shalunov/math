module
public import IU1183MassPath
import Mathlib.Topology.MetricSpace.Pseudo.Basic
@[expose] public section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open MeasureTheory Set Function Filter Topology Metric
open scoped symmDiff
variable {X J : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- Bisect all constraints simultaneously by cutting along one event and
working recursively on the two pieces. No uniformity of the base is needed. -/
theorem Splittable.half_many (h : Splittable μ) {I : Type*} (F : I → Set X)
    (mF : ∀ i, MeasurableSet (F i)) (s : Finset I) {D : Set X} (mD : MeasurableSet D) :
    ∃ B : Set X, MeasurableSet B ∧ B ⊆ D ∧ μ.real B = μ.real D / 2 ∧
      ∀ i ∈ s, μ.real (B ∩ F i) = μ.real (D ∩ F i) / 2 := by
  classical
  induction s using Finset.induction_on generalizing D with
  | empty =>
    obtain ⟨B,mB,hB,hμ⟩ := h.half mD
    exact ⟨B,mB,hB,hμ,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨A,mA,hA,eA,gA⟩ := ih (mD.inter (mF i))
    obtain ⟨B,mB,hB,eB,gB⟩ := ih (mD.diff (mF i))
    have hd : Disjoint A B := Set.disjoint_left.mpr fun _ ha hb => (hB hb).2 (hA ha).2
    refine ⟨A ∪ B,mA.union mB,union_subset (hA.trans inter_subset_left)
      (hB.trans sdiff_subset),?_,?_⟩
    · rw [measureReal_union hd mB,eA,eB,← add_div,measureReal_inter_add_sdiff (mF i)]
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · have he : (A ∪ B) ∩ F j = A := by
          ext x
          constructor
          · rintro ⟨ha | hb,hx⟩
            · exact ha
            · exact ((hB hb).2 hx).elim
          · exact fun hx => ⟨Or.inl hx,(hA hx).2⟩
        rw [he,eA]
      · have hd' : Disjoint (A ∩ F j) (B ∩ F j) :=
          hd.mono inter_subset_left inter_subset_left
        have e₁ : D ∩ F i ∩ F j = D ∩ F j ∩ F i := by ext; simp only [mem_inter_iff]; tauto
        have e₂ : (D \ F i) ∩ F j = (D ∩ F j) \ F i := by ext; simp only [mem_inter_iff,Set.mem_sdiff]; tauto
        rw [union_inter_distrib_right,measureReal_union hd' (mB.inter (mF j)),gA j hj,gB j hj,
          e₁,e₂,← add_div,measureReal_inter_add_sdiff (mF i)]

/-- Even the binary labels defeat every finite cover by open balls of
radius half the mass. Only one fiber of each proposed center needs bisection. -/
theorem mapSpace_half_separated (μ : Measure X) [IsFiniteMeasure μ] (J : Type*) [Nontrivial J]
    (h : Splittable μ) (s : Finset (MapSpace μ J)) :
    ∃ y : MapSpace μ J, ∀ z ∈ s, μ.real univ / 2 ≤ dist y z := by
  classical
  obtain ⟨a,b,hab⟩ := exists_pair_ne J
  choose f hf using mkLabel_surj μ J
  let F (z : MapSpace μ J) := {x | (f z).val x = a}
  have mF (z : MapSpace μ J) : MeasurableSet (F z) := (f z).fiber a
  obtain ⟨B,mB,_,hB,hF⟩ := h.half_many F mF s MeasurableSet.univ
  let g : LabelFn X J := {
    val := fun x => if x ∈ B then a else b
    countable := by
      refine (show ({a,b} : Set J).Countable from by simp).mono ?_
      rintro _ ⟨x,rfl⟩
      by_cases h : x ∈ B <;> simp [h]
    fiber := by
      intro j
      by_cases hj : a = j
      · subst j
        simp only [ite_eq_left_iff,Ne.symm hab,imp_false,not_not]
        exact mB
      · by_cases hk : b = j
        · subst j
          simp only [ite_eq_right_iff,hab,imp_false]
          exact mB.compl
        · have he : {x | (if x ∈ B then a else b) = j} = ∅ := by
            apply eq_empty_of_forall_notMem
            intro x hx
            change (if x ∈ B then a else b) = j at hx
            split at hx
            · exact hj hx
            · exact hk hx
          rw [he]
          exact MeasurableSet.empty }
  refine ⟨mkLabel μ g,?_⟩
  intro z hz
  have he : μ.real (B ∆ F z) = μ.real univ / 2 := by
    have hs := hF z hz
    rw [univ_inter] at hs
    rw [measureReal_symmDiff_eq mB (mF z)]
    have e₁ := measureReal_inter_add_sdiff (μ := μ) (s := B) (mF z)
    have e₂ := measureReal_inter_add_sdiff (μ := μ) (s := F z) mB
    rw [inter_comm] at e₂
    linarith
  rw [← hf z,dist_mkLabel,← he]
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x hx
  change (if x ∈ B then a else b) ≠ (f z).val x
  rcases hx with ⟨hx,hf⟩ | ⟨hf,hx⟩
  · rw [ite_eq_left hx]
    exact fun he => hf he.symm
  · rw [ite_eq_right hx]
    exact fun he => hab (Eq.symm hf |>.trans he.symm)

/-- Noncompactness of the map space on any positive atomless finite base. -/
theorem mapSpace_noncompact (μ : Measure X) [IsFiniteMeasure μ] (J : Type*) [Nontrivial J]
    (h : Splittable μ) (hμ : 0 < μ univ) : ¬ CompactSpace (MapSpace μ J) := by
  classical
  intro hc
  have hp : 0 < μ.real univ := ENNReal.toReal_pos hμ.ne' (measure_ne_top _ _)
  obtain ⟨t,_,ht,hcov⟩ := (isCompact_univ (X := MapSpace μ J)).finite_cover_balls (half_pos hp)
  obtain ⟨y,hy⟩ := mapSpace_half_separated μ J h ht.toFinset
  obtain ⟨z,hz,hyz⟩ := mem_iUnion₂.mp (hcov (mem_univ y))
  exact (hy z (ht.mem_toFinset.mpr hz)).not_gt (mem_ball.mp hyz)

#print axioms Splittable.half_many
#print axioms mapSpace_half_separated
#print axioms mapSpace_noncompact
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183

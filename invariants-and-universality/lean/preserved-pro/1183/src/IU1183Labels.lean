module
public import IU1183Zero

@[expose] public section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open MeasureTheory Set Function Filter
open InvariantsAndUniversality.MeasureGeometry.RelativeFairOrdinals
open InvariantsAndUniversality.MeasureGeometry.MarkedMatching
open scoped ENNReal
set_option maxHeartbeats 650000
variable {X J : Type*} [MeasurableSpace X] {μ : Measure X} {r : J → Measure X}

/-- A finite sum of disjoint measures has an actual countable-range measurable
label representing every coordinate. The label set can have arbitrary size. -/
theorem labels_of_disjoint [Nonempty J] [IsFiniteMeasure μ]
    (hs : Measure.sum r = μ) (hd : Pairwise (fun j k => (r j).MutuallySingular (r k))) :
    ∃ f : X → J, (range f).Countable ∧ (∀ j, MeasurableSet {x | f x = j}) ∧
      ∀ j, r j = μ.restrict {x | f x = j} := by
  classical
  let T := support fun j => r j univ
  have hT : T.Countable := Summable.countable_support_ennreal (by
    rw [← Measure.sum_apply r MeasurableSet.univ,hs]
    exact measure_ne_top _ _)
  let : Countable T := hT.to_subtype
  obtain ⟨A,mA,dA,hA⟩ := finite_singular_observable_carriers (fun i : T => r i.1)
    (fun _ _ h => hd (fun e => h (Subtype.ext e)))
  let U := ⋃ i : T, A i
  have mU : MeasurableSet U := MeasurableSet.iUnion mA
  let d : J := Classical.arbitrary J
  let f (x : X) : J := if h : x ∈ U then (Classical.choose (mem_iUnion.mp h)).1 else d
  have onCell (i : T) (x : X) (hx : x ∈ A i) : f x = i.1 := by
    have hu : x ∈ U := mem_iUnion.mpr ⟨i,hx⟩
    simp only [f,dite_eq_left hu]
    apply congrArg Subtype.val
    exact Classical.byContradiction fun h =>
      disjoint_left.mp (dA h) (Classical.choose_spec (mem_iUnion.mp hu)) hx
  have off (x : X) (hx : x ∉ U) : f x = d := by simp only [f,dite_eq_right hx]
  have meas (j : J) : MeasurableSet {x | f x = j} := by
    have eq : {x | f x = j} =
        (⋃ i : {i : T // i.1 = j}, A i.1) ∪ (if d = j then Uᶜ else ∅) := by
      ext x
      constructor
      · intro h
        change f x = j at h
        by_cases hu : x ∈ U
        · obtain ⟨i,hi⟩ := mem_iUnion.mp hu
          exact Or.inl (mem_iUnion.mpr ⟨⟨i,(onCell i x hi).symm.trans h⟩,hi⟩)
        · exact Or.inr (by rw [ite_eq_left ((off x hu).symm.trans h)]; exact hu)
      · rintro (h | h)
        · obtain ⟨i,hi⟩ := mem_iUnion.mp h
          exact (onCell i.1 x hi).trans i.2
        · split at h
          · rename_i e
            exact (off x h).trans e
          · exact False.elim h
    rw [eq]
    apply MeasurableSet.union
    · exact MeasurableSet.iUnion fun i : {i : T // i.1 = j} => mA i.1
    · split
      · exact mU.compl
      · exact MeasurableSet.empty
  have conc (j : J) : r j {x | f x = j}ᶜ = 0 := by
    by_cases hj : j ∈ T
    · exact measure_mono_null
        (compl_subset_compl.mpr (show A ⟨j,hj⟩ ⊆ {x | f x = j} from
          fun x hx => onCell ⟨j,hj⟩ x hx)) (hA ⟨j,hj⟩)
    · have hz : r j univ = 0 := not_not.mp hj
      exact measure_mono_null (subset_univ _) hz
  refine ⟨f,(hT.insert d).mono ?_,meas,?_⟩
  · rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ U
    · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      exact Or.inr ((onCell i x hi).symm ▸ i.2)
    · exact Or.inl (off x hx)
  · intro j
    ext C mC
    rw [← hs,Measure.restrict_apply mC,Measure.sum_apply r (mC.inter (meas j))]
    rw [tsum_eq_single j]
    · rw [← Measure.restrict_apply mC,
        Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (conc j))]
    · intro k hk
      exact measure_mono_null (fun x hx h => hk ((Eq.symm h).trans hx.2)) (conc k)

/-- Countable-range labels with measurable fibers give exactly a disjoint sum
of genuine restrictions, including zero coordinates. -/
theorem disjoint_of_labels (f : X → J) (hc : (range f).Countable)
    (hm : ∀ j, MeasurableSet {x | f x = j}) (he : ∀ j, r j = μ.restrict {x | f x = j}) :
    Measure.sum r = μ ∧ Pairwise (fun j k => (r j).MutuallySingular (r k)) := by
  let B (j : J) := {x | f x = j}
  have dB : Pairwise (Disjoint on B) := by
    intro i j hij
    exact disjoint_left.mpr fun x hi hj => hij ((Eq.symm hi).trans hj)
  constructor
  · have hr : r = fun j => μ.restrict (B j) := funext he
    rw [hr]
    apply sum_restrictions_of_countable_used μ B hm dB
    · exact hc.mono (fun _ h => h)
    · have hU : (⋃ j, B j) = univ := eq_univ_of_forall fun x => mem_iUnion.mpr ⟨f x,rfl⟩
      rw [hU,compl_univ,measure_empty]
  · intro j k hjk
    rw [he,he]
    refine ⟨(B j)ᶜ,(hm j).compl,?_,?_⟩
    · rw [Measure.restrict_apply (hm j).compl]
      change μ ((B j)ᶜ ∩ B j) = 0
      rw [compl_inter_self,measure_empty]
    · rw [compl_compl,Measure.restrict_apply (hm j)]
      change μ (B j ∩ B k) = 0
      rw [(dB hjk).inter_eq,measure_empty]

/-- A support constraint on each coordinate is the pointwise stratum
constraint modulo one null set for this label. -/
theorem labels_mark {K : Type*} (q : J → K) (b : X → K)
    (mb : ∀ k, MeasurableSet {x | b x = k}) (f : X → J) (hc : (range f).Countable)
    (hm : ∀ j, MeasurableSet {x | f x = j}) (he : ∀ j, r j = μ.restrict {x | f x = j})
    (ha : ∀ j, r j ≪ μ.restrict {x | b x = q j}) :
    ∀ᵐ x ∂μ, q (f x) = b x := by
  let : Countable (range f) := hc.to_subtype
  have one (i : range f) : ∀ᵐ x ∂μ, f x = i.1 → b x = q i.1 := by
    apply (ae_restrict_iff' (hm i.1)).mp
    rw [← he]
    exact (ha i.1).ae_le (ae_restrict_mem (mb (q i.1)))
  filter_upwards [ae_all_iff.mpr one] with x hx
  exact (hx ⟨f x,mem_range_self x⟩ rfl).symm

theorem labels_mark_ac {K : Type*} (q : J → K) (b : X → K)
    (f : X → J) (he : ∀ j, r j = μ.restrict {x | f x = j})
    (h : ∀ᵐ x ∂μ, q (f x) = b x) (j : J) :
    r j ≪ μ.restrict {x | b x = q j} := by
  rw [he]
  apply Measure.absolutelyContinuous_of_le
  apply Measure.restrict_mono_ae
  filter_upwards [h] with x hx
  exact fun hj => hx.symm.trans (congrArg q hj)

/-- Every subset of the discrete label space has measurable preimage,
including when the space is uncountable. -/
theorem labels_measurable (f : X → J) (hc : (range f).Countable)
    (hm : ∀ j, MeasurableSet {x | f x = j}) : @Measurable X J _ ⊤ f := by
  intro A _
  have h : f ⁻¹' A = ⋃ j ∈ range f ∩ A, {x | f x = j} := by
    ext x
    constructor
    · exact fun hx => mem_iUnion₂.mpr ⟨f x,⟨mem_range_self x,hx⟩,rfl⟩
    · intro hx
      obtain ⟨j,hj,h⟩ := mem_iUnion₂.mp hx
      change f x ∈ A
      exact (show f x = j from h).symm ▸ hj.2
  rw [h]
  exact MeasurableSet.biUnion (hc.mono inter_subset_left) fun j _ => hm j

#print axioms labels_mark_ac
#print axioms labels_measurable
#print axioms labels_of_disjoint
#print axioms disjoint_of_labels
#print axioms labels_mark
end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183

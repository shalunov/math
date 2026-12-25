module
public import IU1183MapSpace
public import IU1183Tail
public import Mathlib.Topology.Homeomorph.Lemmas
@[expose] public section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open RelativeFairOrdinals
set_option maxHeartbeats 1000000
variable {X I J : Type*} [MeasurableSpace X] {μ ν : Measure X}

/-- Paste countably many discrete-label representatives, leaving a default
label on the part outside all cells. -/
theorem labelFn_paste [Countable I] [Nonempty J] {A : I → Set X}
    (mA : ∀ i, MeasurableSet (A i)) (dA : Pairwise fun i j => Disjoint (A i) (A j))
    (r : I → LabelFn X J) :
    ∃ g : LabelFn X J, ∀ i, ∀ x ∈ A i, g.val x = (r i).val x := by
  classical
  let b := Classical.arbitrary J
  let U := ⋃ i, A i
  let f (x : X) := if h : x ∈ U then (r (mem_iUnion.mp h).choose).val x else b
  have hf (i) (x) (hx : x ∈ A i) : f x = (r i).val x := by
    have hu : x ∈ U := mem_iUnion.mpr ⟨i,hx⟩
    simp only [f,dite_eq_left hu]
    apply congrArg (fun k => (r k).val x)
    by_contra h
    exact disjoint_left.mp (dA h) (mem_iUnion.mp hu).choose_spec hx
  have ct : (range f).Countable := by
    refine ((countable_iUnion fun i => (r i).countable).insert b).mono ?_
    rintro _ ⟨x,rfl⟩
    by_cases h : x ∈ U
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion.mpr ⟨i,x,(hf i x hi).symm⟩)
    · exact Or.inl (dite_eq_right h)
  refine ⟨⟨f,ct,?_⟩,hf⟩
  intro j
  have e : {x | f x = j} =
      (⋃ i, A i ∩ {x | (r i).val x = j}) ∪ (if b = j then Uᶜ else ∅) := by
    ext x
    constructor
    · intro h
      by_cases hu : x ∈ U
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hu
        exact Or.inl (mem_iUnion.mpr ⟨i,hi,(hf i x hi).symm.trans h⟩)
      · have hb : b = j := (show f x = b from dite_eq_right hu).symm.trans h
        exact Or.inr (by rw [ite_eq_left hb]; exact hu)
    · rintro (h | h)
      · obtain ⟨i,hi,hj⟩ := mem_iUnion.mp h
        exact (hf i x hi).trans hj
      · split at h
        · rename_i hb
          exact (show f x = b from dite_eq_right (show x ∉ U from h)).trans hb
        · exact False.elim h
  rw [e]
  refine (MeasurableSet.iUnion fun i => (mA i).inter ((r i).fiber j)).union ?_
  split
  · exact (MeasurableSet.iUnion mA).compl
  · exact MeasurableSet.empty

/-- A change of base law along absolute continuity gives a continuous quotient. -/
def mapSpace_ac (h : ν ≪ μ) (J : Type*) : MapSpace μ J → MapSpace ν J :=
  Quotient.map (sa := labelSetoid μ J) (sb := labelSetoid ν J) id
    (fun f g he => show f.val =ᵐ[ν] g.val from h.ae_le (show f.val =ᵐ[μ] g.val from he))

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem continuous_mapSpace_ac (h : ν ≪ μ) (J : Type*) : Continuous (mapSpace_ac h J) := by
  apply Metric.continuous_iff.mpr
  intro x ε hε
  obtain ⟨δ,hδ,hd⟩ := exists_pos_setLIntegral_lt_of_measure_lt
    ((Measure.lintegral_rnDeriv h).trans_ne (measure_ne_top _ _))
    (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨d,hd0,hdδ⟩ := exists_between hδ
  have dt := hdδ.trans_le le_top
  refine ⟨d.toReal,ENNReal.toReal_pos hd0.ne' dt.ne,?_⟩
  intro y hy
  obtain ⟨f,rfl⟩ := mkLabel_surj μ J x
  obtain ⟨g,rfl⟩ := mkLabel_surj μ J y
  change dist (mkLabel ν g) (mkLabel ν f) < ε
  have h' := hd {x | g.val x ≠ f.val x}
    (((ENNReal.toReal_lt_toReal (measure_ne_top μ _) dt.ne).mp hy).trans hdδ)
  rw [Measure.setLIntegral_rnDeriv h] at h'
  exact ENNReal.toReal_lt_of_lt_ofReal h'

/-- Equivalent finite measures give the same convergence-in-measure topology. -/
def mapSpace_of_equivalent (h : ν ≪ μ) (k : μ ≪ ν) (J : Type*) :
    MapSpace μ J ≃ₜ MapSpace ν J where
  toFun := mapSpace_ac h J
  invFun := mapSpace_ac k J
  left_inv x := by obtain ⟨f,rfl⟩ := mkLabel_surj μ J x; rfl
  right_inv y := by obtain ⟨f,rfl⟩ := mkLabel_surj ν J y; rfl
  continuous_toFun := continuous_mapSpace_ac h J
  continuous_invFun := continuous_mapSpace_ac k J

/-- Restriction to a countable disjoint cover modulo null sets is a homeomorphism.
The factor 2 in the auxiliary metric is the convention in `tail_homeomorph`. -/
theorem mapSpace_patches [Countable I] (J : Type*) [Nonempty J] {A : I → Set X}
    (mA : ∀ i, MeasurableSet (A i)) (dA : Pairwise fun i j => Disjoint (A i) (A j))
    (cover : ∀ᵐ x ∂μ, ∃ i, x ∈ A i) :
    Nonempty (MapSpace μ J ≃ₜ ((i : I) → MapSpace (μ.restrict (A i)) J)) := by
  classical
  let η := (2 : ℝ≥0∞) • μ
  let : IsFiniteMeasure η := ⟨by
    rw [show η = (2 : ℝ≥0∞) • μ from rfl,Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_lt_top (by norm_num) (measure_lt_top _ _)⟩
  let U := (i : I) → MapSpace (μ.restrict (A i)) J
  let r (y : U) (i : I) := (mkLabel_surj (μ.restrict (A i)) J (y i)).choose
  have hr (y : U) (i : I) : mkLabel (μ.restrict (A i)) (r y i) = y i :=
    (mkLabel_surj (μ.restrict (A i)) J (y i)).choose_spec
  choose g hg using fun y : U => labelFn_paste mA dA (r y)
  have rg (y : U) (i : I) : mkLabel (μ.restrict (A i)) (g y) = y i := by
    refine Eq.trans ?_ (hr y i)
    apply Quotient.sound
    exact (ae_restrict_mem (μ := μ) (mA i)).mono (hg y i)
  let T (y : U) := mkLabel η (g y)
  have hη : η ≪ μ := Measure.AbsolutelyContinuous.rfl.smul_left _
  have onto : Surjective T := by
    intro z
    obtain ⟨f,rfl⟩ := mkLabel_surj η J z
    let y : U := fun i => mkLabel (μ.restrict (A i)) f
    refine ⟨y,Quotient.sound ?_⟩
    have h (i : I) : ∀ᵐ x ∂μ, x ∈ A i → (g y).val x = f.val x :=
      (ae_restrict_iff' (mA i)).mp (Quotient.exact (rg y i))
    apply hη.ae_le
    filter_upwards [cover,ae_all_iff.mpr h] with x hx h'
    exact h' hx.choose hx.choose_spec
  have ds (y z : U) : ∃ D : Set X, MeasurableSet D ∧ dist (T y) (T z) = 2 * μ.real D ∧
      ∀ i, dist (y i) (z i) = (μ.restrict (A i)).real D := by
    refine ⟨_,(g y).meas_ne (g z),?_,fun i => ?_⟩
    · simp only [T,dist_mkLabel,η,Measure.real,Measure.smul_apply,smul_eq_mul,
        ENNReal.toReal_mul,ENNReal.toReal_ofNat]
    · rw [← rg y i,← rg z i,dist_mkLabel]
  obtain ⟨e,_⟩ := tail_homeomorph (Y := fun i => MapSpace (μ.restrict (A i)) J) mA cover T onto ds
  exact ⟨(mapSpace_of_equivalent hη (Measure.absolutelyContinuous_smul (by norm_num)) J).trans e.symm⟩

#print axioms labelFn_paste
#print axioms continuous_mapSpace_ac
#print axioms mapSpace_of_equivalent
#print axioms mapSpace_patches
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

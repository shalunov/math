module
public import IU1183Weak
public import IU1183Choice
public import IU1183Labels
public import IU1183ZeroChart
public import IU1183Cuts
import all BestApproximations
import all FiniteRankClassification
import all Solution
@[expose] public section
open MeasureTheory Set Function Filter Topology
open scoped ENNReal Cardinal
open InvariantsAndUniversality.MeasureExtensions
open InvariantsAndUniversality.StatisticalExperiments
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
open MarkedMatching RelativeFairOrdinals
open scoped SignedVariation
set_option maxHeartbeats 900000
set_option linter.unusedSectionVars false
universe u
variable {S : Type u} {X Y : Type*} [MeasurableSpace S] [MeasurableSpace X]
variable {P : Y → Measure S} [∀ i,IsFiniteMeasure (P i)] {μ : Measure X}
variable {p : S → X} {b : X → Cardinal.{u}}

abbrev ChoiceChart (P : Y → Measure S) (p : S → X) (μ : Measure X) (b : X → Cardinal.{u}) :=
  MarkedPositiveCoordinates (Z := fun _ : CanonicalCardinalSlot.{u} => X) (typeZeroRows P p)
    (fun j : CanonicalCardinalSlot.{u} => μ.restrict {x | b x = j.1}) p (fun _ => id)

variable (L : ChoiceChart P p μ b)
variable [IsFiniteMeasure μ]
local instance finiteRows (i : IntrinsicGeneratedTypeFamily p P (fun a => a = 0)) :
    IsFiniteMeasure (typeZeroRows P p i) := i.2.1

def assignment (μ : Measure X) [IsFiniteMeasure μ] (f : Choices μ b) :
    CoordinatePositiveL1 (Z := fun _ : CanonicalCardinalSlot.{u} => X)
      (fun j : CanonicalCardinalSlot.{u} => μ.restrict {x | b x = j.1}) := by
  let r (j : CanonicalCardinalSlot.{u}) := μ.restrict {x | f.1.val x = j}
  refine ⟨r,fun j => ?_,?_⟩
  · apply Measure.absolutelyContinuous_of_le
    apply Measure.restrict_mono_ae
    filter_upwards [f.2] with x hx
    exact fun eq => hx.symm.trans (congrArg Sigma.fst eq)
  · have e := (disjoint_of_labels (r := r) (μ := μ)
      f.1.val f.1.countable f.1.fiber (fun _ => rfl)).1
    rw [← Measure.sum_apply _ MeasurableSet.univ,e]
    exact measure_ne_top _ _

def selected (L : ChoiceChart P p μ b) (f : Choices μ b) : SourcePositiveL1 (typeZeroRows P p) :=
  L.equiv.symm (assignment μ f)

theorem selected_coord (f : Choices μ b) (j : CanonicalCardinalSlot.{u}) :
    (L.equiv (selected L f)).1 j = μ.restrict {x | f.1.val x = j} := by
  rw [selected,Equiv.apply_symm_apply]
  rfl

theorem selected_spec (hp : Measurable p) (f : Choices μ b) :
    (selected L f).1.map p = μ ∧ EventTrace p (selected L f).1 := by
  have k := disjoint_of_labels f.1.val f.1.countable f.1.fiber (selected_coord L f)
  refine ⟨?_,(eventTrace_iff_pairwise hp L _).mpr k.2⟩
  rw [← L.marked (selected L f)]
  simpa only [Measure.map_id] using k.1

theorem selected_surj (hp : Measurable p)
    (hb : PrintedLocalCardinalField p μ (typeZeroRows P p) b)
    (a : SourcePositiveL1 (typeZeroRows P p)) (hm : a.1.map p = μ) (ht : EventTrace p a.1) :
    ∃ f : Choices μ b, selected L f = a := by
  have hn : Nonempty ((1 : Cardinal.{u}).ord.ToType) :=
    Cardinal.mk_ne_zero_iff.mp (by rw [Cardinal.mk_ord_toType]; exact one_ne_zero)
  let : Nonempty CanonicalCardinalSlot.{u} := ⟨⟨1,hn.some⟩⟩
  have hs : Measure.sum (L.equiv a).1 = μ := by
    simpa only [Measure.map_id] using (L.marked a).trans hm
  obtain ⟨g,hg,mg,eg⟩ := labels_of_disjoint hs ((eventTrace_iff_pairwise hp L a).mp ht)
  have mb (c) : MeasurableSet {x | b x = c} := hb.measurable (t := {c}) trivial
  have h := labels_mark Sigma.fst b mb g hg mg eg (L.equiv a).2.1
  let f : Choices μ b := ⟨⟨g,hg,mg⟩,h⟩
  exact ⟨f,L.equiv.injective (Subtype.ext (funext fun j => (selected_coord L f j).trans (eg j).symm))⟩

theorem selected_distance (hp : Measurable p) (f g : Choices μ b) :
    overlapDistance (selected L f).1 (selected L g).1 =
      μ.real {x | f.1.val x ≠ g.1.val x} := by
  let D := {x | f.1.val x ≠ g.1.val x}
  have md : MeasurableSet D := f.1.meas_ne g.1
  let a := selected L f
  let c := selected L g
  let : IsFiniteMeasure a.1 := a.2.1
  let : IsFiniteMeasure c.1 := c.2.1
  apply overlap_of_split hp (selected_spec L hp f).1 md
  · change (cutRow a p D).1.MutuallySingular (cutRow c p D).1
    apply (L.disjoint _ _).mpr
    intro j
    rw [coordinate_cut hp L _ md,coordinate_cut hp L _ md,selected_coord L f,selected_coord L g,
      Measure.restrict_restrict md,Measure.restrict_restrict md]
    let A := D ∩ {x | f.1.val x = j}
    have mA := md.inter (f.1.fiber j)
    refine ⟨Aᶜ,mA.compl,?_,?_⟩
    · rw [Measure.restrict_apply mA.compl]
      exact measure_mono_null (show Aᶜ ∩ A ⊆ ∅ by simp) (measure_empty)
    · rw [compl_compl,Measure.restrict_apply mA]
      refine measure_mono_null (fun x hx => ?_) (measure_empty)
      exact hx.1.1 ((show f.1.val x = j from hx.1.2).trans (Eq.symm hx.2.2))
  · have h : cutRow a p Dᶜ = cutRow c p Dᶜ := by
      apply L.equiv.injective
      apply Subtype.ext
      funext j
      rw [coordinate_cut hp L _ md.compl,coordinate_cut hp L _ md.compl,selected_coord L f,
        selected_coord L g,Measure.restrict_restrict md.compl,Measure.restrict_restrict md.compl]
      apply congrArg μ.restrict
      ext x
      simp only [D,mem_inter_iff,mem_compl_iff,mem_ofPred_eq,not_not]
      exact and_congr_right fun e => by rw [e]
    exact congrArg Subtype.val h

theorem choice_model (hp : Measurable p) (hP : ∀ i, (P i).map p = μ)
    (hc : GeneratedCompleteLiftFamily P p μ) (z : normBoundary P) :
    ∃ b : X → Cardinal.{u}, PrintedLocalCardinalField p μ (typeZeroRows P p) b ∧
      ∃ T : Choices μ b → normBoundary P, Surjective T ∧ ∀ f g,
        dist (T f) (T g) = 2 * μ.real {x | f.1.val x ≠ g.1.val x} := by
  obtain ⟨i,hi,_⟩ := z.2
  let : Nonempty Y := ⟨i⟩
  obtain ⟨b,hb,⟨C⟩⟩ := typeZero_chart hp hP
  have repr (f : Choices μ b) : ∃ j, P j = (selected C f).1 := by
    let : IsFiniteMeasure (selected C f).1 := (selected C f).2.1
    exact hc _ ((selected C f).2.2.of_generators (fun j => j.2.2.1)) (selected_spec C hp f).1
  choose r hr using repr
  have extf (f) : AffineExtremeLift (range P) (P (r f)) := by
    rw [actualLift_affineExtreme_iff_trace hp hP hc,hr]
    exact (selected_spec C hp f).2
  let T (f : Choices μ b) : normBoundary P := ⟨_,r f,extf f,rfl⟩
  refine ⟨b,hb,T,?_,?_⟩
  · rintro ⟨_,j,hj,rfl⟩
    have ht := (actualLift_affineExtreme_iff_trace hp hP hc j).mp hj
    let a : SourcePositiveL1 (typeZeroRows P p) :=
      ⟨P j,inferInstance,trace_mem_zero ht (CountablyGeneratedAC.generator P j)⟩
    obtain ⟨f,hf⟩ := selected_surj C hp hb a (hP j) ht
    have e : P (r f) = P j := (hr f).trans (congrArg Subtype.val hf)
    exact ⟨f,Subtype.ext (Subtype.ext (Measure.toSignedMeasure_congr e))⟩
  · intro f g
    change dist (signedPhysicalRow P (r f)) (signedPhysicalRow P (r g)) = _
    rw [signedPhysicalRow_dist_twice_overlap hp hP,hr,hr,selected_distance C hp]

#print axioms selected_distance
#print axioms choice_model
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

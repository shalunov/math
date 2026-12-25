module
public import IU1183Selection
public import IU1183Roster
public import IU1183Tail
public import IU1183MapSpace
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
universe u
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
variable {b : X → Cardinal.{u}}

/-- A factor carries the base restricted to its multiplicity stratum. -/
abbrev LabelProduct (μ : Measure X) (b : X → Cardinal.{u}) :=
  (i : Active μ b) → MapSpace (μ.restrict {x | b x = i.1}) i.1.ord.ToType

theorem as_product {Z : Type*} [MetricSpace Z] [Nonempty Z]
    (mb : ∀ a, MeasurableSet {x | b x = a}) (cb : (range b).Countable)
    (T : Choices μ b → Z) (ht : Surjective T)
    (hd : ∀ f g, dist (T f) (T g) = 2 * μ.real {x | f.1.val x ≠ g.1.val x}) :
    Nonempty (LabelProduct μ b ≃ₜ Z) := by
  classical
  let : Countable (Active μ b) := active_countable μ cb
  let B (i : Active μ b) := {x | b x = i.1}
  let m (i : Active μ b) := μ.restrict (B i)
  have hn : Nonempty (Choices μ b) := ht.nonempty
  have ha : ∀ᵐ x ∂μ, ∃ i, x ∈ B i := active_ae cb hn
  obtain ⟨F,hF,eqF⟩ := roster_exists mb cb hn
  let π (r : Roster μ b) : LabelProduct μ b := fun i => mkLabel (m i) (r i)
  let lift (y : LabelProduct μ b) : Roster μ b := fun i =>
    (mkLabel_surj (m i) i.1.ord.ToType (y i)).choose
  have sec (y : LabelProduct μ b) : π (lift y) = y :=
    funext fun i => (mkLabel_surj (m i) i.1.ord.ToType (y i)).choose_spec
  let D (r s : Roster μ b) := {x | (F r).1.val x ≠ (F s).1.val x}
  have loc (r s : Roster μ b) (i : Active μ b) :
      dist (π r i) (π s i) = (m i).real (D r s) := by
    change dist (mkLabel (m i) (r i)) (mkLabel (m i) (s i)) = _
    rw [dist_mkLabel]
    exact congrArg ENNReal.toReal (measure_congr
      ((eqF r s i).mono (fun _ h => propext h.symm)))
  let V (y : LabelProduct μ b) := T (F (lift y))
  have onto : Surjective V := by
    intro z
    obtain ⟨f,rfl⟩ := ht z
    obtain ⟨r,er⟩ := hF f
    let s := lift (π r)
    have k : ∀ᵐ x ∂μ, x ∉ D s r := by
      have t (i : Active μ b) : ∀ᵐ x ∂μ, x ∈ B i → x ∉ D s r := by
        apply (ae_restrict_iff' (mb i.1)).mp
        have e := (loc s r i).symm
        rw [show π s = π r from sec _, dist_self] at e
        have hn : m i (D s r) = 0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp e
        exact ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hn)
      filter_upwards [ae_all_iff.mpr t,ha] with x hx h
      exact hx h.choose h.choose_spec
    have eq : (F s).1.val =ᵐ[μ] f.1.val :=
      (show (F s).1.val =ᵐ[μ] (F r).1.val from k.mono fun _ hx => not_not.mp hx).trans er
    refine ⟨π r,dist_eq_zero.mp ?_⟩
    change dist (T (F s)) (T f) = 0
    rw [hd,Measure.real,show μ {x | (F s).1.val x ≠ f.1.val x} = 0 from ae_iff.mp eq,
      ENNReal.toReal_zero,mul_zero]
  have ds (y z : LabelProduct μ b) : ∃ E : Set X, MeasurableSet E ∧
      dist (V y) (V z) = 2 * μ.real E ∧ ∀ i, dist (y i) (z i) = (μ.restrict (B i)).real E := by
    refine ⟨D (lift y) (lift z),(F (lift y)).1.meas_ne (F (lift z)).1,hd _ _,fun i => ?_⟩
    have e := loc (lift y) (lift z) i
    rwa [sec,sec] at e
  obtain ⟨e,_⟩ := tail_homeomorph (B := B) (fun i => mb i.1) ha V onto ds
  exact ⟨e⟩

/-- The actual multiplicity field, and both topological identifications
with its countable product of discrete label spaces modulo null equality. -/
theorem extreme_product {S : Type u} {Y : Type*} [MeasurableSpace S]
    {P : Y → Measure S} [∀ i,IsFiniteMeasure (P i)] {p : S → X}
    (hp : Measurable p) (hP : ∀ i, (P i).map p = μ) (hc : GeneratedCompleteLiftFamily P p μ)
    (z : normBoundary P) :
    ∃ b : X → Cardinal.{u}, PrintedLocalCardinalField p μ (typeZeroRows P p) b ∧
      Countable (Active μ b) ∧ Nonempty (LabelProduct μ b ≃ₜ normBoundary P) ∧
      Nonempty (LabelProduct μ b ≃ₜ weakBoundary P) ∧
      ((Nonempty (normBoundary P ≃ₜ Unit) ∧ Nonempty (weakBoundary P ≃ₜ Unit)) ↔
        μ {x | 2 ≤ b x} = 0) := by
  let : Nonempty (normBoundary P) := ⟨z⟩
  obtain ⟨b,hb,T,ht,hd⟩ := choice_model hp hP hc z
  have mb (a) : MeasurableSet {x | b x = a} := hb.measurable (t := {a}) trivial
  obtain ⟨e⟩ := as_product mb hb.countable T ht hd
  obtain ⟨b',hb',h'⟩ := boundary_point_iff_typeZero hp hP hc z
  have ae := hb.unique b' hb'.measurable hb'.countable hb'.threshold
  have h : μ {x | 2 ≤ b x} = μ {x | 2 ≤ b' x} :=
    measure_congr (ae.mono fun x he => propext (by simp only [mem_ofPred_eq,he]))
  exact ⟨b,hb,active_countable _ hb.countable,⟨e⟩,⟨e.trans (normWeakHomeomorph hp hP hc)⟩,by rw [h]; exact h'⟩

#print axioms extreme_product
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end

import IUPrintedSimultaneousAttainment
import IUChapter4HeadlineFiberTests

/-! Corollary 4.6.3, the admissible arrays and the finite product calculation. -/

universe u v w z s
namespace InvariantsUniversality.Chapter4.Interval
open Set
noncomputable section

variable {M : Type v} {N : Type w} {R : Type z} {Y : R → Type s}
  [∀ r, MeasurableSpace (Y r)]
  (a : M → Ordinal.{u}) (L : LadderSystem.{u}) (F : N → Finset M)
  (S T : R → Set N) (H : ∀ r, Chapter1.Relation (Y r))

/-- Column `m` of the printed array has entries `j m i`. Each rule tests
the interval at the supremum of the coordinate lengths. -/
def forestAdmissible (j : M → N → Ordinal.{u}) : Prop :=
  (∀ m i, j m i ≤ a m) ∧
  (∀ m i, m ∉ F i → j m i = 0) ∧
  ∀ r, Chapter1.Reduces (IntervalCode L
    (⨆ m, Chapter1.tail (Chapter1.cut (j m) (T r)) (Chapter1.cut (j m) (S r)))).rel (H r)

/-- Minimize over all admissible arrays, separately for each `m` and `U`. -/
def forestBound (m : M) (U : Set N) : Ordinal.{u} :=
  Chapter1.minResidual (fun v => ∃ j, forestAdmissible a L F S T H j ∧ j m = v) (a m) U

/-- The scalar system in column `m` has one further bound, a zero cut
for all observations whose supports omit `m`. -/
def forestScalarAdmissible (m : M) (v : N → Ordinal.{u}) : Prop :=
  Chapter1.intervalAdmissible (a m) S T (BankSharpness.allowedLengths L (a m) H) v ∧
    Chapter1.cut v {i | m ∉ F i} = 0

variable [Finite M] [Nonempty M]

/-- In a finite nonempty product each rule tests a maximum. -/
theorem forestAdmissible_iff_scalar (hc : ∀ m, Countable (Iio (a m)))
    (j : M → N → Ordinal.{u}) :
    forestAdmissible a L F S T H j ↔ ∀ m, forestScalarAdmissible a L F S T H m (j m) := by
  let d (r : R) (m : M) := Chapter1.tail (Chapter1.cut (j m) (T r)) (Chapter1.cut (j m) (S r))
  constructor
  · rintro ⟨hj, hz, htest⟩ m
    refine ⟨⟨hj m, ?_⟩, ?_⟩
    · intro r
      have hd (p : M) : d r p ≤ a p :=
        (Ordinal.sub_le_self _ _).trans (Chapter1.cut_le_height (hj p) (T r))
      obtain ⟨p,hp⟩ := Finite.ciSup_mem (d r)
      have hsup : (⨆ q, d r q) ≤ a p := hp.symm.le.trans (hd p)
      have hle : d r m ≤ ⨆ q, d r q := le_ciSup (Set.finite_range (d r)).bddAbove m
      exact ⟨hd m, Chapter1.Reduces.trans
        (intervalCodeMono L (countableOrdinalDown (hc p) hsup) hle) (htest r)⟩
    · exact le_antisymm ((Chapter1.cut_le_iff (hj m) _).2
        (fun i hi => (hz m i hi).le)) zero_le
  · intro h
    refine ⟨fun m => (h m).1.1, ?_, ?_⟩
    · intro m i hi
      exact le_antisymm ((Chapter1.cut_le_iff (h m).1.1 {i | m ∉ F i}).1
        (h m).2.le i hi) zero_le
    · intro r
      obtain ⟨p,hp⟩ := Finite.ciSup_mem (d r)
      change Chapter1.Reduces (IntervalCode L (⨆ q, d r q)).rel (H r)
      rw [← hp]
      exact ((h p).1.2 r).2

variable [∀ r, Nonempty (Y r)]

/-- The minimum at `m` is the scalar minimum. A feasible column extends
to an array by setting each other column to zero. -/
theorem forestBound_eq_scalar (hc : ∀ m, Countable (Iio (a m)))
    (hH : ∀ r y, H r y y) (m : M) (U : Set N) :
    forestBound a L F S T H m U =
      Chapter1.minResidual (forestScalarAdmissible a L F S T H m) (a m) U := by
  classical
  have he : (fun v => ∃ j, forestAdmissible a L F S T H j ∧ j m = v) =
      forestScalarAdmissible a L F S T H m := by
    funext v
    apply propext
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact (forestAdmissible_iff_scalar a L F S T H hc j).mp hj m
    · intro hv
      let j := fun p => if p = m then v else fun _ => 0
      refine ⟨j,(forestAdmissible_iff_scalar a L F S T H hc j).mpr ?_,ite_eq_left rfl⟩
      intro p
      by_cases hp : p = m
      · subst p
        simpa only [j, ite_eq_left rfl] using hv
      · dsimp only [j]
        rw [ite_eq_right hp]
        refine ⟨⟨fun _ => zero_le, ?_⟩, Chapter1.cut_zero _⟩
        intro r
        rw [Chapter1.cut_zero, Chapter1.cut_zero, Chapter1.tail, Ordinal.sub_self]
        exact BankSharpness.allowedLengths_zero L (a p) H hH r
  unfold forestBound
  rw [he]

/-- Apply Theorem 1.4.1 to each scalar system. The new zero bound has a
maximum, so it creates no additional exceptional observed set. -/
theorem forest_simultaneous_attainment (hc : ∀ m, Countable (Iio (a m)))
    (hH : ∀ r y, H r y y)
    (hcount : ∀ m, (Chapter1.noMaxTargets T (BankSharpness.allowedLengths L (a m) H)).Countable) :
    ∃ j, forestAdmissible a L F S T H j ∧ ∀ m U,
      Chapter1.tail (a m) (Chapter1.cut (j m) U) = forestBound a L F S T H m U := by
  have column (m : M) : ∃ v, forestScalarAdmissible a L F S T H m v ∧ ∀ U,
      Chapter1.tail (a m) (Chapter1.cut v U) = forestBound a L F S T H m U := by
    let V := {i | m ∉ F i}
    let allowed := BankSharpness.allowedLengths L (a m) H
    let B := Chapter1.capLengths allowed 0
    have he : Chapter1.intervalAdmissible (a m) (Chapter1.capSources S)
        (Chapter1.capTargets T V) B = forestScalarAdmissible a L F S T H m := by
      funext v
      apply propext
      unfold B
      rw [Chapter1.cap_system_iff]
      exact and_congr_right fun _ => ⟨fun h => le_antisymm h zero_le, fun h => h.le⟩
    have hd (r : R ⊕ Unit) {s t} (hst : s ≤ t) (ht : B r t) : B r s := by
      cases r with
      | inl r => exact BankSharpness.allowedLengths_down L (hc m) H r hst ht
      | inr _ => exact hst.trans ht
    have hz (r : R ⊕ Unit) : B r 0 := by
      cases r with
      | inl r => exact BankSharpness.allowedLengths_zero L (a m) H hH r
      | inr _ => exact le_rfl
    have hcnt : (Chapter1.noMaxTargets (Chapter1.capTargets T V) B).Countable := by
      apply (hcount m).mono
      rintro A ⟨r | _,hn,hr⟩
      · exact ⟨r,hn,hr⟩
      · exact (hn ⟨0,le_rfl,fun _ h => h⟩).elim
    have hcard := Cardinal.mk_le_aleph0_iff.mpr (hc m)
    rw [Cardinal.mk_Iio_ordinal, Cardinal.lift_le_aleph0] at hcard
    have h := Chapter1.simultaneousAttainmentOfCountableTargets (a m) hcard
      (Chapter1.capSources S) (Chapter1.capTargets T V) B hd hz hcnt
    rw [he] at h
    obtain ⟨v,hv,hbest⟩ := h
    exact ⟨v,hv,fun U => (hbest U).trans (forestBound_eq_scalar a L F S T H hc hH m U).symm⟩
  choose j hj hbest using column
  exact ⟨j,(forestAdmissible_iff_scalar a L F S T H hc j).mpr hj,hbest⟩

end
end InvariantsUniversality.Chapter4.Interval

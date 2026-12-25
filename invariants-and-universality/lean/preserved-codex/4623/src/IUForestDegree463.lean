import IUPrintedIntervalDegrees
import IUOrdinalConditionalSpine

/-! The product identity in the proof of Corollary 4.6.3 (tf:forestbounds).
The interval of length zero has a singleton representative. -/

universe u v
namespace InvariantsUniversality.Chapter4.Interval
open Set Function Order
noncomputable section

variable {M : Type v}

abbrev ForestSource (L : LadderSystem.{u}) (b : M → Ordinal.{u}) :=
  ∀ m, (IntervalCode L (b m)).carrier

def forestSourceRel (L : LadderSystem.{u}) (b : M → Ordinal.{u})
    (x y : ForestSource L b) : Prop :=
  ∀ m, (IntervalCode L (b m)).rel (x m) (y m)

/-- Vary just one factor and fix all other source coordinates. -/
theorem forestSource_coordinate (L : LadderSystem.{u}) (b : M → Ordinal.{u}) (m : M) :
    ∃ f : (IntervalCode L (b m)).carrier → ForestSource L b,
      Measurable f ∧ (∀ x, f x m = x) ∧
      ∀ x y, (IntervalCode L (b m)).rel x y ↔ forestSourceRel L b (f x) (f y) := by
  classical
  let p : ForestSource L b := fun k => (IntervalCode L (b k)).point
  refine ⟨update p m, measurable_update p, fun x => update_self m x p, fun x y => ?_⟩
  constructor
  · intro h k
    by_cases he : k = m
    · subst k
      simpa only [update_self] using h
    · rw [update_of_ne he, update_of_ne he]
      exact (IntervalCode L (b k)).equiv.refl _
  · intro h
    simpa only [update_self] using h m

variable [Countable M]

theorem forest_countable_sup (b : M → Ordinal.{u}) (hc : ∀ m, Countable (Iio (b m))) :
    Countable (Iio (⨆ m, b m)) := by
  apply countable_coe_iff.mpr
  refine (Set.countable_iUnion fun m => countable_coe_iff.mp (hc m)).mono ?_
  exact fun _ hx => mem_iUnion.mpr (Ordinal.lt_iSup_iff.mp hx)

/-- For an unattained supremum, take a cofinal subsequence above the
successive ladder entries. Each entry is placed in a distinct factor. -/
private theorem forest_ladder_slots (b : M → Ordinal.{u})
    (hlt : ∀ m, b m < iSup b) (d : ℕ → Iio (iSup b)) :
    ∃ e : ℕ → M, Injective e ∧ ∀ n, (d n).1 < b (e n) := by
  have above (t : Ordinal.{u}) (ht : t < iSup b) : ∃ m, t < b m :=
    Ordinal.lt_iSup_iff.mp ht
  choose pick hpick using above
  let e : ℕ → M := Nat.rec (motive := fun _ => M) (pick _ (d 0).2)
    (fun n m => pick _ (max_lt (hlt m) (d (n+1)).2))
  have step (n : ℕ) : max (b (e n)) (d (n+1)).1 < b (e (n+1)) :=
    hpick _ (max_lt (hlt (e n)) (d (n+1)).2)
  have inc : StrictMono (b ∘ e) :=
    strictMono_nat_of_lt_succ fun n => (le_max_left _ _).trans_lt (step n)
  refine ⟨e, fun _ _ h => inc.injective (congrArg b h), ?_⟩
  rintro (_ | n)
  · exact hpick _ (d 0).2
  · exact (le_max_right _ _).trans_lt (step n)

/-- The interval product has the exact degree of the supremum of the
lengths. The upper reduction uses the public countable tagging theorem.
For the converse, use a maximal factor or the limit ladder. -/
theorem forest_interval_product_degree [Nonempty M] (L : LadderSystem.{u})
    (b : M → Ordinal.{u}) (hc : ∀ m, Countable (Iio (b m))) :
    Chapter1.Reduces (forestSourceRel L b) (IntervalCode L (⨆ m, b m)).rel ∧
      Chapter1.Reduces (IntervalCode L (⨆ m, b m)).rel (forestSourceRel L b) := by
  have hsup := forest_countable_sup b hc
  constructor
  · obtain ⟨e, he⟩ := exists_surjective_nat M
    have hen : Chapter1.Reduces (forestSourceRel L b)
        (Product fun n => IntervalCode L (b (e n))).rel := by
      refine ⟨fun x n => x (e n), measurable_pi_iff.mpr fun n => measurable_pi_apply (e n),
        fun x y => ⟨fun h n => h (e n), fun h m => ?_⟩⟩
      obtain ⟨n, rfl⟩ := he m
      exact h n
    have hab : Absorbs (IntervalCode L (iSup b)) := by
      by_cases hz : iSup b = 0
      · rw [IntervalCode, ite_eq_left hz]
        exact ⟨fun _ => (), measurable_const, fun _ _ => ⟨fun _ => trivial, fun _ _ => trivial⟩⟩
      · rw [IntervalCode, ite_eq_right hz]
        exact fsAbsorbs L _
    exact hen.trans ((product_reduces _ (fun _ => IntervalCode L (iSup b))
      (fun n => intervalCodeMono L hsup (Ordinal.le_iSup b (e n)))).trans hab)
  · by_cases hm : ∃ m, b m = iSup b
    · obtain ⟨m, he⟩ := hm
      obtain ⟨f, hf, _, hr⟩ := forestSource_coordinate L b m
      rw [← he]
      exact ⟨f, hf, hr⟩
    push Not at hm
    have hlt (m : M) := (Ordinal.le_iSup b m).lt_of_ne (hm m)
    have hn : iSup b ≠ 0 := ne_of_gt (zero_le.trans_lt (hlt (Classical.arbitrary M)))
    have hlim : IsSuccLimit (iSup b) := by
      rw [Ordinal.isSuccLimit_iff, isSuccPrelimit_iff_succ_lt]
      exact ⟨hn, fun _ h => Ordinal.succ_lt_iSup_of_ne_iSup hm h⟩
    let d := L.stages (iSup b) hlim
    obtain ⟨s, hs, hslot⟩ := forest_ladder_slots b hlt d
    let _ : Infinite M := Infinite.of_injective s hs
    obtain ⟨e⟩ : Nonempty (ℕ ≃ M) := nonempty_equiv_of_countable
    let A (n : ℕ) := FS L (d n).1
    let B (n : ℕ) := IntervalCode L (b (e n))
    have nred (n : ℕ) : Reduces (A n) (B (e.symm (s n))) := by
      have hn' := ne_of_gt (zero_le.trans_lt (hslot n))
      unfold B
      rw [e.apply_symm_apply, IntervalCode, ite_eq_right hn']
      exact fsMono L _ (hc (s n)) _ (hslot n).le
    have scattered := scatterProduct A B (e.symm ∘ s) (e.symm.injective.comp hs) nred
    have back : Chapter1.Reduces (Product B).rel (forestSourceRel L b) := by
      let X := fun m => (IntervalCode L (b m)).carrier
      refine ⟨Equiv.piCongrLeft X e, measurable_piCongrLeft e, fun x y => ?_⟩
      constructor
      · intro h m
        obtain ⟨n, rfl⟩ := e.surjective m
        rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]
        exact h n
      · intro h n
        simpa only [Equiv.piCongrLeft_apply_apply] using h (e n)
    rw [IntervalCode, ite_eq_right hn, fs_limit L hlim]
    exact Chapter1.Reduces.trans scattered back

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.forestSource_coordinate
#print axioms InvariantsUniversality.Chapter4.Interval.forest_countable_sup
#print axioms InvariantsUniversality.Chapter4.Interval.forest_interval_product_degree

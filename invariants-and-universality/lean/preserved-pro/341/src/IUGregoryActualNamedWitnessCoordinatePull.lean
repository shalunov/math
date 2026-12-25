import IUGregoryActualNamedClosedWitnessCore

namespace InvariantsUniversality.GregoryCollapse.NamedClosedWitness
open Set Function
open InvariantsUniversality.GregoryFragment InvariantsUniversality.HomogeneousHost
open InvariantsUniversality.OpenJoining1042.RawGuard
open scoped Classical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Pull one actual digit per output row through a fixed address,
then relabel its natural value. Different output values are disjoint
unions of the same original Boolean partition. -/
def coordinateWitnessPull (W : DigitPartition B) (slot : ℕ→ℕ) (atDigit : ℕ→ℕ→ℕ) :
    DigitPartition B where
  digit i d := ⨆ k : {k : ℕ // atDigit i k=d},W.digit (slot i) k.val
  total := by
    intro i
    rw [←W.total (slot i)]
    apply le_antisymm
    · exact iSup_le fun d=>iSup_le fun k=>le_iSup (W.digit (slot i)) k.val
    · apply iSup_le
      intro k
      exact le_iSup_of_le (atDigit i k)
        (le_iSup (fun j : {j : ℕ // atDigit i j=atDigit i k}=>W.digit (slot i) j.val) ⟨k,rfl⟩)
  unique := by
    intro i d e ne
    apply disjoint_iff_inf_le.mpr
    rw [inf_iSup_eq]
    apply iSup_le
    intro l
    rw [iSup_inf_eq]
    apply iSup_le
    intro k
    exact disjoint_iff_inf_le.mp (W.unique (slot i) k.val l.val
      (fun same=>ne (k.property.symm.trans ((congrArg (atDigit i) same).trans l.property))))

def digitRowCovers (W : DigitPartition B) : Set (Set B) :=
  range (fun i=>range (W.digit i))

theorem digitRowCovers_countable (W : DigitPartition B) : (digitRowCovers W).Countable :=
  countable_range _

theorem digitRowCovers_top (W : DigitPartition B) :
    ∀ S∈digitRowCovers W,sSup S=⊤ := by
  rintro _ ⟨i,rfl⟩
  rw [sSup_range]
  exact W.total i

theorem digitRow_hit (W : DigitPartition B) (R : BooleanRead B)
    (hR : R.respects (digitRowCovers W)) (i : ℕ) :
    ∃ k,W.digit i k∈R.yes := by
  obtain ⟨_,⟨k,rfl⟩,hk⟩ := hR _ (mem_range_self i)
  exact ⟨k,hk⟩

theorem joinedWitness_even_read (V : ℕ→ℕ→B) (W : DigitPartition B) (R : BooleanRead B) :
    evenRead (booleanReadEnumeration R (joinedWitnessName V W))=booleanReadEnumeration R V := by
  funext i k
  change decide (joinedWitnessName V W (2*i) k∈R.yes)=decide (V i k∈R.yes)
  rw [joinedWitnessName_even]

theorem joinedWitness_odd_read_exact (V : ℕ→ℕ→B) (W : DigitPartition B) (R : BooleanRead B)
    {i k : ℕ} (hit : W.digit i k∈R.yes) :
    decodeJoinedWitness (oddRead (booleanReadEnumeration R (joinedWitnessName V W))) i=k := by
  let p := oddRead (booleanReadEnumeration R (joinedWitnessName V W))
  have read (j : ℕ) : p i j=true↔W.digit i j∈R.yes := by
    change (decide (joinedWitnessName V W (2*i+1) j∈R.yes)=true)↔_
    rw [joinedWitnessName_odd,decide_eq_true_eq]
  apply decodeJoinedWitness_exact p i k ((read k).mpr hit)
  intro j yes
  by_contra ne
  exact R.zero ((disjoint_iff.mp (W.unique i j k ne)) ▸ R.meet ((read j).mp yes) hit)

theorem joinedWitness_odd_read_coordinatePull (V : ℕ→ℕ→B) (W : DigitPartition B)
    (R : BooleanRead B) (hR : R.respects (digitRowCovers W))
    (slot : ℕ→ℕ) (atDigit : ℕ→ℕ→ℕ) (i : ℕ) :
    decodeJoinedWitness
        (oddRead (booleanReadEnumeration R (joinedWitnessName V (coordinateWitnessPull W slot atDigit)))) i=
      atDigit i (decodeJoinedWitness (oddRead (booleanReadEnumeration R (joinedWitnessName V W))) (slot i)) := by
  obtain ⟨k,hk⟩ := digitRow_hit W R hR (slot i)
  have newHit : (coordinateWitnessPull W slot atDigit).digit i (atDigit i k)∈R.yes :=
    R.up hk (le_iSup (fun l : {l : ℕ // atDigit i l=atDigit i k}=>W.digit (slot i) l.val) ⟨k,rfl⟩)
  rw [joinedWitness_odd_read_exact V _ R newHit,joinedWitness_odd_read_exact V W R hk]

end InvariantsUniversality.GregoryCollapse.NamedClosedWitness

#print axioms InvariantsUniversality.GregoryCollapse.NamedClosedWitness.joinedWitness_odd_read_coordinatePull

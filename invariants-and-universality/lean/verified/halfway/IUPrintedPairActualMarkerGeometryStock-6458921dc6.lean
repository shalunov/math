import IUPrintedPairAddressParentRecordStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)

/-- A marker continuation is the zero fork under a nonempty all-old
word followed by literal old zero digits. Other descendants of the
same fork are not marker slots and may carry independent local
filler tags. -/
def PrintedPairMarkerWord {n : ℕ} (f : Fin n→ℕ) : Prop :=
  ∃ j : Fin n,0<j.1 ∧ f j=boolProdNatEquivNat (true,0) ∧
    (∀ k : Fin n,k.1<j.1 → (boolProdNatEquivNat.symm (f k)).1=false) ∧
    (∀ k : Fin n,j.1<k.1 → f k=boolProdNatEquivNat (false,0))

theorem printedPairMarkerWord_snoc {n : ℕ} (f : Fin n→ℕ) (d : ℕ) :
    PrintedPairMarkerWord (Fin.snoc f d) ↔
      (0<n ∧ (∀ k : Fin n,(boolProdNatEquivNat.symm (f k)).1=false) ∧
        d=boolProdNatEquivNat (true,0)) ∨
      (PrintedPairMarkerWord f ∧ d=boolProdNatEquivNat (false,0)) := by
  constructor
  · rintro ⟨j,hj,hd,hPre,hPost⟩
    revert hj hd hPre hPost
    refine Fin.lastCases ?_ ?_ j
    · intro hj hd hPre _
      rw [Fin.snoc_last] at hd
      refine Or.inl ⟨hj,?_,hd⟩
      intro k
      simpa only [Fin.snoc_castSucc] using hPre k.castSucc k.2
    · intro i hi hd hPre hPost
      rw [Fin.snoc_castSucc] at hd
      refine Or.inr ⟨⟨i,hi,hd,?_,?_⟩,?_⟩
      · intro k hk
        simpa only [Fin.snoc_castSucc] using hPre k.castSucc hk
      · intro k hk
        simpa only [Fin.snoc_castSucc] using hPost k.castSucc hk
      · simpa only [Fin.snoc_last] using hPost (Fin.last n) i.2
  · rintro (⟨hn,hPre,rfl⟩|⟨⟨j,hj,hd,hPre,hPost⟩,rfl⟩)
    · refine ⟨Fin.last n,hn,Fin.snoc_last _ _,?_,?_⟩
      · intro k
        refine Fin.lastCases ?_ ?_ k
        · intro h
          exact (lt_irrefl _ h).elim
        · intro i _
          simpa only [Fin.snoc_castSucc] using hPre i
      · intro k hk
        exact (not_lt_of_ge (Nat.lt_succ_iff.mp k.2) hk).elim
    · refine ⟨j.castSucc,hj,by simpa only [Fin.snoc_castSucc] using hd,?_,?_⟩
      · intro k
        refine Fin.lastCases ?_ ?_ k
        · intro hk
          exact ((Nat.not_lt_of_ge j.2.le) hk).elim
        · intro i hi
          simpa only [Fin.snoc_castSucc] using hPre i hi
      · intro k
        refine Fin.lastCases ?_ ?_ k
        · intro _
          rw [Fin.snoc_last]
        · intro i hi
          simpa only [Fin.snoc_castSucc] using hPost i hi

def printedPairActualMarkerSlot (r : Rank a) (i : ℕ) : Prop :=
  ∃ o : Occurrence L r,PrintedPairMarkerWord ((S.words o.limit o.index).symm i)

theorem printedPairActualMarkerSlot_broad (r : Rank a) (i : ℕ)
    (h : printedPairActualMarkerSlot S r i) : printedPairAfterZeroFork S r i := by
  obtain ⟨o,j,hj,hd,hPre,_⟩ := h
  exact ⟨o,j,hj,hd,hPre⟩

theorem printedPairActualMarkerSlot_at (r : Rank a) (o : Occurrence L r) (i : ℕ) :
    printedPairActualMarkerSlot S r i ↔ PrintedPairMarkerWord ((S.words o.limit o.index).symm i) := by
  constructor
  · rintro ⟨o',h⟩
    rwa [←(S.occurrenceSubsingleton r).elim o' o]
  · exact fun h=>⟨o,h⟩

theorem printedPairActualMarkerSlot_on_marker_rung (r : Rank a) (hr : IsSuccLimit r.1)
    (n : ℕ) (p : PrintedPairFiniteWord) (hn : p.1+1≤n) :
    printedPairActualMarkerSlot S (scheduleLadder L r hr n).1
      (prefixRead n (S.words r n) (printedPairAddressMarkerPath p)) := by
  let o : Occurrence L (scheduleLadder L r hr n).1 := ⟨r,hr,n,rfl⟩
  let j : Fin (o.index+1) := ⟨p.1+1,Nat.lt_succ_of_le hn⟩
  refine ⟨o,j,Nat.zero_lt_succ _,?_,?_,?_⟩
  · change (S.words r n).symm (S.words r n (fun k=>printedPairAddressMarkerPath p k.1))
      ⟨p.1+1,Nat.lt_succ_of_le hn⟩=_
    rw [Equiv.symm_apply_apply]
    simp [printedPairAddressMarkerPath]
  · intro k hk
    change (boolProdNatEquivNat.symm ((S.words r n).symm
      (S.words r n (fun m=>printedPairAddressMarkerPath p m.1)) k)).1=false
    rw [Equiv.symm_apply_apply]
    have hlt : k.1<p.1+1 := hk
    simp only [printedPairAddressMarkerPath,dite_eq_left hlt,Equiv.symm_apply_apply]
  · intro k hk
    change (S.words r n).symm (S.words r n (fun m=>printedPairAddressMarkerPath p m.1)) k=_
    rw [Equiv.symm_apply_apply]
    have hlt : p.1+1<k.1 := hk
    simp only [printedPairAddressMarkerPath,dite_eq_right (not_lt_of_ge hlt.le),
      ite_eq_right (ne_of_gt hlt)]

/-- The true marker child is unique over any physical address parent.
It is born by a fixed fork or continued by a fixed zero, never both. -/
theorem printedPairMarkerWord_snoc_unique {n : ℕ} (f : Fin n→ℕ) (d e : ℕ)
    (h : PrintedPairMarkerWord (Fin.snoc f d)) (h' : PrintedPairMarkerWord (Fin.snoc f e)) : d=e := by
  have H : PrintedPairMarkerWord f→¬ (∀ k : Fin n,(boolProdNatEquivNat.symm (f k)).1=false) := by
    rintro ⟨j,_,h,_,_⟩ hAll
    have h' := hAll j
    rw [h,Equiv.symm_apply_apply] at h'
    contradiction
  rcases (printedPairMarkerWord_snoc f d).mp h with ⟨_,hAll,rfl⟩|⟨hM,rfl⟩ <;>
    rcases (printedPairMarkerWord_snoc f e).mp h' with ⟨_,hAll',rfl⟩|⟨hM',rfl⟩
  · rfl
  · exact (H hM' hAll).elim
  · exact (H hM hAll').elim
  · rfl

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairActualMarkerSlot_on_marker_rung
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairMarkerWord_snoc_unique

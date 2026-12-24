import IUPrintedPairActualMarkerGeometryStock
import IUPrintedPairUpperSeparatorSlotsStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Order Equiv Function Set
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

variable {a : Ordinal.{u}} {L : LadderSystem.{u}} (S : PrintedSchedule L a)

def printedPairAddressChild (t : Rank a) (n p d : ℕ) : ℕ :=
  S.words t (n+1) (Fin.snoc ((S.words t n).symm p) d)

private theorem pairAddressWord_init (t : Rank a) (n p d : ℕ) :
    Fin.init ((S.words t (n+1)).symm (printedPairAddressChild S t n p d))=
      (S.words t n).symm p := by
  rw [printedPairAddressChild,Equiv.symm_apply_apply,Fin.init_snoc]

private theorem pairAddressWord_last (t : Rank a) (n p d : ℕ) :
    (S.words t (n+1)).symm (printedPairAddressChild S t n p d) (Fin.last (n+1))=d := by
  rw [printedPairAddressChild,Equiv.symm_apply_apply,Fin.snoc_last]

theorem printedPairAddressChild_inj (t : Rank a) (n p q d e : ℕ) :
    printedPairAddressChild S t n p d=printedPairAddressChild S t n q e ↔ p=q ∧ d=e := by
  constructor
  · intro h
    have h' := pairAddressWord_init S t n q e
    have h'' := pairAddressWord_last S t n q e
    rw [←h,pairAddressWord_init] at h'
    rw [←h,pairAddressWord_last] at h''
    exact ⟨(S.words t n).symm.injective h',h''⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem printedPairAddressChild_surj (t : Rank a) (n i : ℕ) :
    ∃ p d,printedPairAddressChild S t n p d=i := by
  let f := (S.words t (n+1)).symm i
  refine ⟨S.words t n (Fin.init f),f (Fin.last (n+1)),?_⟩
  rw [printedPairAddressChild,Equiv.symm_apply_apply,Fin.snoc_init_self]
  exact (S.words t (n+1)).apply_symm_apply i

theorem printedPairAddressChild_parent (t : Rank a) (ht : IsSuccLimit t.1)
    (n : ℕ) (k : ParentSpec (scheduleLadder L t ht (n+1)).1)
    (h : (scheduleNode S (scheduleLadder L t ht (n+1)).1).parent=some k) (p d : ℕ) :
    k.rank.1=(scheduleLadder L t ht n).1 ∧
    k.parent (printedPairAddressChild S t n p d)=p := by
  obtain ⟨H,hR⟩ := scheduleNode_limitLater S t ht n
  let K : ParentSpec (scheduleLadder L t ht (n+1)).1 :=
    ⟨⟨(scheduleLadder L t ht n).1,H⟩,fun j=>S.words t n (Fin.init ((S.words t (n+1)).symm j))⟩
  have HK : K=k := Option.some.inj
    ((congrArg NodeChart.parent hR).symm.trans h)
  subst k
  refine ⟨rfl,?_⟩
  change S.words t n (Fin.init ((S.words t (n+1)).symm (printedPairAddressChild S t n p d)))=p
  rw [pairAddressWord_init,Equiv.apply_symm_apply]

private theorem addressOldWord_range {n : ℕ} (f : Fin n→ℕ) :
    (∃ f',f=printedPairAddressOldWord f') ↔
    ∀ k,(boolProdNatEquivNat.symm (f k)).1=false := by
  constructor
  · rintro ⟨f',rfl⟩ k
    simp [printedPairAddressOldWord]
  · intro h
    refine ⟨fun k=>(boolProdNatEquivNat.symm (f k)).2,?_⟩
    funext k
    apply boolProdNatEquivNat.symm.injective
    rw [printedPairAddressOldWord,Equiv.symm_apply_apply]
    exact Prod.ext (h k) rfl

private theorem addressOldSlot_range (t : Rank a) (n p : ℕ) :
    (∃ i,p=printedPairAddressOldSlot S t n i) ↔
      ∀ k,(boolProdNatEquivNat.symm ((S.words t n).symm p k)).1=false := by
  rw [←addressOldWord_range]
  exact ⟨fun ⟨i,h⟩=>⟨(S.words t n).symm i,by rw [h,printedPairAddressOldSlot,Equiv.symm_apply_apply]⟩,
    fun ⟨f,h⟩=>⟨S.words t n f, by
      apply (S.words t n).symm.injective
      rw [printedPairAddressOldSlot,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
      exact h⟩⟩

theorem printedPairAddressChild_is_old (t : Rank a) (n p d : ℕ) :
    (∃ i,printedPairAddressChild S t n p d=printedPairAddressOldSlot S t (n+1) i) ↔
    (∃ i,p=printedPairAddressOldSlot S t n i) ∧ (boolProdNatEquivNat.symm d).1=false := by
  rw [addressOldSlot_range,addressOldSlot_range,printedPairAddressChild,Equiv.symm_apply_apply]
  constructor
  · intro h
    exact ⟨fun i=>by simpa only [Fin.snoc_castSucc] using h i.castSucc,
      by simpa only [Fin.snoc_last] using h (Fin.last (n+1))⟩
  · rintro ⟨hParent,hDigit⟩ j
    refine Fin.lastCases ?_ ?_ j
    · simpa only [Fin.snoc_last] using hDigit
    · intro i
      simpa only [Fin.snoc_castSucc] using hParent i

theorem printedPairAddressChild_is_control (t : Rank a) (n p d i : ℕ) :
    printedPairAddressChild S t n p d=printedPairAddressFixedControlSlot S t (n+1) i ↔
    p=printedPairAddressFixedControlSlot S t n i ∧ d=boolProdNatEquivNat (false,0) := by
  have H : printedPairAddressFixedControlSlot S t (n+1) i=
      printedPairAddressChild S t n (printedPairAddressFixedControlSlot S t n i) (boolProdNatEquivNat (false,0)) := by
    unfold printedPairAddressChild printedPairAddressFixedControlSlot prefixRead
    rw [Equiv.symm_apply_apply]
    apply congrArg (S.words t (n+1))
    funext j
    refine Fin.lastCases ?_ ?_ j
    · rw [Fin.snoc_last]
      rfl
    · intro k
      rw [Fin.snoc_castSucc]
      rfl
  rw [H]
  exact printedPairAddressChild_inj S t n p _ d _

theorem printedPairAddressChild_is_separator (t : Rank a) (n p d i : ℕ) :
    printedPairAddressChild S t n p d=printedPairUpperSeparatorAddressSlot S t (n+1) i ↔
    p=printedPairAddressFixedControlSlot S t n 0 ∧ d=printedPairAddressSeparatorDigit i := by
  have H : printedPairUpperSeparatorAddressSlot S t (n+1) i=
      printedPairAddressChild S t n (printedPairAddressFixedControlSlot S t n 0) (printedPairAddressSeparatorDigit i) := by
    unfold printedPairAddressChild printedPairUpperSeparatorAddressSlot printedPairAddressFixedControlSlot prefixRead
    rw [Equiv.symm_apply_apply]
    rfl
  rw [H]
  exact printedPairAddressChild_inj S t n p _ d _

theorem printedPairAddressChild_is_marker (t : Rank a) (ht : IsSuccLimit t.1)
    (n p d : ℕ) :
    printedPairActualMarkerSlot S (scheduleLadder L t ht (n+1)).1
      (printedPairAddressChild S t n p d) ↔
    ((∃ i,p=printedPairAddressOldSlot S t n i) ∧ d=boolProdNatEquivNat (true,0)) ∨
    (printedPairActualMarkerSlot S (scheduleLadder L t ht n).1 p ∧ d=boolProdNatEquivNat (false,0)) := by
  let o : Occurrence L (scheduleLadder L t ht (n+1)).1 := ⟨t,ht,n+1,rfl⟩
  let o' : Occurrence L (scheduleLadder L t ht n).1 := ⟨t,ht,n,rfl⟩
  rw [printedPairActualMarkerSlot_at S _ o,printedPairActualMarkerSlot_at S _ o']
  change PrintedPairMarkerWord ((S.words t (n+1)).symm (printedPairAddressChild S t n p d)) ↔ _
  rw [printedPairAddressChild,Equiv.symm_apply_apply,printedPairMarkerWord_snoc,addressOldSlot_range]
  exact or_congr ⟨fun h=>h.2,fun h=>⟨Nat.succ_pos _,h⟩⟩ Iff.rfl

theorem printedPairAddressChild_marker_unique (t : Rank a) (ht : IsSuccLimit t.1) (n p d e : ℕ)
    (h : printedPairActualMarkerSlot S (scheduleLadder L t ht (n+1)).1
      (printedPairAddressChild S t n p d))
    (h' : printedPairActualMarkerSlot S (scheduleLadder L t ht (n+1)).1
      (printedPairAddressChild S t n p e)) : d=e := by
  let o : Occurrence L (scheduleLadder L t ht (n+1)).1 := ⟨t,ht,n+1,rfl⟩
  rw [printedPairActualMarkerSlot_at S _ o] at h h'
  change PrintedPairMarkerWord ((S.words t (n+1)).symm (printedPairAddressChild S t n p d)) at h
  change PrintedPairMarkerWord ((S.words t (n+1)).symm (printedPairAddressChild S t n p e)) at h'
  rw [printedPairAddressChild,Equiv.symm_apply_apply] at h h'
  exact printedPairMarkerWord_snoc_unique _ _ _ h h'

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAddressChild_parent
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAddressChild_is_marker

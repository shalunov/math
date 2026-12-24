import IUHeadlineFiberCanonizationClosedStock
import Mathlib.Logic.Equiv.Nat

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Ordinal Equiv Function Order
open scoped Classical
noncomputable section

/-- The true address lane encodes a marker inserted strictly after its
finite source prefix. Original addressed paths use only the false
lane, not a marker chosen afresh in each coordinate. -/
def printedPairAddressActualPath (q : ℕ→ℕ) : ℕ→ℕ :=
  fun i=>boolProdNatEquivNat (false,q i)

def printedPairAddressMarkerPath : (Σ n : ℕ, Fin (n+1)→ℕ) → ℕ→ℕ :=
  fun p i => if h : i<p.1+1 then boolProdNatEquivNat (false,p.2 ⟨i,h⟩)
    else if i=p.1+1 then boolProdNatEquivNat (true,0) else boolProdNatEquivNat (false,0)

theorem printedPairAddressActualPath_injective : Injective printedPairAddressActualPath := by
  intro q q' e
  exact funext (fun i=>congrArg Prod.snd (boolProdNatEquivNat.injective (congrFun e i)))

theorem printedPairAddressMarkerPath_start (p : Σ n : ℕ, Fin (n+1)→ℕ) (i : ℕ) :
    (boolProdNatEquivNat.symm (printedPairAddressMarkerPath p i)).1=true ↔ i=p.1+1 := by
  by_cases h : i<p.1+1
  · simp [printedPairAddressMarkerPath,h,ne_of_lt h]
  · by_cases e : i=p.1+1 <;> simp [printedPairAddressMarkerPath,h,e]

theorem printedPairAddressMarkerPath_injective : Injective printedPairAddressMarkerPath := by
  rintro ⟨n,p⟩ ⟨m,p'⟩ e
  have hStart := (printedPairAddressMarkerPath_start ⟨n,p⟩ (n+1)).mpr rfl
  rw [e] at hStart
  have hLen := Nat.add_right_cancel ((printedPairAddressMarkerPath_start ⟨m,p'⟩ (n+1)).mp hStart)
  change n=m at hLen
  subst m
  congr
  funext i
  have h := congrFun e i.1
  simp only [printedPairAddressMarkerPath,dite_eq_left i.2] at h
  exact congrArg Prod.snd (boolProdNatEquivNat.injective h)

theorem printedPairAddressActualPath_ne_marker (q : ℕ→ℕ)
    (p : Σ n : ℕ, Fin (n+1)→ℕ) :
    printedPairAddressActualPath q≠printedPairAddressMarkerPath p := by
  intro e
  have h := (printedPairAddressMarkerPath_start p (p.1+1)).mpr rfl
  rw [←e] at h
  exact Bool.false_ne_true (by simpa only [printedPairAddressActualPath,Equiv.symm_apply_apply] using h)

/-- The newly tagged marker really passes through the actual-copy
version of its retained old prefix, at every rung of that prefix. -/
theorem printedPairAddressMarkerPath_on_prefix (p : Σ n : ℕ, Fin (n+1)→ℕ)
    (i : Fin (p.1+1)) :
    printedPairAddressMarkerPath p i.1=boolProdNatEquivNat (false,p.2 i) := by
  simp [printedPairAddressMarkerPath,i.2]

/-- Applied to either raw lane above, the *actual* nominated parent
of an addressed rung is its immediately preceding coded prefix.
This uses the published schedule's physical parent, not an
independent enumeration of marker rows for each depth. -/
theorem printedPairAddressPath_native_parent {a : Ordinal.{u}}
    {L : LadderSystem.{u}} (S : PrintedSchedule L a)
    (r : Rank a) (hr : IsSuccLimit r.1) (n : ℕ) (q : ℕ→ℕ) :
    ∃ (p : Before (scheduleLadder L r hr (n+1)).1)
      (k : ParentSpec (scheduleLadder L r hr (n+1)).1),
      p.1=(scheduleLadder L r hr n).1 ∧ k.rank=p ∧
      (scheduleNode S (scheduleLadder L r hr (n+1)).1).parent=some k ∧
      k.parent (prefixRead (n+1) (S.words r (n+1)) q)=prefixRead n (S.words r n) q := by
  obtain ⟨h,hs⟩ := scheduleNode_limitLater S r hr n
  let p : Before (scheduleLadder L r hr (n+1)).1 := ⟨(scheduleLadder L r hr n).1,h⟩
  let k : ParentSpec (scheduleLadder L r hr (n+1)).1 :=
    ⟨p,fun i => S.words r n (Fin.init ((S.words r (n+1)).symm i))⟩
  refine ⟨p,k,rfl,rfl,?_,?_⟩
  · rw [hs]
    rfl
  · change S.words r n (Fin.init ((S.words r (n+1)).symm
      (S.words r (n+1) (fun i=>q i.1))))=S.words r n (fun i=>q i.1)
    rw [Equiv.symm_apply_apply]
    rfl

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAddressMarkerPath_injective
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAddressPath_native_parent

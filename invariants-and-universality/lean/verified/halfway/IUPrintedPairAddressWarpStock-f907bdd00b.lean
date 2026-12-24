import IUPrintedPairAddressMarkerPathsStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Equiv Function Ordinal Order
open scoped Classical
noncomputable section

/-- Apply a child permutation on the original lane, and fix the
marker lane pointwise. -/
def printedPairAddressWarpDigit (e : ℕ≃ℕ) : ℕ≃ℕ :=
  boolProdNatEquivNat.symm.trans
    ((warpPair (Equiv.refl Bool) (fun b=>if b then Equiv.refl ℕ else e)).trans boolProdNatEquivNat)

@[simp] theorem printedPairAddressWarpDigit_actual (e : ℕ≃ℕ) (i : ℕ) :
    printedPairAddressWarpDigit e (boolProdNatEquivNat (false,i)) =
      boolProdNatEquivNat (false,e i) := by
  simp [printedPairAddressWarpDigit,warpPair]

@[simp] theorem printedPairAddressWarpDigit_marker (e : ℕ≃ℕ) (i : ℕ) :
    printedPairAddressWarpDigit e (boolProdNatEquivNat (true,i)) =
      boolProdNatEquivNat (true,i) := by
  simp [printedPairAddressWarpDigit,warpPair]

/-- The one rooted reindexing acts on original children before any
marker fork. After the first fork it fixes all additional digits,
while retaining the reindexed genuine initial tree. -/
def printedPairAddressWarp (g : ∀ n,Word n→ℕ≃ℕ) (n : ℕ) (p : Word n) : ℕ≃ℕ :=
  if ∀ i, (boolProdNatEquivNat.symm (p i)).1=false then
    printedPairAddressWarpDigit (g n (fun i=>(boolProdNatEquivNat.symm (p i)).2))
  else Equiv.refl _

theorem printedPairAddressWarp_read_actual (g : ∀ n,Word n→ℕ≃ℕ) (q : ℕ→ℕ) :
    pathWarp (printedPairAddressWarp g) (printedPairAddressActualPath q) =
      printedPairAddressActualPath (pathWarp g q) := by
  funext n
  have h : ∀ i : Fin n, (boolProdNatEquivNat.symm
      (pathPrefix n (printedPairAddressActualPath q) i)).1=false := by
    intro i
    simp [pathPrefix,printedPairAddressActualPath]
  have he : (fun i : Fin n=>(boolProdNatEquivNat.symm
      (pathPrefix n (printedPairAddressActualPath q) i)).2)=pathPrefix n q := by
    funext i
    simp [pathPrefix,printedPairAddressActualPath]
  change (printedPairAddressWarp g n (pathPrefix n (printedPairAddressActualPath q)))
    (boolProdNatEquivNat (false,q n))=boolProdNatEquivNat (false,pathWarp g q n)
  rw [printedPairAddressWarp,ite_eq_left h,he,printedPairAddressWarpDigit_actual]
  rfl

theorem printedPairAddressWarp_read_marker (g : ∀ n,Word n→ℕ≃ℕ)
    (p : Σ n : ℕ,Word (n+1)) :
    pathWarp (printedPairAddressWarp g) (printedPairAddressMarkerPath p) =
      printedPairAddressMarkerPath ⟨p.1,wordWarp g (p.1+1) p.2⟩ := by
  let q (i : ℕ) := if h : i<p.1+1 then p.2 ⟨i,h⟩ else 0
  have hq (i : Fin (p.1+1)) : q i=p.2 i := dite_eq_left i.2
  have hQ : pathPrefix (p.1+1) q=p.2 := funext hq
  have hG := pathWarp_prefix g q (p.1+1)
  rw [hQ] at hG
  funext n
  by_cases h : n<p.1+1
  · have e (i : Fin (n+1)) :
        printedPairAddressMarkerPath p i.1=printedPairAddressActualPath q i.1 := by
      have hi : i.1<p.1+1 := (Nat.lt_succ_iff.mp i.2).trans_lt h
      simp only [printedPairAddressMarkerPath,dite_eq_left hi,
        printedPairAddressActualPath,hq ⟨i.1,hi⟩]
    have eqPrefix : pathPrefix n (printedPairAddressMarkerPath p)=
        pathPrefix n (printedPairAddressActualPath q) :=
      funext fun i=>e ⟨i.1,i.2.trans (Nat.lt_succ_self _)⟩
    have eqLast : printedPairAddressMarkerPath p n=printedPairAddressActualPath q n := e (Fin.last n)
    change pathWarp (printedPairAddressWarp g) (printedPairAddressMarkerPath p) n=_
    change printedPairAddressWarp g n (pathPrefix n (printedPairAddressMarkerPath p))
      (printedPairAddressMarkerPath p n)=_
    rw [eqPrefix,eqLast]
    change pathWarp (printedPairAddressWarp g) (printedPairAddressActualPath q) n=_
    rw [printedPairAddressWarp_read_actual,printedPairAddressActualPath,printedPairAddressMarkerPath,dite_eq_left h]
    exact congrArg (fun v=>boolProdNatEquivNat (false,v)) (congrFun hG ⟨n,h⟩)
  · by_cases u : n=p.1+1
    · subst n
      have hLast : printedPairAddressMarkerPath p (p.1+1)=boolProdNatEquivNat (true,0) := by
        simp [printedPairAddressMarkerPath]
      change printedPairAddressWarp g (p.1+1) (pathPrefix (p.1+1) (printedPairAddressMarkerPath p))
        (printedPairAddressMarkerPath p (p.1+1))=_
      rw [hLast,printedPairAddressWarp]
      have hLast' : printedPairAddressMarkerPath ⟨p.1,wordWarp g (p.1+1) p.2⟩ (p.1+1)=
          boolProdNatEquivNat (true,0) := by simp [printedPairAddressMarkerPath]
      rw [hLast']
      split
      · exact printedPairAddressWarpDigit_marker _ _
      · rfl
    · have hn : p.1+1<n := lt_of_le_of_ne (le_of_not_gt h) (Ne.symm u)
      have hNot : ¬∀ i : Fin n,(boolProdNatEquivNat.symm
          (pathPrefix n (printedPairAddressMarkerPath p) i)).1=false := by
        intro z
        have hh := z ⟨p.1+1,hn⟩
        have hz := (printedPairAddressMarkerPath_start p (p.1+1)).mpr rfl
        exact Bool.false_ne_true (hh.symm.trans hz)
      change printedPairAddressWarp g n (pathPrefix n (printedPairAddressMarkerPath p))
        (printedPairAddressMarkerPath p n)=_
      rw [printedPairAddressWarp,ite_eq_right hNot,Equiv.refl_apply]
      simp [printedPairAddressMarkerPath,h,u]
      
/-- Witness this as the literal one coherent permutation on the
published addressed rosters, not unrelated maps on full paths. -/
theorem printedPairAddressWarp_native_prefix {a : Ordinal.{u}}
    {L : LadderSystem.{u}} (S : PrintedSchedule L a) (r : Rank a)
    (n : ℕ) (g : ∀ n,Word n→ℕ≃ℕ) (q : ℕ→ℕ) :
    let z := printedPairAddressWarp g
    prefixRead n (S.words r n) (pathWarp z q)=
      ((S.words r n).symm.trans ((wordWarp z (n+1)).trans (S.words r n)))
        (prefixRead n (S.words r n) q) := by
  simp only [prefixRead,Equiv.trans_apply,Equiv.symm_apply_apply]
  exact congrArg (S.words r n) (pathWarp_prefix (printedPairAddressWarp g) q (n+1))

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAddressWarp_read_actual
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAddressWarp_read_marker
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAddressWarp_native_prefix

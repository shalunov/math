import IUPrintedPairAddressWarpStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Equiv Function Ordinal Order
open scoped Classical
noncomputable section

/-- Control paths are in fixed disjoint branches at depth one, not
past any input-dependent finite prefix. The successor reserve can
still use later positive forks below original nodes. -/
def printedPairAddressControlPath (j : ℕ) : ℕ→ℕ
  | 0 => boolProdNatEquivNat (true,j+1)
  | _+1 => boolProdNatEquivNat (false,0)

theorem printedPairAddressControlPath_injective :
    Injective printedPairAddressControlPath := by
  intro i j h
  exact Nat.add_right_cancel
    (congrArg Prod.snd (boolProdNatEquivNat.injective (congrFun h 0)))

theorem printedPairAddressControlPath_ne_actual (i : ℕ) (q : ℕ→ℕ) :
    printedPairAddressControlPath i≠printedPairAddressActualPath q := by
  intro h
  exact (fun (e : true=false)=>Bool.false_ne_true e.symm)
    (congrArg Prod.fst (boolProdNatEquivNat.injective (congrFun h 0)))

theorem printedPairAddressControlPath_ne_marker
    (i : ℕ) (p : Σ n : ℕ,Word (n+1)) :
    printedPairAddressControlPath i≠printedPairAddressMarkerPath p := by
  intro h
  have e := congrFun h 0
  rw [printedPairAddressMarkerPath_on_prefix p ⟨0,Nat.zero_lt_succ p.1⟩] at e
  exact (fun (e : true=false)=>Bool.false_ne_true e.symm) (congrArg Prod.fst (boolProdNatEquivNat.injective e))

theorem printedPairAddressWarp_read_control (g : ∀ n,Word n→ℕ≃ℕ) (j : ℕ) :
    pathWarp (printedPairAddressWarp g) (printedPairAddressControlPath j) =
      printedPairAddressControlPath j := by
  funext n
  cases n with
  | zero =>
    change (printedPairAddressWarp g 0 (pathPrefix 0 (printedPairAddressControlPath j)))
      (boolProdNatEquivNat (true,j+1))=boolProdNatEquivNat (true,j+1)
    unfold printedPairAddressWarp
    split
    · exact printedPairAddressWarpDigit_marker _ _
    · rfl
  | succ n =>
    have hNot : ¬∀ i : Fin (n+1),(boolProdNatEquivNat.symm
        (pathPrefix (n+1) (printedPairAddressControlPath j) i)).1=false := by
      intro h
      exact (fun (e : true=false)=>Bool.false_ne_true e.symm) (by
        simpa only [pathPrefix,Fin.val_zero,printedPairAddressControlPath,Equiv.symm_apply_apply] using h 0)
    change (printedPairAddressWarp g (n+1) (pathPrefix (n+1) (printedPairAddressControlPath j)))
      (printedPairAddressControlPath j (n+1))=_
    rw [printedPairAddressWarp,ite_eq_right hNot,Equiv.refl_apply]

/-- The same infinite supply of pairwise distinct control owners is
visible at every actual addressed rung, and fixed by every extended
input reindexing. No payload equality has been assumed. -/
theorem printedPairAddressControl_native_rung {a : Ordinal.{u}}
    {L : LadderSystem.{u}} (S : PrintedSchedule L a) (r : Rank a)
    (n : ℕ) (g : ∀ n,Word n→ℕ≃ℕ) :
    let f j := prefixRead n (S.words r n) (printedPairAddressControlPath j)
    let E := (S.words r n).symm.trans ((wordWarp (printedPairAddressWarp g) (n+1)).trans (S.words r n))
    Injective f ∧ ∀ j,E (f j)=f j := by
  intro f E
  constructor
  · intro i j hij
    have eq := (S.words r n).injective hij
    exact Nat.add_right_cancel (congrArg Prod.snd (boolProdNatEquivNat.injective
      (congrFun eq (0 : Fin (n+1)))))
  · intro j
    have eq := printedPairAddressWarp_native_prefix S r n g (printedPairAddressControlPath j)
    dsimp only at eq
    rw [printedPairAddressWarp_read_control] at eq
    exact eq.symm

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAddressControl_native_rung

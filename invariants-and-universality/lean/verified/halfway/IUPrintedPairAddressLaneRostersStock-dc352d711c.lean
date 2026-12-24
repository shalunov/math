import IUPrintedPairAddressControlStock

universe u
namespace InvariantsUniversality.Chapter4.Interval
open Equiv Function Ordinal Order Set
open scoped Classical
noncomputable section

/-- Reserve true-even-positive children for separator values. True
zero is a finite-prefix fork, while the odd children at the root
are the input-independent control branches. -/
def printedPairAddressSeparatorDigit (i : ℕ) : ℕ :=
  boolProdNatEquivNat (true,2*i+2)

def printedPairAddressFixedControlPath (i : ℕ) : ℕ→ℕ :=
  printedPairAddressControlPath (2*i)

def printedPairAddressOldWord {n : ℕ} (q : Word n) : Word n :=
  fun i=>boolProdNatEquivNat (false,q i)

theorem printedPairAddressOldWord_injective {n : ℕ} :
    Injective (printedPairAddressOldWord (n:=n)) := by
  intro p q e
  funext i
  exact congrArg Prod.snd (boolProdNatEquivNat.injective (congrFun e i))

def printedPairAddressOldSlot {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (n : ℕ) (i : ℕ) : ℕ :=
  S.words r n (printedPairAddressOldWord ((S.words r n).symm i))

theorem printedPairAddressOldSlot_injective {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (n : ℕ) :
    Injective (printedPairAddressOldSlot S r n) :=
  (S.words r n).injective.comp
    (printedPairAddressOldWord_injective.comp (S.words r n).symm.injective)

def printedPairAddressSeparatorSlot {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (n : ℕ) (p : Word n) (j : ℕ) : ℕ :=
  S.words r n (Fin.snoc (printedPairAddressOldWord p) (printedPairAddressSeparatorDigit j))

def printedPairAddressForkSlot {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (n : ℕ) (p : Word n) : ℕ :=
  S.words r n (Fin.snoc (printedPairAddressOldWord p) (boolProdNatEquivNat (true,0)))

def printedPairAddressFixedControlSlot {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (n i : ℕ) : ℕ :=
  prefixRead n (S.words r n) (printedPairAddressFixedControlPath i)

theorem printedPairAddressSeparatorSlot_injective {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (n : ℕ) :
    Injective (fun z : Word n×ℕ=>printedPairAddressSeparatorSlot S r n z.1 z.2) := by
  intro z w h
  have he := (S.words r n).injective h
  have p := congrArg Fin.init he
  rw [Fin.init_snoc,Fin.init_snoc] at p
  have q := congrFun he (Fin.last n)
  simp only [Fin.snoc_last,printedPairAddressSeparatorDigit] at q
  have Q := congrArg Prod.snd (boolProdNatEquivNat.injective q)
  exact Prod.ext (printedPairAddressOldWord_injective p) (by omega)

theorem printedPairAddressForkSlot_injective {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (n : ℕ) :
    Injective (printedPairAddressForkSlot S r n) := by
  intro p q h
  have e := congrArg Fin.init ((S.words r n).injective h)
  rw [Fin.init_snoc,Fin.init_snoc] at e
  exact printedPairAddressOldWord_injective e

theorem printedPairAddress_actual_ne_separator {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (n i : ℕ) (p : Word n) (j : ℕ) :
    printedPairAddressOldSlot S r n i≠printedPairAddressSeparatorSlot S r n p j := by
  intro h
  have e := congrFun ((S.words r n).injective h) (Fin.last n)
  simp only [printedPairAddressOldWord,Fin.snoc_last,printedPairAddressSeparatorDigit] at e
  exact Bool.false_ne_true (congrArg Prod.fst (boolProdNatEquivNat.injective e))

theorem printedPairAddress_actual_ne_fork {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (n i : ℕ) (p : Word n) :
    printedPairAddressOldSlot S r n i≠printedPairAddressForkSlot S r n p := by
  intro h
  have e := congrFun ((S.words r n).injective h) (Fin.last n)
  simp only [printedPairAddressOldWord,Fin.snoc_last] at e
  exact Bool.false_ne_true (congrArg Prod.fst (boolProdNatEquivNat.injective e))

theorem printedPairAddress_separator_ne_fork {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (n : ℕ) (p q : Word n) (i : ℕ) :
    printedPairAddressSeparatorSlot S r n p i≠printedPairAddressForkSlot S r n q := by
  intro h
  have e := congrFun ((S.words r n).injective h) (Fin.last n)
  simp only [Fin.snoc_last,printedPairAddressSeparatorDigit] at e
  have e' := congrArg Prod.snd (boolProdNatEquivNat.injective e)
  change 2*i+2=0 at e'
  omega

theorem printedPairAddressFixedControlSlot_injective {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (n : ℕ) :
    Injective (printedPairAddressFixedControlSlot S r n) := by
  have H := (printedPairAddressControl_native_rung S r n (fun _ _=>Equiv.refl _)).1
  exact H.comp (fun _ _ h=>by omega)

theorem printedPairAddress_fixedControl_ne_actual {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (n i j : ℕ) :
    printedPairAddressFixedControlSlot S r n i≠printedPairAddressOldSlot S r n j := by
  intro h
  have e := congrFun ((S.words r n).injective h) (0 : Fin (n+1))
  change boolProdNatEquivNat (true,2*i+1)=boolProdNatEquivNat (false,((S.words r n).symm j) 0) at e
  exact Bool.false_ne_true (congrArg Prod.fst (boolProdNatEquivNat.injective e.symm))

theorem printedPairAddress_fixedControl_ne_separator {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (n i j : ℕ) (p : Word n) :
    printedPairAddressFixedControlSlot S r n i≠printedPairAddressSeparatorSlot S r n p j := by
  intro h
  have e := congrFun ((S.words r n).injective h) (0 : Fin (n+1))
  change boolProdNatEquivNat (true,2*i+1)=
    (@Fin.snoc n (fun _=>ℕ) (printedPairAddressOldWord p) (printedPairAddressSeparatorDigit j)) 0 at e
  cases n with
  | zero =>
    have hh : (0 : Fin 1)=Fin.last 0 := Subsingleton.elim _ _
    rw [hh,Fin.snoc_last] at e
    have q := congrArg Prod.snd (boolProdNatEquivNat.injective e)
    change 2*i+1=2*j+2 at q
    omega
  | succ n =>
    have hh : (0 : Fin (n+1+1))=Fin.castSucc (0 : Fin (n+1)) := rfl
    rw [hh,Fin.snoc_castSucc] at e
    exact Bool.false_ne_true (congrArg Prod.fst (boolProdNatEquivNat.injective e.symm))

theorem printedPairAddress_fixedControl_ne_fork {a : Ordinal.{u}} {L : LadderSystem.{u}}
    (S : PrintedSchedule L a) (r : Rank a) (n i : ℕ) (p : Word n) :
    printedPairAddressFixedControlSlot S r n i≠printedPairAddressForkSlot S r n p := by
  intro h
  have e := congrFun ((S.words r n).injective h) (0 : Fin (n+1))
  change boolProdNatEquivNat (true,2*i+1)=
    (@Fin.snoc n (fun _=>ℕ) (printedPairAddressOldWord p) (boolProdNatEquivNat (true,0))) 0 at e
  cases n with
  | zero =>
    have hh : (0 : Fin 1)=Fin.last 0 := Subsingleton.elim _ _
    rw [hh,Fin.snoc_last] at e
    have q := congrArg Prod.snd (boolProdNatEquivNat.injective e)
    change 2*i+1=0 at q
    omega
  | succ n =>
    have hh : (0 : Fin (n+1+1))=Fin.castSucc (0 : Fin (n+1)) := rfl
    rw [hh,Fin.snoc_castSucc] at e
    exact Bool.false_ne_true (congrArg Prod.fst (boolProdNatEquivNat.injective e.symm))

/-- All three addressed child readings use the actual predecessor in
the published schedule. For a separator the index records both the
old parent and the chosen old lower value. For a zero fork it records
the old parent of the finite-prefix marker; a fixed control never
leans on the old tree at any rung. -/
theorem printedPairAddress_lanes_native_parent {a : Ordinal.{u}}
    {L : LadderSystem.{u}} (S : PrintedSchedule L a) (r : Rank a)
    (hr : IsSuccLimit r.1) (n : ℕ) :
    ∃ k : ParentSpec (scheduleLadder L r hr (n+1)).1,
      k.rank.1=(scheduleLadder L r hr n).1 ∧
      (scheduleNode S (scheduleLadder L r hr (n+1)).1).parent=some k ∧
      (∀ i : ℕ,k.parent (printedPairAddressOldSlot S r (n+1) i)=
        printedPairAddressOldSlot S r n (S.words r n (Fin.init ((S.words r (n+1)).symm i)))) ∧
      (∀ p j,k.parent (printedPairAddressSeparatorSlot S r (n+1) p j)=
        S.words r n (printedPairAddressOldWord p)) ∧
      (∀ p,k.parent (printedPairAddressForkSlot S r (n+1) p)=
        S.words r n (printedPairAddressOldWord p)) ∧
      ∀ j,k.parent (printedPairAddressFixedControlSlot S r (n+1) j)=printedPairAddressFixedControlSlot S r n j := by
  obtain ⟨h,hs⟩ := scheduleNode_limitLater S r hr n
  let k : ParentSpec (scheduleLadder L r hr (n+1)).1 :=
    ⟨⟨(scheduleLadder L r hr n).1,h⟩,fun i=>S.words r n (Fin.init ((S.words r (n+1)).symm i))⟩
  have hParent (w : Word (n+1+1)) :
      k.parent (S.words r (n+1) w)=S.words r n (Fin.init w) := by
    change S.words r n (Fin.init ((S.words r (n+1)).symm (S.words r (n+1) w)))=_
    rw [Equiv.symm_apply_apply]
  refine ⟨k,rfl,?_,?_,?_,?_,?_⟩
  · rw [hs]
    rfl
  · intro i
    rw [printedPairAddressOldSlot,hParent,printedPairAddressOldSlot,Equiv.symm_apply_apply]
    rfl
  · intro p j
    rw [printedPairAddressSeparatorSlot,hParent,Fin.init_snoc]
  · intro p
    rw [printedPairAddressForkSlot,hParent,Fin.init_snoc]
  · intro j
    rw [printedPairAddressFixedControlSlot,prefixRead,hParent,printedPairAddressFixedControlSlot]
    rfl

end
end InvariantsUniversality.Chapter4.Interval

#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAddressSeparatorSlot_injective
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAddress_fixedControl_ne_separator
#print axioms InvariantsUniversality.Chapter4.Interval.printedPairAddress_lanes_native_parent

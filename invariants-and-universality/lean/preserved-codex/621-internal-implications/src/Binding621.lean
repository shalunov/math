import Link622
import IU611Borel

open IU16410
namespace IU621
universe u

/-- Precisely the direction left open by the upstream §6.1.1 package.
The input c uses graphs on the internal omega, as in the source module. -/
def HCForward (M : Sets.{u}) : Prop :=
  ∀ c q S, IU611.Cantor M c → IU611.Quotient M c q → IU611.SubHC M S →
    ¬ M.AtMost q S → IU611.Simultaneous M S

variable {M : Sets.{u}} [z : IU611.ZF M] {q k E S d p P K dP dK : M.obj}

theorem qhcOfForward (ad : IU611.AD M) (forward : HCForward M) : IU611.QHC M := by
  obtain ⟨c,r,w,hc,hr,hw,sub,no,ord,ww,obs⟩ := IU611.qhc_sharpness ad
  refine ⟨c,r,w,hc,hr,hw,sub,no,ord,ww,?_⟩
  intro s hs
  have one := forward c r s hc hr hs
  have two := IU611.qhc_two_to_three hw hs
  exact ⟨⟨one,fun v => obs s (two v)⟩,⟨two,fun v => one (obs s v)⟩⟩

theorem formulaMoving
    (ad : Formula.holds M.mem (IU611.F.params M) IU611.F.positiveDeterminacy)
    (Q : QuotientZero M q) (hr : Rows M k E) (hs : Family M k E S)
    (hd : Tagged M k E (Cantor M) d) (hp : Product M k (Cantor M) p)
    (move : M.AtMost d p) : ¬ M.AtMost q S :=
  hr.movingAD ((IU611.F.adPlusH M).mp ad).ad Q hs hd hp move

theorem categoryAD (ad : IU611.AD M) : Category M := by
  have h := from611 M
  obtain ⟨r,zero⟩ := h.zeroQuotient
  exact ⟨h.squareBP ad,fun _ _ _ _ =>
    (orderedAD ad zero).thinUnion h zero (perfectFusion M) (h.perfectSquares.coding h),
    perfectFusion M⟩

theorem Rows.perfectAD (hr : Rows M k E) (ad : IU611.AD M)
    (hs : Family M k E S) (hp : Product M k (Cantor M) p)
    (sel : Selection M S) : AllPerfect M k E p :=
  hr.preserve (from611 M) hs hp (categoryAD ad) sel

theorem selectorCardinality (ad : IU611.AD M) (hr : Rows M k E)
    (hs : Family M k E S) (hd : Tagged M k E (Cantor M) d)
    (hp : Product M k (Cantor M) p) (sel : Selection M S)
    (pp : Perfect M P) (pk : Perfect M K)
    (tp : Tagged M k E P dP) (tk : Tagged M k E K dK) :
    TaggedBij M dP p ∧ TaggedBij M dK p ∧ TaggedBij M dP d ∧
      TaggedBij M dK d ∧ M.Equinum dP d ∧ M.Equinum dK d := by
  have all := hr.perfectAD ad hs hp sel
  exact ⟨all _ pp _ tp,all _ pk _ tk,all.cardinality (from611 M) hd pp pk tp tk⟩

/-- Every arrow of the printed proof which does not use the missing
direction of the HC theorem. There is no additional category input. -/
theorem qsum_verified
    (ad : Formula.holds M.mem (IU611.F.params M) IU611.F.positiveDeterminacy)
    (Q : QuotientZero M q) (hr : Rows M k E) (hs : Family M k E S)
    (hd : Tagged M k E (Cantor M) d) (hp : Product M k (Cantor M) p) :
    (Classifiable M k E → ¬ M.AtMost q S) ∧
    (Selection M S → Classifiable M k E) ∧
    (Selection M S → AllPerfect M k E p) ∧
    (AllPerfect M k E p → M.AtMost d p) ∧
    (M.AtMost d p → ¬ M.AtMost q S) := by
  have h := from611 M
  have a := ((IU611.F.adPlusH M).mp ad).ad
  refine ⟨hr.omitAD a Q hs,hr.classify h hs,hr.perfectAD a hs hp,?_,
    formulaMoving ad Q hr hs hd hp⟩
  intro all
  obtain ⟨f,mf,fi,_⟩ := all _ h.perfect _ hd
  exact ⟨f,mf,fi⟩

/-- Interface for the literal whole upstream theorem. -/
theorem qsum_of_qhc
    (ad : Formula.holds M.mem (IU611.F.params M) IU611.F.positiveDeterminacy)
    (Q : QuotientZero M q) (hr : Rows M k E) (hs : Family M k E S)
    (hd : Tagged M k E (Cantor M) d) (hp : Product M k (Cantor M) p)
    (qhc : IU611.QHC M) : QSum M q k E S d p := by
  have h := from611 M
  have a := ((IU611.F.adPlusH M).mp ad).ad
  have full := qsum_from_ordered h Q hr hs hd hp (sharpBridge Q qhc)
    (orderedAD a Q) (h.squareBP a) (perfectFusion M) h.perfectSquares
  obtain ⟨one,two,three,four,orders,bad⟩ := full
  exact ⟨one,two,three,⟨four.mp,fun m => one.mpr (formulaMoving ad Q hr hs hd hp m)⟩,orders,bad⟩

/-- The remaining independent input is §6.1.1 (1) implies (2). -/
theorem qsum_reduction
    (ad : Formula.holds M.mem (IU611.F.params M) IU611.F.positiveDeterminacy)
    (Q : QuotientZero M q) (hr : Rows M k E) (hs : Family M k E S)
    (hd : Tagged M k E (Cantor M) d) (hp : Product M k (Cantor M) p)
    (forward : HCForward M) :
    (Classifiable M k E ↔ ¬ M.AtMost q S) ∧
    (Classifiable M k E ↔ Selection M S) ∧
    (Classifiable M k E ↔ AllPerfect M k E p) ∧
    (Classifiable M k E ↔ M.AtMost d p) ∧
    (Classifiable M k E → Orders M S) ∧
    (¬ Classifiable M k E →
      ∃ i r, M.mem i k ∧ Row M E i r ∧ ¬ M.AtMost r (Cantor M) ∧ M.AtMost q r) := by

  exact qsum_of_qhc ad Q hr hs hd hp (qhcOfForward ((IU611.F.adPlusH M).mp ad).ad forward)

end IU621

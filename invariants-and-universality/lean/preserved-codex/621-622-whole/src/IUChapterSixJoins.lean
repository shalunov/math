import IU611WholeQHC
import Binding621
import QOEndpoint

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open IU16410
universe u

namespace IU621

/-- §6.2.1 for the actual quotient, untagged union, tagged sum and product. -/
theorem printed_qsum_6_2_1 {M : Sets.{u}} [IU611.ZF M]
    (ad : Formula.holds M.mem (IU611.F.params M) IU611.F.positiveDeterminacy)
    {q k E S d p : M.obj} (Q : QuotientZero M q) (hr : Rows M k E)
    (hs : Family M k E S) (hd : Tagged M k E (Cantor M) d)
    (hp : Product M k (Cantor M) p) :
    (Classifiable M k E ↔ ¬ M.AtMost q S) ∧
    (Classifiable M k E ↔ Selection M S) ∧
    (Classifiable M k E ↔ AllPerfect M k E p) ∧
    (Classifiable M k E ↔ M.AtMost d p) ∧
    (Classifiable M k E → Orders M S) ∧
    (¬ Classifiable M k E →
      ∃ i r, M.mem i k ∧ Row M E i r ∧ ¬ M.AtMost r (Cantor M) ∧ M.AtMost q r) :=
  qsum_reduction ad Q hr hs hd hp (IU611.hcForward_6_1_1 ((IU611.F.adPlusH M).mp ad))

/-- Starting with just the ordinal sequence, form all the named sets inside M. -/
theorem qsum_for_rows_6_2_1 {M : Sets.{u}} [IU611.ZF M]
    (ad : Formula.holds M.mem (IU611.F.params M) IU611.F.positiveDeterminacy)
    {k E : M.obj} (hr : Rows M k E) :
    ∃ q S d p, QuotientZero M q ∧ Family M k E S ∧ Tagged M k E (Cantor M) d ∧
      Product M k (Cantor M) p ∧ (∀ P, ∃ dP, Tagged M k E P dP) ∧ QSum M q k E S d p := by
  obtain ⟨q,S,d,p,Q,hs,hd,hp,rest⟩ := (from611 M).inputs k E
  exact ⟨q,S,d,p,Q,hs,hd,hp,rest,printed_qsum_6_2_1 ad Q hr hs hd hp⟩

end IU621

theorem IU622Bind.hcProvider_6_1_1 : IU622Bind.HCProvider.{u} := by
  intro M z h
  exact IU611.hcForward_6_1_1 ((IU611.F.adPlusH M).mp h)

/-- §6.2.2 in both output modes, separately and with common witnesses. -/
theorem IU622.printed_qomit_6_2_2 : IU622Bind.printed_qomit_6_2_2.{u} :=
  IU622Bind.printed_qomit_6_2_2_of_hcForward IU622Bind.hcProvider_6_1_1

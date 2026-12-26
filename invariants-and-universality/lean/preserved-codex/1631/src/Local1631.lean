import Semantics1631

/-! §16.3.1. Substitution on a Boolean condition. Equality of the whole
graph suffices even when its individual entries are undecided. -/
set_option autoImplicit false
set_option warningAsError true

namespace IU1631
open Cardinal EastonBV EastonBV.Name IU1632
universe u
variable {B I : Type u} [CompleteBooleanAlgebra B] {p : B}
  {κ : Cardinal.{u}} {X Y : Name B}

private theorem entry_congr {z : Name B} (h : p ≤ beq X Y) (hz : p ≤ mem z X) :
    p ≤ mem z Y := by
  rw [beq_iff] at h
  exact (le_inf le_rfl hz).trans (mem_congr_set (h.trans inf_le_left))

theorem reads_congr (h : p ≤ beq X Y) (hx : p ≤ Raw.reads I X) :
    p ≤ Raw.reads I Y := by
  refine le_inf (le_iInf fun i => le_iSup_of_le (Raw.read X i)
    (entry_congr h (Raw.read_at hx i))) ?_
  refine le_iInf fun i => le_iInf fun y => le_iInf fun z => le_himp_iff.mpr ?_
  let q := p ⊓ (Raw.atKey Y i y ⊓ Raw.atKey Y i z)
  have hq : q ≤ p := inf_le_left
  have hyx := (hq.trans h).trans_eq (beq_symm X Y)
  have hy := Raw.read_unique (hq.trans hx) i y
    (entry_congr hyx (inf_le_right.trans inf_le_left))
  have hz := Raw.read_unique (hq.trans hx) i z
    (entry_congr hyx (inf_le_right.trans inf_le_right))
  exact (le_inf hy (hz.trans_eq (beq_symm _ _))).trans (beq_trans _ _ _)

theorem read_congr (h : p ≤ beq X Y) (hx : p ≤ Raw.reads I X) (i : I) :
    p ≤ beq (Raw.read X i) (Raw.read Y i) :=
  Raw.read_unique (reads_congr h hx) i _ (entry_congr h (Raw.read_at hx i))

theorem decoder_congr (h : p ≤ beq X Y) (hx : p ≤ decoderTruth I κ X) :
    p ≤ decoderTruth I κ Y := by
  refine le_iInf fun t => le_himp_iff.mpr ?_
  let q := p ⊓ tupleType κ t
  have hq : q ≤ p := inf_le_left
  have he := le_himp_iff.mp (hx.trans (iInf_le _ t))
  refine le_inf ?_ ?_
  · have ht := he.trans inf_le_left
    rw [← inf_eq_left.mpr ht, inf_iSup_eq]
    exact iSup_mono fun y => le_inf (inf_le_right.trans inf_le_left)
      (entry_congr (inf_le_left.trans (hq.trans h)) (inf_le_right.trans inf_le_right))
  · refine le_iInf fun y => le_iInf fun z => le_himp_iff.mpr ?_
    let r := q ⊓ (atTuple Y t y ⊓ atTuple Y t z)
    have hr : r ≤ q := inf_le_left
    have hyx := (hr.trans (hq.trans h)).trans_eq (beq_symm X Y)
    exact decoder_unique (hr.trans (hq.trans hx)) (hr.trans inf_le_right)
      (entry_congr hyx (inf_le_right.trans inf_le_left))
      (entry_congr hyx (inf_le_right.trans inf_le_right))

end IU1631

#print axioms IU1631.reads_congr
#print axioms IU1631.read_congr
#print axioms IU1631.decoder_congr

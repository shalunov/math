import IU254DoubledSlot
import IU254HomogeneousObstruction
import Mathlib.Topology.Homeomorph.Lemmas

namespace InvariantsUniversality.LeastSupports.IdealField

variable {L : Type*}

/-- Parameters with the indicated slot omitted. All bit coordinates
of the base and every other slot remain unrestricted. -/
abbrev Reduced (s : SlotIndex L) := CellBase L × ({i : SlotIndex L // i ≠ s} → Shift)

/-- Reinsert the shift as the missing slot of the original product. -/
noncomputable def pack (s : SlotIndex L) : (Reduced s × Shift) ≃ₜ Parameters L := by
  classical
  exact (Homeomorph.prodAssoc _ _ _).trans
    ((Homeomorph.refl _).prodCongr ((Homeomorph.prodComm _ _).trans
      (Homeomorph.piSplitAt s (fun _ => Shift)).symm))

theorem pack_base (s : SlotIndex L) (d : Reduced s) (t : Shift) :
    (pack s (d,t)).1 = d.1 := rfl

theorem pack_bit (s : SlotIndex L) (d : Reduced s) (t : Shift) :
    (pack s (d,t)).2 s = t :=
  congrArg Prod.snd ((pack s).symm_apply_apply (d,t))

theorem pack_other (s : SlotIndex L) (d : Reduced s) (t : Shift)
    (i : {i : SlotIndex L // i ≠ s}) : (pack s (d,t)).2 i.val = d.2 i :=
  congrArg (fun q : Reduced s × Shift => q.1.2 i) ((pack s).symm_apply_apply (d,t))

noncomputable def redact (s : SlotIndex L) (d : Parameters L) : Reduced s :=
  ((pack s).symm d).1

theorem redact_pack (s : SlotIndex L) (d : Reduced s) (t : Shift) :
    redact s (pack s (d,t)) = d :=
  congrArg Prod.fst ((pack s).symm_apply_apply (d,t))

#print axioms pack_base
#print axioms pack_bit
#print axioms pack_other
#print axioms redact_pack

end InvariantsUniversality.LeastSupports.IdealField

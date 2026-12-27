import CHLimit

/-! The exact chronological roster with its physical old and new row numbers. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Channel
open Symbolic Branch History Variable Scheduled Graded
open Feldman Spacer
variable (T : Trees) (e : Tolerances)

abbrev Slot (n : ℕ) := (bank T e n).Col
def backRow (n : ℕ) : Fin (H T e n).val ≃ Row T n := finCongr (heights T e n)
def input (n : ℕ) (j : Row T (n+1)) (z : Slot T e n) :=
  backRow T e n ((bank T e n).emit (code T (n+1) j) z)

theorem input_code (n : ℕ) (j : Row T (n+1)) (z : Slot T e n) :
    code T n (input T e n j z) = (bank T e n).F.oldCode
      ((bank T e n).emit (code T (n+1) j) z) := rfl

theorem row_inj (n : ℕ) : Injective (input T e n) := by
  intro j k he
  exact (code T (n+1)).injective ((bank T e n).injective (funext fun z =>
    (backRow T e n).injective (congrFun he z)))

def rowAt (n : ℕ) : Row T (n+1) ≃ RowOf (W T e n) :=
  ((code T (n+1)).trans (bank T e n).F.newCode.symm).trans (rowMap (used T e n)).symm
def slotAt (n : ℕ) : Slot T e n ≃ ColOf (W T e n) :=
  (finCongr (bank T e n).columns).symm.trans (colMap (used T e n))

theorem slot_number (n : ℕ) (z : Slot T e n) : (slotAt T e n z).val = z.val := rfl
theorem row_number (n : ℕ) (j : Row T (n+1)) : (rowAt T e n j).val = j.val := by
  change ((bank T e n).F.newCode.symm (code T (n+1) j)).val = _
  change ((code T (n+1)).symm (code T (n+1) j)).val = _
  rw [symm_apply_apply]

theorem read_slots (n : ℕ) (j : Row T (n+1)) (z : Slot T e n) (w : Word Bits (n+1)) :
    backRow T e n ((W T e n).letters w (slotAt T e n z,rowAt T e n j)) =
      input T e n j z := by
  unfold slotAt rowAt
  erw [carry_letter (used T e n),trans_apply,apply_symm_apply]
  let B := bank T e n
  change backRow T e n (B.physical (B.F.newCode (B.F.newCode.symm (code T (n+1) j)))
    ((finCongr B.columns).symm z)) = _
  apply congrArg (backRow T e n)
  let j₀ : B.Out := code T (n+1) j
  let z₀ : B.Col := z
  change B.physical (B.F.newCode (B.F.newCode.symm j₀)) ((finCongr B.columns).symm z₀) = B.emit j₀ z₀
  rw [apply_symm_apply,B.ordered,apply_symm_apply]

theorem read_perm (n : ℕ) (j : Row T (n+1)) (z : Slot T e n) (w : Word Bits (n+1)) :
    let D := W T e n
    backRow T e n (rowLabel (s:=(H T e n).val) (d:=D.ratio.val)
      (D.instruction.perm w (slotAt T e n z,rowAt T e n j))) = input T e n j z :=
  (congrArg (backRow T e n) ((W T e n).reads w _)).trans (read_slots T e n j z w)

theorem unique_offsets (n : ℕ) : Readable (input T e n) := by
  intro j k u m hu hend hm he
  apply (bank T e n).readable (code T (n+1) j) (code T (n+1) k) u m hu hend hm
  exact fun i hi hx hy => (backRow T e n).injective (he i hi hx hy)

end ToralAbC.Nested.Channel

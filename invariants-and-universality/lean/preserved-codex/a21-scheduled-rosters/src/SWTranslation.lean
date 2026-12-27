import SWWindow

/-! Apply the slot of a visible digit as a cyclic translation, independently
in each old coordinate. Conjugation by the roster gives an actual permutation. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Scheduled
open Graded

namespace Stage
variable {n : ℕ} {a : Angle} {s : Pos} (S : Stage n a s)

open scoped Classical in
def visible (v : S.Block) (i : Fin (S.r+1)) : Fin (S.u+1) :=
  if i.val < S.r ∨ S.middle v then i.castLE S.wide else Fin.last S.u

theorem inherited (v : S.Block) (i : Fin (S.r+1)) (hi : i.val < S.r) :
    S.visible v i = i.castLE S.wide := by
  exact ite_eq_left (.inl hi)

theorem central_visible (v : S.Block) (hv : S.middle v) (i : Fin (S.r+1)) :
    S.visible v i = i.castLE S.wide := by
  exact ite_eq_left (.inr hv)

theorem margin_visible (v : S.Block) (hv : ¬S.middle v) :
    S.visible v (Fin.last S.r) = Fin.last S.u := by
  exact ite_eq_right (not_or.mpr ⟨lt_irrefl _,hv⟩)

theorem stay_visible (h : S.u = S.r) (v : S.Block) (i : Fin (S.r+1)) :
    S.visible v i = i.castLE S.wide := by
  unfold visible
  split
  · rfl
  · apply Fin.ext
    simp only [Fin.val_last,Fin.val_castLE]
    omega

def shift (j : S.Row) (v : S.Block) (l : S.Slot) : Digits S.b (S.r+1) :=
  fun i => S.digit (S.nextRows.code j (S.visible v i)) l

def translation (j : S.Row) (v : S.Block) (l : S.Slot) : Perm (Fin s.val) :=
  letI : NeZero S.b := ⟨S.old.positive.ne'⟩
  let d : Perm (Digits S.b (S.r+1)) :=
    piCongrRight (fun i => Equiv.addRight (S.shift j v l i))
  (S.old.code.trans d).trans S.old.code.symm

theorem translate_digit (j : S.Row) (v : S.Block) (l : S.Slot) (x : Fin s.val)
    (i : Fin (S.r+1)) :
    S.old.code (S.translation j v l x) i = S.old.code x i + S.shift j v l i := by
  let : NeZero S.b := ⟨S.old.positive.ne'⟩
  unfold translation
  simp only [trans_apply,apply_symm_apply]
  rfl

theorem cancel_digit (j k : S.Row) (v : S.Block) (l : S.Slot) (x : Fin s.val)
    (i : Fin (S.r+1)) :
    S.old.code (S.translation j v l x) i = S.old.code (S.translation k v l x) i ↔
    S.shift j v l i = S.shift k v l i := by
  let : NeZero S.b := ⟨S.old.positive.ne'⟩
  rw [S.translate_digit,S.translate_digit]
  exact add_left_cancel_iff

theorem recover (j k : S.Row) (v : S.Block) (x : Fin s.val) (i : Fin (S.r+1)) :
    (∀ l, S.old.code (S.translation j v l x) i = S.old.code (S.translation k v l x) i) ↔
    S.nextRows.code j (S.visible v i) = S.nextRows.code k (S.visible v i) := by
  simp only [S.cancel_digit,shift]
  exact ⟨fun h => S.digit.injective (funext h),fun h _ => by rw [h]⟩

end Stage
end ToralAbC.Nested.Scheduled

import VMark

/-! On the inherited levels the projected substitution intertwines the old
subgroup action, including the physical reversal for odd elements. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

namespace Frame
variable {n : ℕ} {a : Angle} {s : Pos} (F : Frame n a s)

variable {t : ℕ}

theorem inherited_code (j : F.New) (d : Fin (Twist.blocks n a.q)) (h : Fin F.groups.val)
    (v : F.Block) (l : Fin (slotsN n)) (x y : Fin s.val) (i : Fin (F.r+1)) (hi : i.val < F.r) :
    F.oldCode (F.letter j (F.whereAt d h v l x y)) i =
      F.oldCode (F.base d v x y) i +
        encodeSlot (F.slot v l) (F.newCode j (i.castLE F.grid.wide)) := by
  rw [F.inherited_read _ _ _ hi,F.read_code]
  erw [F.grid.inherited v i hi]
  rfl

theorem skew (T : Trees) (ht : t+1 ≤ F.r) {g : Branch.Vector} (hg : present T n t g)
    (j k : F.New)
    (he : trim ((ht.trans (Nat.le_succ F.r)).trans F.grid.wide) (F.newCode k) =
      act T (n+1) (t+1) g (trim ((ht.trans (Nat.le_succ F.r)).trans F.grid.wide) (F.newCode j)))
    (z : F.Col) :
    trim (ht.trans (Nat.le_succ F.r)) (F.oldCode (F.letter k z)) =
      act T n (t+1) g (trim (ht.trans (Nat.le_succ F.r))
        (F.oldCode (F.letter j (toggle (parity g) z)))) := by
  funext i
  let a' := i.castLE (ht.trans (Nat.le_succ F.r))
  have hi : a'.val < F.r := Nat.lt_of_lt_of_le i.isLt ht
  have hnew : F.newCode k (a'.castLE F.grid.wide) =
      F.newCode j (a'.castLE F.grid.wide) + sample T (n+1) (rho i.val g) := congrFun he i
  have hrev : F.oldCode (F.letter j (toggle (parity g) z)) a' =
      F.oldCode (F.letter j z) a' := by
    rw [F.inherited_read _ _ _ hi,F.inherited_read _ _ _ hi]
    rcases binary (parity g) with h|h
    · rw [h,toggle_zero]
    · rw [h,toggle_one,F.unmarked_rev]
  change F.oldCode (F.letter k z) a' =
    F.oldCode (F.letter j (toggle (parity g) z)) a' + sample T n (rho i.val g)
  rw [hrev]
  obtain ⟨d,h,v,l,x,y,rfl⟩ := F.exhaust z
  rw [F.inherited_code _ _ _ _ _ _ _ _ hi,F.inherited_code _ _ _ _ _ _ _ _ hi,hnew,
    slot_shift (project_group (Nat.le_of_lt_succ i.isLt) hg),add_assoc]

theorem slot_onto (v : F.Block) : Surjective (F.slot v) := by
  intro l
  by_cases h : v.val % 2 = 0
  · exact ⟨l,by simp [slot,h]⟩
  · exact ⟨l.rev,by simp [slot,h]⟩

theorem detect (j k : F.New) (v : F.Block) (i : Fin (F.r+1))
    (he : ∀ d h l x y,
      F.oldCode (F.read j (F.whereAt d h v l x y)) i =
        F.oldCode (F.read k (F.whereAt d h v l x y)) i) :
    F.newCode j (F.grid.visible v i) = F.newCode k (F.grid.visible v i) := by
  apply slot_complete
  intro l
  obtain ⟨l,rfl⟩ := F.slot_onto v l
  let o : Fin s.val := ⟨0,s.property⟩
  have hh := he ⟨0,Stage.blocks_pos⟩ ⟨0,F.groups.property⟩ l o o
  rw [F.read_code,F.read_code] at hh
  exact add_left_cancel hh

end Frame

end ToralAbC.Nested.Variable

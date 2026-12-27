import SWGrid

/-! Integer boundaries in each group of actual columns. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Scheduled
open Graded

namespace Stage
variable {n : ℕ} {a : Angle} {s : Pos} (S : Stage n a s)

def middle (v : S.Block) : Prop := S.p ≤ v.val ∧ v.val < S.N-S.p

def leftMargin (i : Fin S.k) : Prop :=
  i.val % (S.k/S.J) < S.k/(2*S.p*S.J)

def rightMargin (i : Fin S.k) : Prop :=
  S.k/S.J - S.k/(2*S.p*S.J) ≤ i.val % (S.k/S.J)

theorem cuts (g : Fin S.J) (v : S.Block) (z : S.Tail) :
    (S.leftMargin (S.pack (g,v,z)) ↔ v.val < S.p) ∧
    (S.rightMargin (S.pack (g,v,z)) ↔ S.N-S.p ≤ v.val) := by
  unfold leftMargin rightMargin
  rw [S.margin_width]
  have h : S.k/S.J - S.p*S.unitSize = (S.N-S.p)*S.unitSize := by
    rw [S.group_width,Nat.sub_mul]
  rw [h,← Nat.le_div_iff_mul_le S.unit_pos,S.block_index]
  rw [← not_le,← Nat.le_div_iff_mul_le S.unit_pos,S.block_index,not_le]
  exact ⟨Iff.rfl,Iff.rfl⟩

theorem central_at (g : Fin S.J) (v : S.Block) (z : S.Tail) :
    Window.central S.p S.J S.k (S.pack (g,v,z)).val ↔ S.middle v := by
  have hc : Window.central S.p S.J S.k (S.pack (g,v,z)).val ↔
      ¬ S.leftMargin (S.pack (g,v,z)) ∧ ¬ S.rightMargin (S.pack (g,v,z)) := by
    simp only [leftMargin,rightMargin,not_lt,not_le]
    rfl
  rw [hc,(S.cuts g v z).1,(S.cuts g v z).2,not_lt,not_le]
  rfl

theorem gap : 2*S.p < S.N := by
  unfold N
  nlinarith [S.hp]

def firstBlock : S.Block := ⟨0,by have := S.gap; omega⟩
def centerBlock : S.Block := ⟨S.p,by have := S.gap; omega⟩
def finalBlock : S.Block := ⟨S.N-S.p,by have := S.gap; have := S.hp; omega⟩

theorem central_block : S.middle S.centerBlock :=
  ⟨le_rfl,show S.p < S.N-S.p by have := S.gap; omega⟩

theorem first_out : ¬ S.middle S.firstBlock :=
  fun h => (show ¬S.p ≤ 0 by have := S.hp; omega) h.1

theorem final_out : ¬ S.middle S.finalBlock :=
  fun h => lt_irrefl _ h.2

theorem slots_present (g : Fin S.J) (l : S.Slot) (x y : Fin s.val) :
    S.leftMargin (S.place g S.firstBlock l x y) ∧
    Window.central S.p S.J S.k (S.place g S.centerBlock l x y).val ∧
    S.rightMargin (S.place g S.finalBlock l x y) :=
  ⟨(S.cuts _ _ _).1.mpr (show 0 < S.p by have := S.hp; omega),
   (S.central_at _ _ _).mpr S.central_block,
   (S.cuts _ _ _).2.mpr le_rfl⟩

end Stage
end ToralAbC.Nested.Scheduled

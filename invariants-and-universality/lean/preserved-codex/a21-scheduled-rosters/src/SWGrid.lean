import SWScale

/-! The address order is group, block, code slot, old letter, repetition.
Only the two outer indices enter the window tests. -/
noncomputable section
open Equiv Function
namespace ToralAbC.Nested.Scheduled
open Graded

namespace Stage
variable {n : ℕ} {a : Angle} {s : Pos} (S : Stage n a s)

abbrev Block := Fin S.N
abbrev Slot := Fin S.L.val
abbrev Tail := S.Slot × Fin s.val × Fin s.val
abbrev Address := Fin S.J × S.Block × S.Tail

def inside : S.Tail ≃ Fin S.unitSize :=
  (prodCongr (Equiv.refl _) finProdFinEquiv).trans finProdFinEquiv

def localIndex : S.Block × S.Tail ≃ Fin (S.N * S.unitSize) :=
  (prodCongr (Equiv.refl _) S.inside).trans finProdFinEquiv

def pack : S.Address ≃ Fin S.k :=
  ((prodCongr (Equiv.refl _) S.localIndex).trans finProdFinEquiv).trans (finCongr S.columns.symm)

def place (g : Fin S.J) (v : S.Block) (l : S.Slot) (x y : Fin s.val) :=
  S.pack (g,v,l,x,y)

theorem decode_place (g : Fin S.J) (v : S.Block) (l : S.Slot) (x y : Fin s.val) :
    S.pack.symm (S.place g v l x y) = (g,v,l,x,y) := S.pack.symm_apply_apply _

theorem exhaust (i : Fin S.k) :
    ∃ g v l x y, i = S.place g v l x y := by
  obtain ⟨⟨g,v,l,x,y⟩,rfl⟩ := S.pack.surjective i
  exact ⟨g,v,l,x,y,rfl⟩

theorem flat_index (g : Fin S.J) (v : S.Block) (l : S.Slot) (x y : Fin s.val) :
    (S.place g v l x y).val =
      y.val + s.val*x.val + s.val*s.val*l.val + S.unitSize*v.val +
        (S.N*S.unitSize)*g.val := by
  change (finProdFinEquiv (g,finProdFinEquiv (v,finProdFinEquiv (l,
    finProdFinEquiv (x,y))))).val = _
  simp only [finProdFinEquiv_apply_val,unitSize]

theorem group_width : S.k / S.J = S.N * S.unitSize := by
  rw [S.columns,Nat.mul_div_cancel_left _ S.groups_pos]

theorem margin_width : S.k / (2*S.p*S.J) = S.p * S.unitSize := by
  apply Nat.div_eq_of_eq_mul_right (Nat.mul_pos (by have := S.hp; omega) S.groups_pos)
  rw [S.columns,N]
  ring

theorem residue (g : Fin S.J) (v : S.Block) (z : S.Tail) :
    (S.pack (g,v,z)).val % (S.k / S.J) =
      (S.inside z).val + S.unitSize*v.val := by
  rw [S.group_width]
  change (finProdFinEquiv (g,S.localIndex (v,z))).val % _ = _
  rw [finProdFinEquiv_apply_val,Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (S.localIndex (v,z)).isLt]
  exact finProdFinEquiv_apply_val (v,S.inside z)

theorem block_index (g : Fin S.J) (v : S.Block) (z : S.Tail) :
    (S.pack (g,v,z)).val % (S.k / S.J) / S.unitSize = v.val := by
  rw [S.residue,Nat.add_mul_div_left _ _ S.unit_pos,Nat.div_eq_of_lt (S.inside z).isLt,
    zero_add]

end Stage
end ToralAbC.Nested.Scheduled

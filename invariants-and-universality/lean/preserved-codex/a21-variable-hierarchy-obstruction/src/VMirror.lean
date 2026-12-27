import VCyclic

/-! Reversal of the physical address swaps stripe parity and block parity,
and preserves the slot and the enumerated old row. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

theorem rev_swap {m : ℕ} (hm : Even m) (i : Fin m) :
    i.rev.val % 2 = 0 ↔ ¬ i.val % 2 = 0 := by
  obtain ⟨k,hk⟩ := hm
  rw [Fin.val_rev]
  omega

namespace Frame
variable {n : ℕ} {a : Angle} {s : Pos} (F : Frame n a s)

theorem rev_base (d : Fin (Twist.blocks n a.q)) (v : F.Block) (x y : Fin s.val) :
    F.base d.rev v.rev x.rev y.rev = F.base d v x y := by
  unfold base
  have hn : Even F.grid.N := even_two.mul_right _
  simp only [rev_swap (stripe_even n a),rev_swap hn,Fin.rev_rev]
  split_ifs <;> rfl

theorem rev_slot (v : F.Block) (l : Fin (slotsN n)) :
    F.slot v.rev l.rev = F.slot v l := by
  unfold slot
  have hn : Even F.grid.N := even_two.mul_right _
  simp only [rev_swap hn,Fin.rev_rev]
  split_ifs <;> rfl

theorem rev_middle (v : F.Block) : F.grid.middle v.rev ↔ F.grid.middle v := by
  unfold Stage.middle
  rw [Fin.val_rev]
  have := F.grid.gap
  omega

theorem rev_visible (v : F.Block) (i : Fin (F.r+1)) :
    F.grid.visible v.rev i = F.grid.visible v i := by
  unfold Stage.visible
  by_cases h : F.grid.middle v
  · erw [ite_eq_left (Or.inr ((F.rev_middle v).mpr h)),ite_eq_left (Or.inr h)]
  · have hh := mt (F.rev_middle v).mp h
    split_ifs <;> first | rfl | grind

theorem rev_at (d : Fin (Twist.blocks n a.q)) (g : Fin F.groups.val)
    (v : F.Block) (l : Fin (slotsN n)) (x y : Fin s.val) :
    (F.whereAt d g v l x y).rev = F.whereAt d.rev g.rev v.rev l.rev x.rev y.rev := by
  change (Fin.cast F.grid.columns.symm
    (finProdFinEquiv (finProdFinEquiv (d,g),finProdFinEquiv (v,
      finProdFinEquiv (l,finProdFinEquiv (x,y)))))).rev = _
  erw [← Fin.cast_rev,Feldman.rev_pair,Feldman.rev_pair,Feldman.rev_pair,
    Feldman.rev_pair,Feldman.rev_pair]
  rfl

theorem unmarked_rev (j : F.New) (z : F.Col) : F.read j z.rev = F.read j z := by
  obtain ⟨d,g,v,l,x,y,rfl⟩ := F.exhaust z
  apply F.oldCode.injective
  funext i
  rw [F.rev_at,F.read_code,F.read_code,F.rev_slot,F.rev_base,F.rev_visible]

end Frame

end ToralAbC.Nested.Variable

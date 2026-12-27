import VMirror

/-! The output letter carries an orientation mark only in the last, unprojected
old digit. Both the balance and the cyclic joint law survive this change. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

namespace Frame
variable {n : ℕ} {a : Angle} {s : Pos} (F : Frame n a s)

def stripe (g : Fin F.grid.J) : Fin (Twist.blocks n a.q) :=
  (finProdFinEquiv.symm (show Fin (Twist.blocks n a.q * F.groups.val) from g)).1

def tag (d : Fin (Twist.blocks n a.q)) : Code n (F.r+1) :=
  fun i _ => if i.val = F.r ∧ d.val = 0 then 1 else 0

def stamp (d : Fin (Twist.blocks n a.q)) : Perm (Fin s.val) :=
  (F.oldCode.trans (Equiv.addRight (F.tag d))).trans F.oldCode.symm

def letter (j : F.New) (z : F.Col) :=
  F.stamp (F.stripe (F.grid.pack.symm z).1) (F.read j z)

theorem letter_flat (j : F.New) : Flat (F.letter j) :=
  (flat_rows (f := fun g z => F.stamp (F.stripe g) (F.oneGroup j g z))
    (fun g => (F.group_flat j g).rename (F.stamp (F.stripe g)))).reindex F.grid.pack.symm

theorem letter_at (j : F.New) (d : Fin (Twist.blocks n a.q)) (c : Fin F.grid.c.val) :
    F.letter j (finProdFinEquiv (d,c)) = F.stamp d (F.read j (finProdFinEquiv (d,c))) := by
  obtain ⟨⟨g,v,l,x,y⟩,rfl⟩ := F.grid.localColumn.surjective c
  rw [← F.grid.stripe_order,letter,symm_apply_apply]
  unfold stripe
  erw [symm_apply_apply]

theorem inherited_read (j : F.New) (z : F.Col) (i : Fin (F.r+1)) (hi : i.val < F.r) :
    F.oldCode (F.letter j z) i = F.oldCode (F.read j z) i := by
  rw [letter,stamp,trans_apply,apply_symm_apply]
  change F.oldCode (F.read j z) i + F.tag _ i = _
  have ht (d : Fin (Twist.blocks n a.q)) : F.tag d i = 0 := by
    funext k
    simp [tag,hi.ne]
  rw [ht,add_zero]

def entry (past : List (Pos × Pos × Pos)) : Words Bits n a s where
  c := F.grid.c
  mult := F.grid.mult
  ratio := F.grid.ratio
  even := F.grid.even
  lower := floorEll n past
  divisor := ⟨1,by decide⟩
  letters _ z := F.letter z.2 z.1
  uniform _ := by
    intro j x
    have h := (F.letter_flat j) x
    rw [Fintype.card_fin,Fintype.card_fin] at h
    exact Nat.eq_div_of_mul_eq_left s.property.ne' h

theorem exact_pairs (past : List (Pos × Pos × Pos)) (w : Word Bits (n+1))
    (j : F.New) (d : Fin (Twist.blocks n a.q)) (x y : Fin s.val) :
    let W := F.entry past
    Fintype.card {i : Fin W.c.val //
      (W.letters w (finProdFinEquiv (d,i),j),W.letters w (finProdFinEquiv (finRotate _ d,i),j))
        = (x,y)} = W.c.val / s.val^2 := by
  have he : (fun c : Fin F.grid.c.val =>
      (F.letter j (finProdFinEquiv (d,c)),F.letter j (finProdFinEquiv (finRotate _ d,c)))) =
      fun c => prodCongr (F.stamp d) (F.stamp (finRotate _ d)) (F.pairRead j d c) := by
    funext c
    rw [F.letter_at,F.letter_at]
    rfl
  have h := (F.stripe_pair j d).rename (prodCongr (F.stamp d) (F.stamp (finRotate _ d)))
  rw [← he] at h
  have hh := h (x,y)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← sq] at hh
  exact Nat.eq_div_of_mul_eq_left (pow_pos s.property 2).ne' hh

end Frame

end ToralAbC.Nested.Variable

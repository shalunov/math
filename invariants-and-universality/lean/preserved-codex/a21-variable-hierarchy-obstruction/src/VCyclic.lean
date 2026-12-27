import VBalanced

/-! Adjacent stripes see complementary coordinates of the same ordered pair,
also at the cyclic wrap. -/
noncomputable section
open Equiv Function Filter Topology
namespace ToralAbC.Nested.Variable
open Graded Scheduled Symbolic Branch History

theorem stripe_even (n : ℕ) (a : Angle) : Even (Twist.blocks n a.q) := by
  rw [Twist.blocks_eq]
  exact (by decide : Even 4).mul_right _

theorem rotate_swap {m : ℕ} (hm : Even m) (i : Fin m) :
    ((finRotate m i).val % 2 = 0) ↔ ¬ i.val % 2 = 0 := by
  rw [Refinement.rotate_val,Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp hm)]
  omega

namespace Frame
variable {n : ℕ} {a : Angle} {s : Pos} (F : Frame n a s)

theorem joint_base (d : Fin (Twist.blocks n a.q)) (v : F.Block) :
    Flat (fun z : Fin s.val × Fin s.val =>
      (F.base d v z.1 z.2,F.base (finRotate _ d) v z.1 z.2)) := by
  unfold base
  simp only [rotate_swap (stripe_even n a)]
  by_cases hv : v.val % 2 = 0 <;> by_cases hd : d.val % 2 = 0 <;> simp only
    [hv,hd,ite_true,ite_false,not_true_eq_false,not_false_eq_true]
  · exact Refinement.flat_perm (Equiv.refl _)
  · exact Refinement.flat_perm (Equiv.prodComm _ _)
  · exact Refinement.flat_perm ((Equiv.prodComm _ _).trans (prodCongr Fin.revPerm Fin.revPerm))
  · exact Refinement.flat_perm (prodCongr Fin.revPerm Fin.revPerm)

def joint (j : F.New) (d : Fin (Twist.blocks n a.q)) (v : F.Block) (l : F.grid.Slot)
    (z : Fin s.val × Fin s.val) :=
  (F.oneSlot j d v l z,F.oneSlot j (finRotate _ d) v l z)

theorem joint_flat (j : F.New) (d : Fin (Twist.blocks n a.q)) (v : F.Block) (l : F.grid.Slot) :
    Flat (F.joint j d v l) :=
  (F.joint_base d v).rename (prodCongr (F.perm j v l) (F.perm j v l))

def pairRead (j : F.New) (d : Fin (Twist.blocks n a.q)) (i : Fin F.grid.c.val) :=
  (F.read j (finProdFinEquiv (d,i)),F.read j (finProdFinEquiv (finRotate _ d,i)))

theorem stripe_pair (j : F.New) (d : Fin (Twist.blocks n a.q)) :
    Flat (F.pairRead j d) := by
  have hv (v : F.Block) : Flat (fun z : F.grid.Tail => F.joint j d v z.1 z.2) :=
    flat_rows (f := F.joint j d v) (F.joint_flat j d v)
  let f (z : F.Block × F.grid.Tail) := F.joint j d z.1 z.2.1 z.2.2
  have hf : Flat f := flat_rows (f := fun v (z : F.grid.Tail) => F.joint j d v z.1 z.2) hv
  have hall := flat_rows (f := fun _ : Fin F.grid.J₀.val => f) (fun _ => hf)
  have he : F.pairRead j d = fun i => f (F.grid.localColumn.symm i).2 := by
    funext i
    obtain ⟨⟨g,v,l,x,y⟩,rfl⟩ := F.grid.localColumn.surjective i
    rw [pairRead,← F.grid.stripe_order,← F.grid.stripe_order,symm_apply_apply]
    exact Prod.ext (F.read_at j d g v l x y) (F.read_at j (finRotate _ d) g v l x y)
  rw [he]
  exact hall.reindex F.grid.localColumn.symm

theorem cyclic_count (j : F.New) (d : Fin (Twist.blocks n a.q)) (x y : Fin s.val) :
    Fintype.card {i // F.pairRead j d i = (x,y)} = F.grid.c.val / s.val^2 := by
  have h := F.stripe_pair j d (x,y)
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,← sq] at h
  exact Nat.eq_div_of_mul_eq_left (pow_pos s.property 2).ne' h

end Frame

end ToralAbC.Nested.Variable

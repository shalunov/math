import Directed.ReadLetters
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open FirstJump.Internal.Shifted Inverse
noncomputable section
namespace Directed
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
variable {n m i j k l s t d e w : N M} {a b c f o : Fn M}
variable {B C X Y Z R P Q T U V W G : Real M}
variable {x y z : Γ → Real M} {p q : Γ → N M}
variable {J : Real M → M.obj} {H : M.obj}
open Classical Computes
set_option maxHeartbeats 550000
set_option maxRecDepth 2000


namespace Product
variable {π u v x₀ y₀ r₀ : Fn M} {r : N M}
set_option maxHeartbeats 1400000

def twist (x b : N M) := fuse (half x) (IU823FO.bx (phase x) b)

theorem phase_twist (x b : N M) : phase (twist x b) = IU823FO.bx (phase x) b := by
  rw [twist,phase_fuse]
  unfold IU823FO.bx
  split
  · unfold IU823FO.bool
    split <;> simp [nz]
  split <;> simp

theorem half_twist (x b : N M) : half (twist x b) = half x := half_fuse _ _

theorem cancel_twist (x b : N M) : twist (twist x b) b = x := by
  rw [show twist (twist x b) b = fuse (half (twist x b))
    (IU823FO.bx (phase (twist x b)) b) from rfl,half_twist,phase_twist,bxlaw,phase_bool,fuse_parts]

theorem twist_zero (x : N M) : twist x 0 = x := by
  rw [twist,bxc]
  simp [IU823FO.bx,phase_bool,fuse_parts]

theorem twist_one (x : N M) : twist x 1 ≠ x := by
  intro t
  have w := congrArg phase t
  rw [phase_twist] at w
  rcases phase_cases x with h|h
  · rw [h] at w
    exact nz (by simpa [IU823FO.bx] using w)
  rw [h] at w
  simp [IU823FO.bx,nz] at w
  exact nz w.symm

theorem twist_range (b : N M) (l : i < ev n) : twist i b < ev n := by
  have a : half i < n := by
    apply Classical.byContradiction
    intro t
    have y := (total n (half i)).resolve_right t
    have w : ev (half i) ≤ i := by
      rcases parity i with ⟨k,rfl|rfl⟩
      · rw [half,div_even,lo_cp];exact refl _
      rw [half,div_odd,lo_cp];exact .inr (next _)
    exact nlt (ll (ll (monoL _ y) (monoR _ y)) w) l
  have h := evlt a
  unfold twist fuse
  split
  · exact llt (.inr (next _)) h
  exact h

theorem twistPC (a : Computes o f) (v : Computes o u) :
    Computes o (fun i => twist (f i) (u i)) :=
  let d := (compDiv o).ap a
  let h := d.left.add d.left
  (d.right.bx v).ifz h h.succ

def spin (R : Real M) (i : N M) (x : Fn M) (k : N M) :=
  if hi k = 0 then x k else twist (x k) (mark R i k)

theorem spin_main (R : Real M) (x : Fn M) (i r l) : spin R i x (cell r l) = x (cell r l) := by
  simp [spin,cell]

theorem spin_cancel (R : Real M) (i : N M) (x : Fn M) : spin R i (spin R i x) = x := by
  funext k
  simp only [spin]
  split
  · rfl
  exact cancel_twist _ _

theorem spin_aux (R : Real M) (x : Fn M) (i l) :
    spin R i x (place i l) = twist (x (place i l)) (bit R l) := by
  have t := mask_at R i l
  rw [mask_bit] at t
  rw [spin,t]
  exact ite_eq_right (by rw [place,hi_cp];exact sn _)

theorem spin_off (R : Real M) (x : Fn M) (l) (e : i ≠ j) :
    spin R j x (place i l) = x (place i l) := by
  have t := mask_off R l e
  rw [mask_bit] at t
  rw [spin,t,twist_zero,ite_self]

theorem spin_inside (R : Real M) (i : N M) (a : Inside x₀) : Inside (spin R i x₀) := by
  let k := Num.norm (V.root M)
  let z := (FnV.fixed a).call k
  let d := (FnV.fixed (compDiv (Null M)).1).call z
  let t := markD (RV.const R) (Num.const i) k
  let b := (d.hi.bx t)
  exact graph_exists (Num.cond (k.hi.eq (Num.const 0)) z
    (Num.cond (b.eq (Num.const 0)) (d.lo.add d.lo) (d.lo.add d.lo).s))

end Product

end Directed

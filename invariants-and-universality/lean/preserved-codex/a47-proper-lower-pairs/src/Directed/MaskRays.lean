import Directed.MaskHeight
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


namespace MaskRead
open RR.Internal.Consumer RR.Internal.Listing.Path
variable {D : Real M → Prop} {F : Real M → Real M}
variable {L : Engine M} {r : Op M}
set_option maxHeartbeats 1800000

def eligible (e i : N M) := i = 0 ∨ lo (pred i) ≠ e

theorem extend_hop (h : eligible s i) : hop s i = Shift.node s i := by
  apply ite_eq_left
  apply Classical.byContradiction
  intro v
  have a := Shift.down v
  rcases h with rfl|q
  · exact (sn _ a.symm)
  exact q (by conv => lhs; rw [a,Shift.node,pred_s,lo_cp])

def stripe (B : Real M) := tape (fun i => bit B (height (lo i)))

theorem stripe_le (B : Real M) : TLe (stripe B) B := by
  have t := (Computes.self (bitIn B)).ap (heightPC ident.left)
  exact t.cong fun i => by rw [stripe,t.1.bit_tape,bit_bool]

/-- At the current observation pair the XOR down any reduced
continuation reads B starting at offset n. -/
def ray (B X Y : Real M) (n e : N M) :=
  ∀ i, eligible e i →
    IU823FO.bx (bit X (cp i 0)) (bit Y (cp i 0)) = bit B (plus n (height i))

theorem rayD (h : RV A x) (a : RV A y) (b : RV A z) (u : Num A p) (v : Num A q) :
    IU823FO.D A (fun w => ray (x w) (y w) (z w) (p w) (q w)) := by
  apply D.allN
  let i := Num.norm (V.last A)
  let j := i.cp (Num.const 0)
  exact ((i.eq (Num.const 0)).or (i.pred.lo.eq v.up).neg).imp
    (((bitD a.up j).bx (bitD b.up j)).eq (bitD h.up (u.up.add (heightD i))))

theorem ray_start (B X : Real M) : ray B X (Inverse.toggle X (stripe B)) 0 0 := by
  intro i _
  have t := (Computes.self (bitIn B)).ap (heightPC ident.left)
  rw [toggle_bit,stripe,t.1.bit_tape,lo_cp,bit_bool,zp]
  rw [bxc (bit X _) (bit B _),bxc (bit X _) _,bxlaw,bit_bool]

theorem ray_root (v : ray B X Y n e) :
    IU823FO.bx (bit X (cp 0 0)) (bit Y (cp 0 0)) = bit B n := by
  have h := v 0 (Or.inl rfl)
  rwa [show height (0 : N M) = 0 by simp [height,nextHeight],p0] at h

theorem ray_child (v : ray B X Y n e) (h : s ≠ e) :
    ray B ((west M).act s X) ((west M).act s Y) (S n) s := by
  intro i t
  have a : eligible e (Shift.node s i) :=
    Or.inr (by rw [Shift.node,pred_s,lo_cp];exact h)
  have g := v (Shift.node s i) a
  rw [height_node,ps] at g
  rw [Rays.rule,Rays.rule,sp]
  change IU823FO.bx (bit X (cp (hop s (lo (cp i 0))) (hi (cp i 0))))
    (bit Y (cp (hop s (lo (cp i 0))) (hi (cp i 0)))) = _
  rwa [lo_cp,hi_cp,extend_hop t]

end MaskRead

end Directed

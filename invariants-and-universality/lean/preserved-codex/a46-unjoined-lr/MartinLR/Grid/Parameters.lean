import MartinLR.Grid.Occupied
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

theorem zeroPow : pow (0 : N M) = 1 := stretch_zero _
theorem powPlus (n m : N M) : pow (n+m) = pow n*pow m := (pow_mul _ _).symm
theorem one_le_of_pos (h : 0 < a) : 1 ≤ a := Sle.mpr h

theorem mpow (h : a ≤ b) : pow a ≤ pow b := by
  obtain ⟨j,rfl⟩ := apart h
  rw [plus_eq,powPlus]
  exact ll (Or.inl (times_one _).symm) (mul_lle _ (one_le_of_pos (pow_pos _)))

theorem lpow (h : a < b) : pow a < pow b := by
  apply tll _ (mpow (Sle.mpr h))
  rw [twoS,show 2*pow a = pow a + pow a by grind]
  have z := strictR (pow a) (pow_pos a)
  rw [p0,plus_eq] at z
  exact z

theorem natLTpow (n : N M) : n < pow n := by
  apply D.ind (r:=fun n => n < pow n) _ _ _ n
  · let i := Num.norm (V.root M)
    exact i.lt (powD i)
  · rw [zeroPow]; exact one_pos
  intro i ih
  exact llt (Sle.mpr ih) (lpow (ltS.mpr (refl i)))

theorem pow3 : pow (3:N M) = 8 := by
  change pow (S (S (S (0:N M)))) = 8
  rw [twoS,twoS,twoS,zeroPow]
  grind

structure Plan (M : Model.{u}) where
  id : N M
  r : N M
  h : N M
  logFan : N M

namespace Plan
variable (p : Plan M)
def s := p.id + p.r + p.h + 10
def trials := pow (4*p.s)
def inverse := pow (p.r+4)
def H := pow p.h
def blocks := pow (3*p.s)
def layout : Layout M where
  tops := pow (14*p.s)
  fan := pow p.logFan
  depth := pow (8*p.s) * pow p.logFan
  topPos := pow_pos _
  fanPos := pow_pos _

theorem depth_pos : 0 < p.layout.depth := mul_pos (pow_pos _) (pow_pos _)
theorem inverse_le : p.inverse ≤ pow p.s :=
  mpow (slack (p.id+p.h+6) (by unfold s;grind))
theorem depth_le : p.layout.fan * p.inverse * p.inverse ≤ p.layout.depth := by
  change pow p.logFan * p.inverse * p.inverse ≤ pow (8*p.s) * pow p.logFan
  rw [show pow p.logFan * p.inverse * p.inverse = p.inverse * p.inverse * pow p.logFan by grind]
  apply mul_rle
  unfold inverse
  rw [←powPlus]
  exact mpow (slack (8*p.id+6*p.r+8*p.h+72) (by unfold s;grind))

theorem draws : p.blocks * p.inverse ≤ p.trials := by
  unfold trials blocks inverse
  rw [←powPlus]
  exact mpow (slack (p.id+p.h+6) (by unfold s;grind))

theorem plenty : 8*p.s ≤ p.blocks := by
  let j := 3*p.id+3*p.r+3*p.h+27
  have e : 3*p.s = 3+j := by dsimp [s,j];grind
  have h : p.s ≤ j := slack (2*p.id + 2*p.r + 2*p.h + 17) (by dsimp [j,s];grind)
  rw [blocks,e,powPlus,pow3]
  exact mul_lle _ (ll h (le_of_lt (natLTpow _)))

theorem room : p.inverse ≤ 4*p.layout.size := by
  have e : p.inverse ≤ p.layout.tops :=
    ll p.inverse_le (mpow (slack (13*p.s) (by grind)))
  have h := mul_lle p.layout.tops (one_le_of_pos (vol_pos p.layout.fanPos p.layout.depth))
  rw [show p.layout.tops*1 = p.layout.tops from times_one _] at h
  exact ll e (ll h (slack (3*p.layout.size) (by unfold Layout.size;grind)))

theorem loss_exponent : pow (6*p.s) * (p.inverse*p.H) ≤ pow p.blocks := by
  unfold inverse H
  rw [←powPlus,←powPlus]
  exact mpow (ll (slack (2*p.id+p.r+p.h+16) (by unfold s;grind)) p.plenty)

theorem collision_exponent : pow (6*p.s)*(p.trials*p.trials) = p.layout.tops := by
  unfold trials
  rw [←powPlus,←powPlus,show 6*p.s+(4*p.s+4*p.s) = 14*p.s by grind]
  rfl

theorem small : p.inverse * p.trials < 4*p.layout.tops := by
  have e : p.inverse * p.trials < p.layout.tops := by
    unfold inverse trials
    rw [←powPlus]
    apply lpow
    apply Sle.mp
    rw [succ_add]
    exact slack (10*p.id+9*p.r+10*p.h+95) (by unfold s;grind)
  exact tll e (slack (3*p.layout.tops) (by grind))

theorem occupied {w : N M} (h : Box p.trials p.layout.atoms w) :
    p.inverse * sigma p.layout.size (fun x => bit (p.layout.Occupied p.trials w x)) <
        4*p.layout.size := by
  apply llt (mul_lle _ (p.layout.occupancy h))
  have g := mul_rlt p.small (vol_pos p.layout.fanPos p.layout.depth)
  change p.inverse*(p.trials*p.layout.width p.layout.depth) <
    4*(p.layout.tops*p.layout.width p.layout.depth)
  rw [show ∀ a b c : N M, a*(b*c) = a*b*c from fun _ _ _ => by grind,
    show ∀ a b c : N M, a*(b*c) = a*b*c from fun _ _ _ => by grind]
  exact g

theorem bad_count (B : Layout.Book M) (hq : 0 < q)
    (cap : ∀ i, i < p.layout.size → sigma B.slots (B.weight i) ≤ p.H*q) :
    pow (6*p.s) * totalWords p.layout.atoms p.trials
      (fun w => bit (p.layout.Exception B q p.inverse p.trials w)) ≤
      2 * volume p.layout.atoms p.trials := by
  let L := p.layout
  let k := pow p.blocks
  let a := pow (6*p.s)
  let c := p.trials*p.trials
  let u := p.inverse * p.H
  have w : a*c = L.tops := p.collision_exponent
  have y : a*u ≤ 4*k := ll p.loss_exponent (slack (3*k) (by dsimp [k];grind))
  have f : a*(4*k*c + L.tops*u) ≤ L.tops*(4*k)*2 := by
    rw [show a*(4*k*c + L.tops*u) = 4*k*(a*c) + L.tops*(a*u) by grind,w]
    exact ll (add_bound (refl _) (mul_lle _ y)) (Or.inl (by grind))
  have r := mul_lle a (p.layout.exceptional_bound B hq p.depth_pos p.depth_le p.draws cap)
  have v := mul_rle f (volume p.layout.atoms p.trials)
  apply dropL (mul_pos p.layout.topPos
    (mul_pos (show 0 < (4:N M) from tll one_pos (slack (x:=1) (y:=4) 3 (by grind))) (pow_pos p.blocks)))
  rw [show ∀ x y z : N M, x*(y*z) = y*(x*z) from fun _ _ _ => by grind]
  have e : _ ≤ L.tops*(4*k)*2*volume p.layout.atoms p.trials := ll r (by
    rw [show ∀ x y z : N M, x*(y*z) = x*y*z from fun _ _ _ => by grind]
    exact v)
  exact ll e (Or.inl (by dsimp [k,L];grind))

end Plan

end MartinLR.Grid

import FirstJump.Internal.Estimates.Summed
open IU16410 IU823FO IU821FO
noncomputable section
namespace FirstJump.Internal.Estimates
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4500
open IU8111 IU8114 RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift
open RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Coding.Internal RR.Internal.Reading
variable {H : N M → Real M → N M → Fn M}

open RR.Internal RR.Internal.Listing
variable {R U b : N M} {cr : Coins R} {cu : Coins U}
  {F : N M → N M → N M → Real M → Prop}
  {I J K L : Γ → N M}

variable {g : Lottery.Grid (three M) U}

variable {r m p j k a c : N M}

theorem add_half (x y z b : N M) (e : stretch x (S b) ≤ z)
    (f : stretch y (S b) ≤ z) : stretch (plus x y) b ≤ z := by
  have h := sum_mono e f
  rw [stretch_s,stretch_s] at h
  rw [stretch_add]
  apply cancel_stretch (n:=1)
  change stretch _ (S 0) ≤ stretch _ (S 0)
  rw [stretch_s,stretch_s,stretch_zero,stretch_zero]
  rw [add_assoc,←add_assoc (stretch y b),comm (stretch y b) (stretch x b),
    add_assoc (stretch x b) (stretch y b),←add_assoc]
  exact h

theorem budget_finish (y : m = plus p j) (l : S b ≤ ev m)
    (z : stretch a m ≤ plus (stretch c j) (pow (plus r (ev m))))
    (v : stretch c (S b) ≤ pow (plus r (plus m (plus (ev m) p)))) :
    stretch a b ≤ pow (plus r (plus m (ev m))) := by
  let f := plus r (plus m (ev m))
  have e : plus (plus r (plus m (plus (ev m) p))) j = plus f m := by
    unfold f
    simp only [add_assoc]
    rw [←y]
  have w : plus (plus r (ev m)) (ev m) = plus f m := by
    unfold f ev
    simp only [add_assoc]
  have t := stretch_mono j v
  rw [stretch_swap,show stretch (pow _) j = pow (plus f m) from
    (stretch_assoc 1 _ j).symm.trans (congrArg (pow (M:=M)) e)] at t
  have u := scale_order (pow (plus r (ev m))) l
  rw [show stretch (pow _) (ev m) = pow (plus f m) from
    (stretch_assoc 1 _ (ev m)).symm.trans (congrArg (pow (M:=M)) w)] at u
  have h := ll (stretch_mono b z) (add_half _ _ _ _ t u)
  rw [stretch_swap,show pow (plus f m) = stretch (pow f) m from stretch_assoc _ _ _] at h
  exact cancel_stretch h

theorem sample_finish (cr : Coins (pow r)) (cu : Coins (pow m)) (q : Selector M)
    (y : m = plus p j) (w : cr.width = r) (u : cu.width = m)
    (l : S (plus q.k k) ≤ ev m) (f : N M → N M → N M)
    (z : stretch a m ≤ plus (stretch (norm₁ (pow r) (pow m) (select cr cu q f)) j)
      (pow (plus r (ev m))))
    (v : sample cr cu (plus (ev m) p) q f ≤ Dyad.unit (S k)) :
    stretch a (plus q.k k) ≤ pow (allWidth cr cu) := by
  change stretch (stretch _ q.k) (S k) ≤ pow (plus cr.width (plus cu.width (plus (ev m) p))) at v
  rw [←stretch_assoc,ps,w,u] at v
  rw [allWidth,w,u]
  exact budget_finish y l z v

end FirstJump.Internal.Estimates

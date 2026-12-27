import IU222SquareCharge
open IU16410 IU823FO IU821FO IU221FO Classical
noncomputable section
namespace IU222FO.Decode
open IU222FO.Dyadic IU223FO.Slice IU823FO.Machine IU222FO.CertifiedRecoding
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 5600


variable {P : Real M → Prop} {X Y : Real M → Real M} {T : N M → Real M → Prop}
variable {j k : N M}

theorem budget_step {D X Y Z C : Fn M}
    (h : Under X (addCost Y C)) (g : Under (addCost D (addCost Y Y)) (addCost X Z)) :
    Under (addCost D X) (addCost Z (addCost C C)) := by
  apply Under.cancel (R:=X)
  apply Under.trans (T:=addCost D (addCost X X))
  · apply exact_under; intro k
    unfold addCost
    rw [← add_assoc,IU823FO.comm (X k) (D k),add_assoc]
    exact refl _
  apply Under.trans ((under_refl D).add (h.add h))
  apply Under.trans (T:=addCost (addCost D (addCost Y Y)) (addCost C C))
  · apply exact_under; intro k
    unfold addCost
    rw [add_swap (Y k),add_assoc (D k)]
    exact refl _
  apply Under.trans (g.add (under_refl _))
  exact exact_under fun _ => .inl (add_assoc _ _ _)

def rankLoss (P : Real M → Prop) (b : N M) : Fn M :=
  timesCost (plus b b) (units P)

theorem energy_step (ad : AD M) (p : Region M P) (x : SignalD M X) (y : SignalD M Y)
    (t : ChoiceDef M T) (i b : N M) (s : j ≤ k) :
    let A := rankAt P X Y T i b j
    let B := rankAt P X Y T i b k
    Under (addCost (diffCost A B b P) (squareCost A b P))
      (addCost (squareCost B b P) (rankLoss P b)) := by
  intro A B
  have u : IndexD M A := fun r => rankD p x y t i b (Num.const _) r
  have v : IndexD M B := fun r => rankD p x y t i b (Num.const _) r
  have a := rank_cross ad p x y t i b s
  have l := quadratic_under ad p u v (b:=b)
    (fun r _ => (rank_spec p x y t i b j r).2) (fun r _ => (rank_spec p x y t i b k r).2)
  apply Under.trans (budget_step a l)
  apply Under.add (under_refl _)
  apply exact_under
  intro k
  unfold addCost rankLoss timesCost
  rw [wt_comm (plus b b),wt_add,wt_comm _ b]
  exact refl _

theorem square_bounded {A : Real M → N M} {b : N M} (ad : AD M) (p : Region M P)
    (u : IndexD M A) (z : ∀ r, P r → A r ≤ b) :
    Under (squareCost A b P) (timesCost (square b) (units P)) := by
  apply charge_partition (square_ad ad u b) (multiply_ad (units_ad ad) (square b)) p u z
  intro i l
  have q : Region M (fun r => P r ∧ A r = i) := fun r => (p r).and ((u r).eq (Num.const _))
  apply exact_under
  intro k
  rw [square_const u q l (fun _ e => e.2)]
  exact wt_monoL _ (rectangle l l)

end IU222FO.Decode

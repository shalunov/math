import MartinLR.Passage.Piece
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

variable {F : Real M → M.obj} {J : Catalog X} {Z f r : Real M}

/-- Measurability does not need to be part of the scheduler's input.
The fixed increment code on all tapes supplies it. -/
theorem observer_of_program (u : ∀ r, Semimeasure (join X r) (L r))
    (g : ∀ r, Codes (join X r) (L r) e) (v : ∀ s n, Window n (fun r => L r n s)) :
    Observer X L e := by
  refine ⟨u,g,?_,v⟩
  have y : prices X e = L := funext fun r => funext fun n => funext fun t =>
    coded_value (u r) (g r) n t
  rw [←y]
  intro s Γ A i x h v
  exact priceD X (Num.const e) v h (Num.const s)

def dyadicB (J : Catalog X) (Z f r : Real M) (e n : N M) :=
  pow (indexB J Z f e n r)

def qUnits (J : Catalog X) (Z r : Real M) (n : N M) :=
  finalQ (clopen J Z) n r

theorem internalCosts (J : Catalog X) (Z f r : Real M) (e : N M) :
    Inside (dyadicB J Z f r e) ∧ Inside (qUnits J Z r) := by
  have a := clopenTables J Z
  exact ⟨graph_exists (powD (a.exponentD (reader f e) (Num.norm (V.root M)) (RV.const r))),
    tapeIn a.finalD r⟩

theorem InputWitness.sums (v : InputWitness F B X f Z J e r Y)
    (u : ∀ y, Semimeasure (join X y) (L y))
    (g : ∀ y, Codes (join X y) (L y) p) (a : ∀ s n, Window n (fun y => L y n s)) :
    ∃ D, ∀ h s, sigma h (fun n =>
      times (stretch (plus (stretch (dyadicB J Z f r e n) (ev n)) (qUnits J Z r n))
        (ev (IU823FO.cut h n))) (L r n s)) ≤ stretch D (plus (ev h) s) := by
  obtain ⟨D,b⟩ := v.selected.costs p L (observer_of_program u g a)
  refine ⟨D,fun h s => ?_⟩
  apply ll _ (b h s)
  left
  unfold bill partialSum
  apply congrArg (sigma h)
  funext i
  unfold charged padded scale totalCost together weights
  rw [(v.atTime i).2.2.2,power_left]
  rfl

def actualTable (J : Catalog X) (r : Real M) (n i l : N M) :=
  fullTable J (keyAt n l r) i

theorem actualTablePC (J : Catalog X) (r : Real M)
    (u : Computes (bit (join X r)) a) (v : Computes (bit (join X r)) b)
    (w : Computes (bit (join X r)) c) :
    Computes (bit (join X r)) (fun j => actualTable J r (a j) (b j) (c j)) := by
  have h : Computes (bit (join X r)) (fun i => Cyl r (c i)) :=
    Computes.tab (r:=fun _ => bit r) w (Computes.ap (join_r X r) ident.right)
  have z := fullTablePC J ident.left ident.right
  have q := (Computes.trans (join_l X r) z).ap ((u.pair (w.pair h)).pair v)
  simpa only [actualTable,keyAt,hi_cp,lo_cp] using q

theorem actualTableKnown (J : Catalog X) (n i l : N M) :
    Window l (fun r => actualTable J r n i l) := by
  intro x y h
  dsimp only [actualTable,keyAt]
  rw [cyl_eq h]

end MartinLR.Weighted

import MartinLR.Recovery.Spare
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Rounding FirstJump.Coding.Internal
open FirstJump.Majorants.Internal.L2 (list)
open Listing.Lottery.Shift.Energy (ind ind_mass indM point measured_in)
variable {f g : Fn M} {a e d l p q u v N₀ B : N M}
variable {L Q₀ : Γ → N M}
open Listing.Lottery.Shift.Energy (tally_eq pointD)
open FirstJump.Internal.Shifted (pair_mass)

open Listing.Lottery (pile pileD pile_card)

def tickets (f : Fn M) (N : N M) := pile N (fun i j => j < f i)

theorem ticket_card (a : Inside f) (n : N M) :
    Card (tickets f n) (accum f n) :=
  pile_card (fun i j => j.lt ((FnV.fixed a).call i)) a
    (fun _ _ => Listing.segment_card _)

theorem ticketD (a : Inside f) (n : N M) : LocalPred M (tickets f n) :=
  fun j => pileD (R:=fun i j => j < f i) (fun i w => w.lt ((FnV.fixed a).call i))
    (Num.const n) j

def fiberWeights (k : N M) (h : Real M) (f : Fn M) (i : N M) := f (liftIndex k h i)

theorem fiber_in (a : Inside f) (k : N M) (h : Real M) : Inside (fiberWeights k h f) :=
  graph_exists ((FnV.fixed a).call (liftD k h (Num.norm (V.root M))))

/-- At depth 4k a visible pair word has k spare digits after fixing
the hidden prefix. The injection records exactly these digits. -/
theorem fiber_count (a : Inside f) (k : N M) (h : Real M) :
    accum (fiberWeights k h f) (pow (depth k)) ≤
      stretch (accum (weighted f (bucket k) (address k h)) (pow (depth k))) k := by
  let q := pow (depth k)
  let g := weighted f (bucket k) (address k h)
  let T := tickets g q
  have r : Inside g := row_in (weightedD a (bucket_in k)) _
  have b : Card (pile (pow k) (fun _ => T)) (stretch (accum g q) k) := by
    rw [←sum_const]
    exact pile_card (R:=fun _ => T) (fun _ x => ticketD r q x) (const_in _)
      (fun _ _ => ticket_card r q)
  let code := fun z => cp (spare k (lo z)) (cp (liftIndex k h (lo z)) (hi z))
  let i := Num.norm (V.root M)
  have c : Inside code := graph_exists ((spareD k i.lo).cp ((liftD k h i.lo).cp i.hi))
  apply (ticket_card (fiber_in a k h) q).le b c
  · rintro _ ⟨j,t,l,y,rfl⟩
    simp only [code,lo_cp,hi_cp]
    refine ⟨_,_,(spare_spec k j).1,⟨_,_,addr_lt _ _,?_,rfl⟩,rfl⟩
    change t < g (liftIndex k h j)
    unfold g weighted
    rw [lift_bucket,ite_eq_left rfl]
    exact y
  rintro _ _ ⟨i,x,l,_,rfl⟩ ⟨j,y,u,_,rfl⟩ e
  simp only [code,lo_cp,hi_cp] at e
  obtain ⟨p,b⟩ := cp_inj e
  obtain ⟨r,rfl⟩ := cp_inj b
  rw [lift_inj l u r p]
end MartinLR.Recovery.Hidden

import MartinLR.ReplayCoverage
import MartinLR.Grid.Scheduler
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
noncomputable section
namespace MartinLR.Replay
open Classical Computes Hyp
open MartinLR.Grid.Schedule.Replay (Catalogue)
open MartinLR.Grid.Schedule.Replay
open FirstJump.Minima.Internal (RandomMinimum)
universe u
variable {M : Model.{u}} {w x y z r s t m P K : Real M} {i j k l d n e g : N M}
variable {Γ : Type u} {A : Ctx M Γ} {X Y Z : Γ → Real M} {I J : Γ → N M}
variable {F : Real M → M.obj} {f h : Fn M}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
open MartinLR.Grid.Schedule.Walk (contains)
open Weighted (Catalog)
variable {o b c : Fn M} {B : Catalog w}
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
open Weighted (indexB qUnits dyadicB firstTime)
variable {A D : Real M} {p q v : N M}

theorem denom_eq (a : n ≤ k) (b : ev n ≤ j) (p q v : N M) :
    stretch (times v (plus (times (pow j) p) (times (pow (IU823FO.cut j (ev n))) q))) (ev k) =
      stretch (times (stretch (plus (stretch p (ev n)) q)
        (ev (IU823FO.cut k n))) v) j := by
  obtain ⟨l,rfl⟩ := apart b
  rw [power_left,power_left,Exit.cut_plus,times_comm _ v,←Weighted.right_shift,←Weighted.right_shift]
  apply congrArg (times v)
  rw [stretch_add,stretch_add,stretch_add,←stretch_assoc p (ev n),units_at a,
    stretch_swap p,←stretch_assoc q l,←stretch_assoc q (ev _),←units_at a,
    ←add_assoc,comm l (ev n),comm (ev (IU823FO.cut k n)) (plus (ev n) l)]

def oldCharge (b Q L : Fn M) (k n : N M) :=
  times (stretch (plus (stretch (b n) (ev n)) (Q n))
    (ev (IU823FO.cut k n))) (L n)

def newCharge (b Q L : Fn M) (j n : N M) :=
  times (L n) (plus (times (pow j) (b n)) (times (pow (IU823FO.cut j (ev n))) (Q n)))

theorem old_in (b' : Inside b) (q' : Inside c) (l' : Inside f) (k : N M) :
    Inside (oldCharge b c f k) := by
  let i := Num.norm (V.root M)
  let u := (Num.const k).cut i
  exact graph_exists (timesD (stretchD
    ((stretchD ((FnV.fixed b').call i) (i.add i)).add ((FnV.fixed q').call i))
    (u.add u)) ((FnV.fixed l').call i))

theorem new_in (b' : Inside b) (q' : Inside c) (l' : Inside f) (j : N M) :
    Inside (newCharge b c f j) := by
  let i := Num.norm (V.root M)
  let u := (Num.const j).cut (i.add i)
  exact graph_exists (timesD ((FnV.fixed l').call i)
    ((timesD (Num.const (pow j)) ((FnV.fixed b').call i)).add
      (timesD (stretchD (Num.const 1) u) ((FnV.fixed q').call i))))

theorem cost_change (b' : Inside b) (q' : Inside c) (l' : Inside f)
    (p : ∀ n, n < k → ev n ≤ j)
    (v : sigma k (oldCharge b c f k) ≤ stretch q (plus (ev k) l)) :
    sigma k (newCharge b c f j) ≤ times (times q (pow l)) (pow j) := by
  have z := old_in b' q' l' k
  have y := new_in b' q' l' j
  have e := sigma_eq (n:=k) (Weighted.scale_inside (ev k) y) (Weighted.scale_inside j z)
    (fun n g => denom_eq (le_of_lt g) (p n g) _ _ _)
  rw [Weighted.sigma_scale _ y,Weighted.sigma_scale _ z] at e
  apply cancel_stretch (n:=ev k)
  rw [e,times_comm _ (pow j),power_left,times_comm q,power_left,stretch_swap _ j,←stretch_assoc q l,
    comm l (ev k)]
  exact stretch_mono _ v

theorem cost (v : Weighted.InputWitness F P w A m B e r D) :
    Catalogue.WeightedCost w r (indexB B m A e · r) (qUnits B m r) ev := by
  intro L h a
  obtain ⟨p,q⟩ := price_code h
  let H := fun t n s => L (Cyl t n) s
  obtain ⟨C,t⟩ := v.sums (L:=H) a q (fun _ _ _ _ g => by simp only [H,cyl_eq g])
  refine ⟨C,fun k s t₀ u => ?_⟩
  have h₀ : Inside (fun n => L (Cyl r n) s) :=
    graph_exists (h.atD (cylD (RV.const r) (Num.norm (V.root M))) (Num.const s))
  obtain ⟨b',q'⟩ := Weighted.internalCosts B m A r e
  exact cost_change b' q' h₀ u (t k s)

theorem inputs (v : Weighted.InputWitness F P w A m B e r D) :
    (replay B).Inputs r (first m) (rest m) D (firstTime (join A r) e) :=
  Catalogue.fixed (cutoff_in B m A r e) (Weighted.internalCosts B m A r e).2
    (even_in M) (coverage v) (cost v)

end MartinLR.Replay

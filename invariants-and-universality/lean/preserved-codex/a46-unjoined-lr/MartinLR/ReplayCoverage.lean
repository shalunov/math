import MartinLR.ReplayLists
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

theorem all_times (B : Catalog w) (m r : Real M) (n j : N M) :
    (replay B).allTimes r (first m) (rest m) n j =
      Weighted.inUnion (Weighted.clopen B m) n j r :=
  funext fun z => propext (exists_congr fun l => and_congr Iff.rfl (read_exact B m r n j l z))

theorem units_at (a : j ≤ n) : plus (ev j) (ev (IU823FO.cut n j)) = ev n := by
  obtain ⟨q,rfl⟩ := apart a
  rw [Exit.cut_plus,ev,ev,ev,add_swap]

theorem union_charge (a : j ≤ n) (b : stretch p (ev (IU823FO.cut n j)) ≤ q) :
    times (pow (ev n)) p ≤ times q (times (pow j) (pow j)) := by
  have h : times (pow j) (pow j) = pow (ev j) := by
    rw [power_left,ev,pow,pow,stretch_assoc]
  rw [h,times_comm q,power_left,power_left,←units_at a,comm (ev j),stretch_assoc]
  exact stretch_mono _ b

theorem coverage (b : Weighted.InputWitness F P w A m B e r D) :
    (replay B).Coverage r (first m) (rest m) D (firstTime (join A r) e)
      (indexB B m A e · r) (qUnits B m r) ev := by
  intro n _
  have p := b.atTime n
  refine ⟨p.1,p.2.1,(read_exact B m r _ _ _ _).mpr p.2.2.1,fun j v => ?_⟩
  obtain ⟨c,h⟩ := b.selected.sizes n j v
  rw [all_times,c.value]
  exact union_charge v h

theorem cutoff_in (B : Catalog w) (m A r : Real M) (e : N M) :
    Inside (indexB B m A e · r) :=
  graph_exists ((Weighted.clopenTables B m).exponentD (Weighted.reader A e)
    (Num.norm (V.root M)) (RV.const r))

theorem even_in (M : Model.{u}) : Inside (ev (M:=M)) :=
  graph_exists ((Num.norm (V.root M)).add (Num.norm (V.root M)))

end MartinLR.Replay

import MartinLR.ReplayPrices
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

def Transcript (K w r m D z : Real M) (B : Catalog w) :=
  ∃ e, (∀ d a, (∃ s, MartinLR.Grid.Schedule.First (join w r) e d a s) ↔ a ≤ Cubical.rank z d) ∧
    ∃ (C : Course M) (J : Journal C (join w r) e)
      (y : C.o = bit (join (join w r) (first m))),
      C.K = K ∧ C.Z = z ∧ C.P.descriptions = (replay B).rows ∧
      C.g = lists (replay B).rows r ∧ C.P.Effective w e ∧
      MartinLR.Grid.Schedule.Reader.Positive w C.P.reader ∧
      J.Scheduled K D (rest m) (J.observer (replay B) (join_l _ _) (join_r _ _) y)

theorem transcript (k : Full K) (l : TLe K w) (t₀ : TLe (MartinLR.Grid.Schedule.Cut.table K) w)
    (v : MarkedWitness F (onePlus K) w A m P B e r D z) :
    Transcript K w r m D z B := by
  have j := jump_row k (l.trans (join_l _ _)) v.suffix
  have u := v.input
  exact scheduler k l t₀ (replay B) v.minimum.mark j u.above u.clock v.retained
    (random_down ((degree_eq _ _).mp j).1 u.random)
    (cutoff_in B m A r e) (Weighted.internalCosts B m A r e).2
    (even_in M) (coverage u) (cost u)

end MartinLR.Replay

import MartinLR.Transfer.FirstBoundary
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy
namespace Visits
variable {K X w U Z X₀ Y A₀ Z₀ : Real M} {e i j z k t x v r : N M} {C : Course M} {a b f g o : Fn M}

variable (J : Journal C (join w X) e) (O : Observations Y)
variable {D D' T T' : Real M} {c m u : N M}

open Engine

variable {d p q b' a' : N M}

theorem beforeTotal (d p q b : N M) : Schedule.Before d p q b ∨ Schedule.Before q b d p :=
  (total _ _).imp_right le_of_lt

theorem rankCross (a : a'<Cubical.rank Z d) (s : ¬Schedule.Before d (S a') p b') :
    b' ≤ Cubical.rank Z p := by
  rcases total p d with l|l
  · apply (total _ _).resolve_right
    intro h
    exact s (earlier_trans (right_end (Z:=Z) l (le_of_lt a)) (stretch_mono _ (Sle.mpr h)))
  have u : Schedule.Before p b' d (S a') := (beforeTotal _ _ _ _).resolve_left s
  have v := earlier_trans u (earlier_trans (stretch_mono d (Sle.mpr a))
    (Journal.extended Z (le_of_lt l)))
  exact (total _ _).resolve_right (fun h => nlt v (stretch_lt p h))

theorem no_cross (h : i<J.last k) (v : AtCall J k c x t)
    (l : ¬Schedule.Before (dep c) (Walk.addr c) ((J.board k).depth i) ((J.board k).left i)) :
    Schedule.Before ((J.board k).depth i) (S ((J.board k).left i)) (dep c) (Walk.addr c) := by
  obtain ⟨j,r,_,a,b⟩ := starts J v
  rcases total i j with (e|e)|e
  · subst j
    exact (l a).elim
  · exact earlier_trans (((J.known r).2.2.2.2.2 i e).1) b
  have z := ((J.known (le_of_lt h)).2.2.2.2.2 j e).1
  exact (l (earlier_trans a (earlier_trans
    (stretch_mono _ (le_of_lt (IU823FO.next _))) z))).elim

theorem gap (h : i<J.last k) (v : AtCall J k c x t) (l : Cut.Limit C.K (cutOf c))
    (g : j<pow (Flow.block c (lo x)))
    (r : ¬Schedule.Before (Flow.level c (lo x)) (Flow.cell c (lo x) j)
      ((J.board k).depth i) ((J.board k).left i)) :
    Schedule.Before ((J.board k).depth i) (S ((J.board k).left i))
      (Flow.level c (lo x)) (Flow.cell c (lo x) j) := by
  apply Classical.byContradiction
  intro n
  have a := ((J.transcript k).1.2.2 i h).2
  obtain ⟨y,_,b⟩ := child_call J v l (j:=j) ⟨g,rankCross a n⟩
  apply n
  have w := no_cross J h b (by rw [branchDepth,branchLeft]; exact r)
  rwa [branchDepth,branchLeft] at w

theorem level_small (v : AtCall J k c x t) (l : Cut.Limit C.K (cutOf c)) :
    Flow.level c (lo x) ≤ J.resolution k := by
  have z := (live_iff v.2.2.1 (Flow.block c (lo x)) 0).mpr ⟨pow_pos _,zle _⟩
  obtain ⟨_,_,g⟩ := child_call J v l z
  obtain ⟨i,h,d,_⟩ := starts J g
  rw [branchDepth] at d
  exact ll d (J.width h)

end Visits
end MartinLR.Transfer

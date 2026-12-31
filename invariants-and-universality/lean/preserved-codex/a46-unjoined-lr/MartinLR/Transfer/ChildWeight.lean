import MartinLR.Transfer.Partition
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

variable {q l d z' : N M}

def portion (k c q j : N M) := share J k (branchAt C c q j 0)

theorem portionD (k c q : N M) : Block.Table (portion J k c q) := by
  have b := partPC ((kon c).pair ((kon q).pair ident.left))
    (kon (C.δ (Walk.key c 0)) : Computes C.o _)
  have h := sharePC J (kon k) b ident.right
  intro Γ A I U i u
  have a := (FnV.fixed h.1).call (i.cp u)
  simp only [lo_cp,hi_cp] at a
  exact a

theorem portion_eq (k c q j i : N M) :
    portion J k c q j i =
      if InPart c q j ((J.board k).depth i) ((J.board k).left i) then J.amount k i else 0 := by
  unfold portion share Within InPart
  rw [branchDepth,branchLeft]

theorem child_share (k c q j z : N M) :
    share J k (branchAt C c q j z)=portion J k c q j := by
  funext i
  rw [portion_eq]
  unfold share Within InPart
  rw [branchDepth,branchLeft]

theorem empty_part (l : j<pow (Flow.block c q))
    (a : ¬live C.Z (dep c) (Walk.addr c) (Flow.block c q) j) (b : i<J.last k) :
    portion J k c q j i = 0 := by
  rw [portion_eq]
  exact ite_eq_right (fun u => a (livePart J b l u))

theorem sum_portion (h : i<J.last k) (v : AtCall J k c x t) (u : Cut.Limit C.K (cutOf c)) :
    sigma (pow (Flow.block c (lo x))) (fun j => portion J k c (lo x) j i) = share J k c i := by
  have s : Inside (fun j => portion J k c (lo x) j i) := graph_exists (portionD J k c (lo x) (Num.norm (V.root M)) (Num.const i))
  unfold share
  split
  next a =>
    obtain ⟨j,l,b⟩ := place J h v u a
    refine Eq.trans (sigma_eq s (Trials.only_in j (J.amount k i)) ?_) (Trials.single _ l)
    intro y _
    rw [portion_eq,Trials.onlyAt]
    by_cases g : j=y
    · subst y
      rw [ite_eq_left b,ite_eq_left rfl]
    rw [ite_eq_right g,ite_eq_right (fun q => g (disjoint b q))]
  next a =>
    refine Eq.trans (sigma_eq s (inside_const (0:N M)) ?_) ?_
    · intro j l
      rw [portion_eq,ite_eq_right (fun q => a (inParent q l))]
    rw [sum_const]
    grind

end Visits
end MartinLR.Transfer

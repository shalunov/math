import MartinLR.Transfer.PriorCheck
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

def Active (C : Course M) (c x j : N M) :=
  live C.Z (dep c) (Walk.addr c) (Flow.block c (lo x)) j

theorem activePC (c x : N M) (i : Computes C.o f) :
    Check C.o (fun z => Active C c x (f z)) := by
  have b := (kon c).pair ((kon (lo x)).pair i)
  apply ((Check.lt i (kon (pow (Flow.block c (lo x))))).both
    (Check.eq (C.run.gate.ap b) (kon 1))).congr
  intro z
  rw [←show (Walk.index (frame c (lo x) (f z)) < pow (Walk.bits (frame c (lo x) (f z))) ∧
      gate C.Z (frame c (lo x) (f z))=1) ↔ Active C c x (f z) from Flow.active _ _ _ _]
  simp only [Walk.index,frame,Walk.bits,lo_cp,hi_cp,Flow.block]
  rfl

def Branches (k c x t : N M) (a : Fn M) :=
  ∀ j, Active C c x j → lo x<lo (a j) ∧
    AtCall J k (branchAt C c (lo x) j (a j)) (a j) (stackAt C c (lo x) j (a j) t)

theorem branches (v : AtCall J k c x t) (l : Cut.Limit C.K (cutOf c)) :
    ∃ a, Computes C.o a ∧ Branches J k c x t a := by
  let P := fun j p => ¬(Active C c x j ∧ ¬Present J k c x t j p)
  have q : Check C.o (fun z => P (lo z) (hi z)) :=
    ((activePC c x ident.left).both (presentPC J k c x t ident.left ident.right).neg).neg
  have ex (j : N M) : ∃ p, P j p := by
    by_cases a : Active C c x j
    · obtain ⟨y,h,⟨n,w⟩,_,_,b⟩ := child_call J v l a
      obtain ⟨r,g⟩ := (prior_iff J k _ _ _).mp b
      refine ⟨cp y (cp n r),fun p => p.2 ?_⟩
      simp only [Present,lo_cp,hi_cp]
      exact ⟨h,w,g⟩
    exact ⟨0,fun p => a p.1⟩
  obtain ⟨a,r,b⟩ := RR.Internal.choose_check (P:=P) q ex
  refine ⟨_,r.left,fun j h => ?_⟩
  have s : Present J k c x t j (a j) := Classical.byContradiction (fun u => b j ⟨h,u⟩)
  refine ⟨s.1,⟨_,s.2.1⟩,?_,?_,(prior_iff J _ _ _ _).mpr ⟨_,s.2.2⟩⟩
  · exact v.2.1.split _ _ _
  rw [branchLeft,branchDepth]
  exact h.2

end Visits
end MartinLR.Transfer

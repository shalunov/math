import MartinLR.Transfer.MarkFrame
import MartinLR.Transfer.Rule
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1700000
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

variable {β n w' : N M}

namespace Book
variable {y a' b' i' j' : N M}

def ξ (C : Course M) (c x : N M) (a : Fn M) (i j : N M) :=
  if Active C c x (i+j) then upper C c (a (i+j)) else upper C c (a i)

theorem ξIn (C : Course M) (c x i : N M) (h : Computes C.o a) :
    Inside (ξ C c x a i) := by
  have b := (kon i).add (ident (o:=C.o))
  exact ((activePC c x b).choose
    (C.run.disp.ap (keyPC (kon c) (h.ap b))).prev.right (kon _)).1

def input (D : Real M) (k c q i j : N M) (T : Real M) :=
  16*(plan c q).inverse * valAt J O k (branchAt C c q (i+j) 0) D T

theorem inputD (D : Real M) (k c q i : N M) : Scalar (input J O D k c q i) := by
  intro Γ A I X j t
  unfold input valAt
  simp only [child_share]
  apply timesD (Num.const _)
  apply sigmaD (F:=fun z h => portion J k c q (i+I z) h *
    O.values (J.board k).idAt D h (X z)) (Num.const _)
  let h := Num.norm (V.last A)
  exact timesD (portionD J k c q ((Num.const _).add j.up) h)
    (O.scalar (J.board k).idPC.1 D h t.up)

theorem inputWindow (D : Real M) (k c q i j : N M) :
    Window (coins J O k).width (input J O D k c q i j) :=
  fun _ _ b => congrArg (fun t => 16*(plan c q).inverse*t) (valWindow J O k _ D _ _ b)

theorem inputScore (D T : Real M) (k c q i j β : N M) :
    Schedule.score (coins J O k) (Cut.mask C.K β) (input J O D k c q i j) T =
      16*(plan c q).inverse * resampled J O D T k c q (i+j) β := by
  rw [←resampled_eq J O D T k c q (i+j) β 0]
  exact sum_lmul _ (measured_in (coins J O k)
    (F:=fun y => valAt J O k (branchAt C c q (i+j) 0) D (fill (Cut.mask C.K β) T y))
    (fun y => valMeasured J O k _ D (fillD (Cut.maskD _ _) (RV.const _) y))) _

theorem inputEq (D T : Real M) (k c x i j : N M) (a : Fn M) (l : i+j<pow (Flow.block c (lo x))) :
    Filtered.values (coins J O k) C.K (cutOf c) (ξ C c x a i) (R J k c (lo x)*Q J O k)
      (input J O D k c (lo x) i) j T =
      16*(plan c (lo x)).inverse * erased J O a D T k c (lo x) (i+j) := by
  rw [Filtered.values,Filtered.value,inputScore,inputScore,erased,ownMass,branchCut]
  by_cases h : Active C c x (i+j)
  · rw [ξ,ite_eq_left h,upper]
    split
    next p => rw [ite_eq_right (nlt p)]
    next p =>
      rw [ite_eq_left ((total _ _).resolve_left p)]
      grind
  simp only [vacant J O l h]
  split <;> split <;> grind

end Book
end Visits
end MartinLR.Transfer


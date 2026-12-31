import MartinLR.Transfer.ErrorWindow
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 410000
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

def Spoil (h : Inside a) (k c i : N M) (T : Real M) :=
  ErrorAt J O h k c i T (roll J O T i)

theorem spoilR (h : Inside a) (k c i : N M) : Region M (Spoil J O h k c i) := by
  intro Γ A T t
  exact (exceptionVar J O h k c i t (Binary.drawD (beginAt J O i) (width J i) (blocks J i)
    (laneD (Num.const 0) t))).congr (fun z => by rw [Spoil,Binary.read_row])

theorem spoilL (h : Inside a) (k c i : N M) (b : span J O.width k ≤ beginAt J O i) :
    Local (cp 0 (beginAt J O i + charge J i)) (Spoil J O h k c i) := by
  intro T U r
  have w : Agree T U (span J O.width k) := r.mono (ll b (ll (leP _ _) (cpR _ _)))
  unfold Spoil
  rw [Binary.read_row,Binary.read_row,
    Binary.local_draw (h:=blocks J i) (p:=beginAt J O i) (d:=width J i)
      (lane_agree 0 (refl _) r)]
  exact (error_eq J O h w _ _ _).mp

theorem spoil_sections (h : Inside a) (k c i : N M) (b : span J O.width k ≤ beginAt J O i)
    (T U : Real M) :
    Spoil J O h k c i (fill (fun j => j<beginAt J O i) T U) ↔
      ErrorAt J O h k c i T (roll J O U i) := by
  let P := fun j => j<beginAt J O i
  have p : LocalPred M P := fun j => j.lt (Num.const _)
  have w : Agree (fill P T U) T (span J O.width k) := by
    intro j l
    rw [fill_bit p,ite_eq_left (show P j from tll l b)]
  have v : roll J O (fill P T U) i=roll J O U i := by
    rw [Binary.read_row,Binary.read_row]
    apply Cubical.tab_eq (Binary.rowIn _ _ _) (Binary.rowIn _ _ _)
    intro j _
    apply rank_agree
    intro n _
    rw [Binary.tail_bit,Binary.tail_bit,lane_bit,lane_bit,fill_bit p,ite_eq_right]
    exact nlt (ll (ll (leP _ _) (leP _ _)) (cpR _ _))
  unfold Spoil
  rw [v]
  exact error_eq J O h w _ _ _

theorem fair_draw (h : Inside a) (k c i : N M) (b : span J O.width k ≤ beginAt J O i)
    (v : ∀ T, LocalPred M (ErrorAt J O h k c i T) ∧
      pow n * totalWords (pow (width J i)) (blocks J i)
        (fun w => Grid.bit (ErrorAt J O h k c i T w)) ≤ volume (pow (width J i)) (blocks J i)) :
    Thin (Spoil J O h k c i) n := by
  apply SignStream.freeze (P:=fun j => j<beginAt J O i) (fun j => j.lt (Num.const _))
    (spoilR J O h _ _ _) (spoilL J O h _ _ _ b)
  intro T
  obtain ⟨p,m⟩ := v T
  apply (lane_price 0 (Binary.price p (beginAt J O i) _ _ m)).sub
  intro U g
  have e := (spoil_sections J O h k c i b T U).mp g
  rwa [Binary.read_row] at e

end Visits
end MartinLR.Transfer

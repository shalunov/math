import MartinLR.Transfer.BranchList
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

variable {β n w' : N M}

theorem dynamicHit (O : Observations Y) {I W : Γ → N M} {R : Γ → Real M}
    (i : Num A I) (w : Num A W) (r : RV A R) :
    IU823FO.D A (fun z => O.clopen.hit (I z) (W z) (R z)) := by
  let a := (FnV.fixed O.clopen.lPC.1).call (i.cp (cylD r ((FnV.fixed O.wPC.1).call i)))
  let h := (FnV.fixed O.clopen.hPC.1).call i
  let j := Num.norm (V.last A)
  exact IU823FO.D.exN ((j.lt a.lo.up).and ((j.lt (powD h).up).and ((a.up.look j).eq w.up)))

theorem word_tally (O : Observations Y) (i n : N M) (T : Real M) :
    sigma n (fun w => Grid.bit (O.clopen.hit i w T)) ≤ pow (O.clopen.h i) := by
  obtain ⟨P,b,v⟩ := O.clopen.valid i _ ⟨T,rfl⟩
  have d : LocalPred M (fun w => O.clopen.hit i w T) :=
    fun w => O.clopen.hitD i w (RV.const _)
  have y := finite_level (n:=O.n i) d (fun _ ⟨i,h,_,e⟩ => v _ ((b.2 _).mpr ⟨i,h,e⟩))
  unfold Grid.bit
  rw [tally_eq]
  exact ll ((tally_card d n).le y (graph_exists (Num.norm (V.root M))) (fun _ c => c.1)
    (fun _ _ _ _ e => e)) (clipped_bound (Lottery.look_in _) b v _)

def wordMass (k β j w : N M) (T : Real M) :=
  Schedule.score (coins J O k) (Cut.mask C.K β)
    (fun x => Grid.bit (O.clopen.hit ((J.board k).idAt j) w x)) T

theorem wordD {I B W : Γ → N M} {R : Γ → Real M} (k : N M)
    (b : Num A B) (j : Num A I) (w : Num A W) (r : RV A R) :
    Num A (fun z => wordMass J O k (B z) (I z) (W z) (R z)) := by
  let a := (FnV.fixed (J.board k).idPC.1).call j
  let c := coins J O k
  apply sigmaD (F:=fun z i => Grid.bit (O.clopen.hit ((J.board k).idAt (I z)) (W z)
    (fill (Cut.mask C.K (B z)) (R z) (Energy.point c i)))) (Num.const _)
  apply Grid.bitD
  apply dynamicHit O a.up w.up
  let p := Num.norm (V.last A.up)
  let y := Energy.pointD c (Num.norm (V.last A))
  exact FnV.tape (Num.cond (Cut.belowD (RV.const _) b.up.up p.lo)
    (IU821FO.bitD r.up.up p) (IU821FO.bitD y.up p))

theorem word_small (k β j w : N M) (T : Real M) : wordMass J O k β j w T ≤ Q J O k := by
  have d : Measured (fun x => Grid.bit (M:=M) (O.clopen.hit ((J.board k).idAt j) w x)) :=
    fun x => Grid.bitD (O.clopen.hitD _ (Num.const _) x)
  have h := bounded_score (F:=fun x => Grid.bit (M:=M) (O.clopen.hit ((J.board k).idAt j) w x)) (coins J O k) (Cut.maskD C.K β) d (q:=1) (fun _ => by
    unfold Grid.bit; split; exact refl _; exact zle _) T
  rwa [show pow (span J O.width k)*1=pow (span J O.width k) by grind] at h

theorem word_cap (k β j n : N M) (T : Real M) :
    sigma n (fun w => wordMass J O k β j w T) ≤ pow (O.clopen.h ((J.board k).idAt j))*Q J O k := by
  let i := (J.board k).idAt j
  let V := fun w x => Grid.bit (M:=M) (O.clopen.hit i w x)
  have d : Scalar V := fun w x => Grid.bitD (O.clopen.hitD i w x)
  have b := total_bound (coins J O k) (Cut.maskD C.K β) d (n:=n)
    (q:=pow (O.clopen.h i)) (fun x => word_tally O i n x) T
  exact ll b (.inl (times_comm _ _))

end Visits
end MartinLR.Transfer

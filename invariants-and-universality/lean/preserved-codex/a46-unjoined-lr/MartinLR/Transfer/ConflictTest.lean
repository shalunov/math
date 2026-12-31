import MartinLR.Transfer.ActualConflict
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

variable {K' L' R' F' G' W' P' H' T'' : Fn M}

variable (y : C.o=IU823FO.bit Y) (key : Computes C.o (IU823FO.bit C.K))

namespace Allocation
open Chunks
variable {p s b₀ : N M} {I U' V' : Γ → N M} {R' : Γ → Real M}

def Hazard (k c q : N M) (T : Real M) :=
  ∃ j, j<(plan c q).trials ∧ Bad J O k c q j T

def Alarm (i : N M) :=
  Hazard J O (lo (point J i)) (nodeID J i) i

include y key in
theorem badPC (k : Computes C.o K') (c : Computes C.o a) (q : Computes C.o b)
    (v : Computes C.o g) (j : Computes C.o f) :
    Check C.o (fun r => Bad J O (K' r) (a r) (b r) (f r) (sample (g r))) := by
  let W := fun r l z => At J O (K' r) (a r) (b r) (f r) l z (sample (g r)) ∧
    Ambiguous J O (K' r) (a r) (b r) (f r) l z (sample (g r))
  let P := fun r => (plan (a r) (b r)).layout
  have h : Check C.o (fun r => ∃ l, l<(P r).depth ∧ ∃ z, z<(P r).count (S l) ∧ W r l z) := by
    let e := geometryPC c q
    apply checkSome _ e.depth
    apply checkSome _ (e.up.count ident.right.succ)
    let d := (ident (M:=M) (o:=C.o)).left.left
    let p := ((rollPC J O y v q).look j).ap d
    exact ((e.up.up.pick p ident.left.right ident.right).both
      (readyPC J (k.ap d) (c.ap d) (q.ap d) ident.left.right ident.right)).both
      (ambPC J O y key (k.ap d) (c.ap d) (q.ap d) ident.left.right ident.right (v.ap d) (j.ap d))
  apply h.congr
  intro z
  constructor
  · rintro ⟨l,_,i,_,p⟩
    exact ⟨l,i,p⟩
  rintro ⟨l,i,p⟩
  exact ⟨l,p.1.1.1,i,p.1.1.2.1,p⟩

include y key in
theorem alarmPC :
    Check C.o (fun r => Alarm J O (lo r) (sample (hi r))) := by
  apply checkSome _ ((blocksPC J).ap ident.left)
  exact badPC J O y key ((pointPC J).ap ident.left.left).left ((nodePC J).ap ident.left.left)
    ident.left.left ident.left.right ident.right

def extent (q : N M) := cp 0 (beginAt J O q + reserve J q)

include y in
theorem extentPC : Computes C.o (extent J O) :=
  (kon 0).pair ((beginPC J O y).add (reservePC J))

theorem alarmAt (v : AtCall J k c x t) : Alarm J O (lo x)=Hazard J O k c (lo x) := by
  obtain ⟨j,r⟩ := v.1
  have h : entry J k j=visit c x t := r
  simp only [Alarm,nodeID,selected_at J (asVisit J r),config_at J (asVisit J r),
    h,visit,lo_cp,hi_cp]

end Allocation
end Visits
end MartinLR.Transfer

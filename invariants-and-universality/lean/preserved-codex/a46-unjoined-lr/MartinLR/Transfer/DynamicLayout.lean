import MartinLR.Transfer.AtGrid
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

namespace LayoutData
variable {L : Γ → Layout M} {I J' W : Γ → N M}
structure Def (A : Ctx M Γ) (L : Γ → Layout M) : Prop where
  top : Num A (fun z => (L z).tops)
  fan : Num A (fun z => (L z).fan)
  depth : Num A (fun z => (L z).depth)
namespace Def
variable (d : Def A L)
theorem up (d : Def A L) : Def A.up (fun z => L z.1) := ⟨d.top.up,d.fan.up,d.depth.up⟩
theorem width (d : Def A L) (i : Num A I) : Num A (fun z => (L z).width (I z)) :=
  volumeD d.fan i
theorem count (d : Def A L) (i : Num A I) : Num A (fun z => (L z).count (I z)) :=
  timesD d.top (volumeD d.fan (d.depth.cut i))
theorem sizeD (d : Def A L) : Num A (fun z => (L z).size) :=
  timesD d.top (d.width d.depth)
theorem pick (d : Def A L) (a : Num A W) (l : Num A I) (i : Num A J') :
    IU823FO.D A (fun z => (L z).Pick (W z) (I z) (J' z)) := by
  let j := Num.norm (V.last A)
  let b := d.width l.s
  exact (l.lt d.depth).and ((i.lt (d.count l.s)).and (IU823FO.D.exN
    ((j.lt b.up).and (a.up.eq (((timesD l d.sizeD).up).add ((timesD i b).up.add j))))))
theorem inTop (d : Def A L) (x : Num A I) (k : Num A J') :
    IU823FO.D A (fun z => (L z).InTop (I z) (J' z)) := by
  let i := Num.norm (V.last A)
  let j := Num.norm (V.last A.up)
  let b := d.width d.depth
  exact IU823FO.D.exN ((i.lt d.depth.up).and (IU823FO.D.exN ((j.lt b.up.up).and
    (x.up.up.eq ((timesD i.up d.sizeD.up.up).add ((timesD k b).up.up.add j))))))
theorem shared (d : Def A L) (x : Num A I) (y : Num A J') :
    IU823FO.D A (fun z => (L z).Shared (I z) (J' z)) := by
  let k := Num.norm (V.last A)
  exact IU823FO.D.exN ((k.lt d.top.up).and
    ((d.up.inTop x.up k).and (d.up.inTop y.up k)))
theorem collision (d : Def A L) (n : Num A I) (w : Num A W) :
    IU823FO.D A (fun z => Collision (L z).Shared (I z) (W z)) := by
  let i := Num.norm (V.last A)
  let j := Num.norm (V.last A.up)
  exact IU823FO.D.exN ((i.lt n.up).and (IU823FO.D.exN ((j.lt i.up).and
    (d.up.up.shared (w.up.up.look j) (w.up.up.look i.up)))))
theorem covers (d : Def A L) (a : Num A I) (x : Num A J') :
    IU823FO.D A (fun z => (L z).Covers (I z) (J' z)) := by
  let l := Num.norm (V.last A)
  let i := Num.norm (V.last A.up)
  let j := Num.norm (V.last A.up.up)
  let b := d.up.up.up.width l.up.up.s
  exact IU823FO.D.exN (IU823FO.D.exN ((d.up.up.pick a.up.up l.up i).and
    (IU823FO.D.exN ((j.lt b).and (x.up.up.up.eq ((timesD i.up b).add j))))))
theorem occupied (d : Def A L) (n : Num A I) (w : Num A W) (x : Num A J') :
    IU823FO.D A (fun z => (L z).Occupied (I z) (W z) (J' z)) := by
  let i := Num.norm (V.last A)
  exact (d.collision n w).neg.and (IU823FO.D.exN
    ((i.lt n.up).and (d.up.covers (w.up.look i) x.up)))
end Def
end LayoutData
end Visits
end MartinLR.Transfer

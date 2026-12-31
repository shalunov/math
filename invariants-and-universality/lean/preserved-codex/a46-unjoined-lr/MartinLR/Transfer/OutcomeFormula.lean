import MartinLR.Transfer.Outcome
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 360000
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

open Chunks Spacing
variable {s p h u₀ : N M}

variable {I H U' B' : Γ → N M} {R' : Γ → Real M}

variable {B : Catalogue w} (v : TLe (join w X) Y) (v' : TLe A₀ Y) (y' : C.o=IU823FO.bit Y)
variable (eq : C.g = lists B.rows X)



variable {R₀ R₁ : Real M} {b₀ d₀ y₀ p₀ p₁ : N M}
variable {σ : N M} {Sig : Γ → N M}

variable {k' c' x' t' l' u' s' r' : N M}
namespace Slots
variable {K' L' R'' F' G' W' P' H' T'' N' : Fn M}
open Register Register.Sequence
variable {m' n' q' : N M}
open CDF.Kernel
variable (key : Computes C.o (IU823FO.bit C.K))
variable {S' U'' : Fn M}
namespace Forecast
variable {R R'₀ : Real M} {R₂ R₃ : Γ → Real M} {δ : Fn M} {V' : N M → Move M}

theorem regionAt (z : Num A I) (i : Num A H) :
    IU823FO.D A (fun x => region (I x) (H x)) :=
  (i.lt z.lo.lo).and ((z.lo.hi.look i).eq (Num.const 1))

theorem dimensionD (z : Num A I) :
    Num A (fun x => dimension (I x)) :=
  tallyD (P:=fun x => region (I x)) (regionAt z.up (Num.norm (IU823FO.V.last A))) z.hi.hi.lo

theorem projectionD (v : Computes o (IU823FO.bit K)) (z : Num A I) (t : RV A R₂) :
    RV A (fun x => projection K (I x) (R₂ x)) := by
  let w := Num.norm (IU823FO.V.last A)
  let p := Register.rowPC v (decodePC ident.left.left) ident.left.right.right.left ident.right
  let h := (FnV.fixed p.1).call (z.up.cp w.lo)
  simp only [lo_cp,hi_cp] at h
  exact FnV.tape (IU821FO.bitD t.up (h.cp w.hi))

theorem outcomeD (v : Computes o (IU823FO.bit K)) (z : Num A I) (t : RV A R₂) :
    Num A (fun x => outcome K (I x) (R₂ x)) := by
  let w := z.hi.hi.hi.hi.hi.lo
  let i := Mesh.packD z.hi.hi.lo (projectionD v z t) (dimensionD z)
  exact w.hi.look (Num.cond (i.lt w.lo) i w.lo)

theorem tagD (z : Num A I) : Num A (fun x => tagOf (I x)) :=
  let w := z.hi.hi.hi.hi.hi.hi
  w.lo.cp (w.hi.lo.cp (w.hi.hi.lo.cp w.hi.hi.hi.lo))

variable {R₄ R₅ : Γ → Real M}
theorem entryD (v : Computes o (IU823FO.bit K)) (z : Num A I) (d : RV A R₂)
    (t : RV A R₃) (u : RV A R₄) : Num A (fun x => entry K (I x) (R₂ x) (R₃ x) (R₄ x)) :=
  let w := z.hi.hi.hi.hi.hi.hi.hi.hi.hi.hi.hi
  w.lo.cp ((cylD d w.hi.lo).s.cp ((cylD d w.hi.hi).s.cp (z.hi.hi.hi.hi.lo.cp
    ((outcomeD v z t).cp (outcomeD v z u)))))

theorem possibleD (v : Computes o (IU823FO.bit K)) (r : RV A R₂) (d : RV A R₃)
    (z : Num A I) (w : Num A H) :
    IU823FO.D A (fun x => Possible K (R₂ x) (R₃ x) (I x) (H x)) := by
  let t := (RV.view (IU823FO.V.last A)).up
  let u := RV.view (IU823FO.V.last A.up)
  apply IU823FO.D.exR
  apply IU823FO.D.exR
  exact (mapsD v z.up.up (Num.const 1) r.up.up t).and
    ((mapsD v z.up.up (Num.const 0) r.up.up u).and (w.up.up.eq (entryD v z.up.up d.up.up t u)))

theorem earlierD (z : Num A I) (i : Num A H) :
    IU823FO.D A (fun x => earlierRows (I x) (H x)) :=
  (i.lt z.hi.lo.lo).and ((z.hi.lo.hi.look i).eq (Num.const 1))

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer

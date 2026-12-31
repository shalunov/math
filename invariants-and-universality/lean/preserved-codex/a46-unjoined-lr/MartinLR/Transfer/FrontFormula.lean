import MartinLR.Transfer.CellTest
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

variable {R S W : Γ → Real M}

theorem equalD (x : RV A R) (y : RV A S) :
    IU823FO.D A (fun i => R i=S i) := by
  let r := Num.norm (V.last A)
  apply (IU823FO.D.allN (r:=fun i j => IU823FO.bit (R i) j=IU823FO.bit (S i) j)
    ((IU821FO.bitD x.up r).eq (IU821FO.bitD y.up r))).congr
  intro i
  exact ⟨Real.by_bit,fun h _ => by rw [h]⟩

def segment (K : Real M) (a f : Fn M) (n : N M) (R X Y : Real M) :=
  (∀ i, i<n → live (value (a i) R Y) → maps K (hi (value (a i) R Y)) (f i) X Y) ∧
  ∀ r, (∀ i, i<n → ¬touches (value (a i) R Y) r) → lane r X=lane r Y

theorem segmentD (v : Computes o (IU823FO.bit K)) (p : Inside a) (q : Inside f)
    (n : Num A I) (r : RV A R) (x : RV A S) (y : RV A W) :
    IU823FO.D A (fun i => segment K a f (I i) (R i) (S i) (W i)) := by
  let j := Num.norm (V.last A)
  let w := Num.norm (V.last A.up)
  let g := valueD ((FnV.fixed p).call j) r.up y.up
  apply IU823FO.D.and
  · exact IU823FO.D.allN ((j.lt n.up).imp ((liveD g).imp
      (mapsD v g.hi ((FnV.fixed q).call j) x.up y.up)))
  apply IU823FO.D.allN
  apply IU823FO.D.imp
  · exact IU823FO.D.allN ((w.lt n.up.up).imp
      (touchesD (valueD ((FnV.fixed p).call w) r.up.up y.up.up) j.up).neg)
  exact equalD (laneD j x.up) (laneD j y.up)

include y' key

theorem segment_iff (f : Fn M) (n : N M) (R T U : Real M) :
    segment C.K (report J O) f n R T U ↔
      Front C.K (Allocation.scale J) (program J O f R) n T U := by
  simp only [segment,Front,running J O y' key f,touches_iff J O y' key f]
  exact and_congr (forall_congr' fun i => imp_congr_right fun _ =>
    imp_congr_right fun h => (read_program J O y' key h U).accept C.K T) Iff.rfl

theorem frontD (p : Inside f) (n : Num A I) (r : RV A R) (x : RV A S) (y : RV A W) :
    IU823FO.D A (fun i => Front C.K (Allocation.scale J) (program J O f (R i)) (I i) (S i) (W i)) :=
  (segmentD key (reportPC J O y' key).1 p n r x y).congr fun _ => segment_iff J O y' key _ _ _ _ _

end Slots
end Book
end Visits
end MartinLR.Transfer

import MartinLR.Transfer.Move

/-! The global row graph. Constraints on all assignments are
conjoined and every row outside the selected sets is copied literally.
The finite version copies all currently unassigned rows. -/
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 330000
set_option maxRecDepth 5000
open FirstJump.AttainmentInternal FirstJump.Minima.Internal
open RR.Internal (Positive bounded_stage)
open Computes


open MartinLR.Grid MartinLR.Hyp Schedule Schedule.Replay Schedule.Walk
open RR.Internal RR.Internal.Cubical RR.Internal.Listing.Lottery.Shift.Energy

namespace Register
variable {K : Real M} {U W : N M → Prop} {i j r k l m n h y : N M} {f b g o : Fn M}

open CDF.Kernel
variable {T T' Y R X Z : Real M} {I J : Γ → N M} {X' Y' : Γ → Real M}

variable {a b' u q t : N M} {P Q : Fn M} {W' : N M → Fn M}
  {F : Real M → N M}
open Mesh
variable {G : Real M → N M} {d θ μ s s' t' : N M} {L L' : Real M → Real M → Prop}
  {c : Coins r} {D E : Γ → N M}
variable {B B' R' O : Real M}
open BitOrder

namespace Sequence
variable {scale : Fn M} {V : N M → Move M} {J : Real M → N M → Move M}
open Move

def Changed (V : N M → Move M) (i r : N M) := (V i).active ∧ (V i).touched r

def Front (K : Real M) (scale : Fn M) (V : N M → Move M) (n : N M) (X Y : Real M) :=
  (∀ i, i<n → (V i).active → Accept K scale (V i) X Y) ∧
  ∀ r, (∀ i, i<n → ¬Changed V i r) → lane r X=lane r Y

def Whole (K : Real M) (scale : Fn M) (J : Real M → N M → Move M) (X Y : Real M) :=
  (∀ i, (J Y i).active → Accept K scale (J Y i) X Y) ∧
  ∀ r, (∀ i, ¬Changed (J Y) i r) → lane r X=lane r Y

def Sound (K : Real M) (scale : Fn M) (V : N M → Move M) :=
  ∀ i, (V i).active → RegularAt K scale (V i)

def Ordered (V : N M → Move M) :=
  ∀ i j, i<j → (V i).active → (V j).active → Fresh (V i) (V j)

def FirstRow (J : Real M → N M → Move M) :=
  ∀ Y Z, lane 0 Y=lane 0 Z → J Y=J Z

theorem copied (p : ∀ Y, Sound K scale (J Y)) (z : Whole K scale J X Y) :
    lane 0 X=lane 0 Y :=
  z.2 0 (fun _ h => (p _ _ h.1).avoids h.2)

theorem comparison (v : Full K) (p : ∀ Y, Sound K scale (J Y)) (d : FirstRow J)
    (w : Whole K scale J R B) (y : Whole K scale J R' B')
    (z : (Hierarchy.order v).Same i B B') (u : MartinLof O B') :
    (lane i R=lane i R' → lane i B=lane i B') ∧
    (MartinLof O R' → Before (lane i R) (lane i R') → Before (lane i B) (lane i B')) := by
  by_cases b : i=0
  · subst i
    rw [←copied p w,←copied p y]
    exact ⟨id,fun _ => id⟩
  have l : Hyp.Lt K 0 i := ((Cut.linear v i 0).resolve_left b).resolve_left (v.2.2 i)
  have e := d B B' (z 0 l)
  rw [Whole,e] at w
  by_cases h : ∃ j, Changed (J B') j i
  · obtain ⟨j,b',r⟩ := h
    exact Move.compare v (p _ _ b') r (w.1 j b') (y.1 j b') z u
  have t : ∀ j, ¬Changed (J B') j i := fun j g => h ⟨j,g⟩
  rw [←w.2 i t,←y.2 i t]
  exact ⟨id,fun _ => id⟩

theorem strict (v : Full K) (p : ∀ Y, Sound K scale (J Y)) (d : FirstRow J)
    (O : Real M) : Pool.StrictAtRandom (Hierarchy.order v).rows O (Whole K scale J) := by
  intro a b y t rb rt e q h
  exact increasing e (fun _ z => (comparison v p d q h z rt).1)
    (fun _ z => (comparison v p d q h z rt).2 rb)

theorem unique (v : Full K) (p : ∀ Y, Sound K scale (J Y)) (d : FirstRow J)
    (w : Whole K scale J R B) (y : Whole K scale J R B') (u : MartinLof O B') : B=B' :=
  unique_rows (Hierarchy.order v) (fun _ z => (comparison v p d w y z u).1 rfl)

theorem zero (K : Real M) (scale : Fn M) (V : N M → Move M) (X : Real M) :
    Front K scale V 0 X X := ⟨fun _ w => (lt0 _ w).elim,fun _ _ => rfl⟩

theorem unused (d : ¬(V n).active) (u : Front K scale V n X Y) : Front K scale V (S n) X Y := by
  refine ⟨fun i h a => ?_,fun r g => u.2 r (fun i b => g _ (IU823FO.trans b (next n)))⟩
  exact u.1 i ((ltS.mp h).resolve_left (fun e => d (e ▸ a))) a

theorem update (v : Full K) (p : Sound K scale V) (q : Ordered V)
    (t : (V n).active) (e : Front K scale V n X Y)
    (m : Trial.Map (tally (V n).area (V n).span) (V n).span
      (Rates.invDelta (scale (V n).group)) ((V n).rule Y) ((V n).threshold Y)
      ((V n).sign=1) R B) :
    Front K scale V (S n) (replace K (V n).area (V n).span R X)
      (replace K (V n).area (V n).span B Y) := by
  constructor
  · intro i a l
    rcases ltS.mp a with rfl|j
    · exact enter v (p _ t) m X
    exact unchanged v (p _ l) (p _ t) (q _ _ j l t) (e.1 i j l) _ _
  intro r u
  have a : ¬(V n).touched r := fun l => u n (next _) ⟨t,l⟩
  rw [replace_else K (p _ t).dom _ _ _ a,replace_else K (p _ t).dom _ _ _ a]
  exact e.2 r (fun i b => u _ (IU823FO.trans b (next n)))

end Sequence
end Register
end MartinLR.Transfer

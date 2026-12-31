import MartinLR.Transfer.ChargeTotal

/-! The exact block relation is extensional on the rows of the
block and triangular up to each row in the model order. -/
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

theorem on_rows (u : Inside g) (v : 2≤d) (y : Same h R R') (z : Same h B B')
    (w : Trial.Map h n d g θ (s=1) R B) :
    Trial.Map h n d g θ (s=1) R' B' := by
  unfold Trial.Map at *
  split
  next e =>
    rw [ite_eq_left e] at w
    intro i b
    rw [←y _ b,←z _ b,w _ b]
  next e =>
    rw [ite_eq_right e] at w
    have r := regular (s=1) (Block.portionD u θ) v n h
    rw [graph_iff r] at w ⊢
    intro i b
    rw [←y _ b,←z _ b,←law_eq r b (packed n (show Same i B B' from fun j l =>
      z j (IU823FO.trans l b)))]
    exact w i b

theorem compare_rows (u : Inside g) (v : 2≤d) (b : i<h) (z : Same i B B')
    (w : Trial.Map h n d g θ (s=1) R B) (p : Trial.Map h n d g θ (s=1) R' B')
    (y : MartinLof O (lane i B')) :
    (lane i R=lane i R' → lane i B=lane i B') ∧
    (MartinLof O (lane i R') → Before (lane i R) (lane i R') → Before (lane i B) (lane i B')) := by
  by_cases j : θ=0
  · rw [Trial.Map,ite_eq_left j] at w p
    rw [←w _ b,←p _ b]
    exact ⟨id,fun _ => id⟩
  have r := regular (s=1) (Block.portionD u θ) v n h
  rw [Trial.Map,ite_eq_right j,graph_iff r] at w p
  have t := w i b
  rw [law_eq r b (packed n z)] at t
  exact ⟨fun e => CDF.unique (e ▸ t) (p i b) y,fun a => CDF.separated t (p i b) a⟩

theorem extract_lane (K : Real M) (w : LocalPred M U) (l i : N M) (B : Real M) :
    lane i (extract K U l B)=lane (row K U l i) B := by
  apply Real.by_bit
  intro j
  rw [lane_bit,lane_bit,extract_bit K w,lo_cp,hi_cp]

theorem extract_prior (v : Full K) (w : LocalPred M U) (b : U i) (p : i<l)
    (j : (Hierarchy.order v).Same i B B') :
    Same (place K U l i) (extract K U l B) (extract K U l B') := by
  intro r a
  rw [extract_lane K w,extract_lane K w]
  apply j
  have r' := ordered v w a (bounded v w b p)
  rwa [recover v w b p] at r'

theorem replace_else (K : Real M) (w : LocalPred M U) (l : N M) (R B : Real M)
    (u : ¬(U i ∧ i<l)) : lane i (replace K U l R B)=lane i B := by
  apply Real.by_bit
  intro j
  rw [lane_bit,lane_bit,replace_bit K w,lo_cp,ite_eq_right u]

end Register
end MartinLR.Transfer

import MartinLR.Transfer.RowMap

/-! One scheduled assignment. Its two row sets separate the
parameters from the variables assigned by the integral equation. -/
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

structure Move (M : Model.{u}) where
  active : Prop
  group : N M
  span : N M
  area : N M → Prop
  past : N M → Prop
  rule : Real M → Fn M
  threshold : Real M → N M
  sign : N M

namespace Move
variable {a₀ b₀ : Move M} {scale : Fn M}

def touched (a : Move M) (i : N M) := a.area i ∧ i<a.span

def Params (a : Move M) (Y Z : Real M) :=
  a.rule Y=a.rule Z ∧ a.threshold Y=a.threshold Z

structure RegularAt (K : Real M) (scale : Fn M) (a : Move M) : Prop where
  dom : LocalPred M a.area
  large : 2≤Rates.invDelta (scale a.group)
  defined : ∀ Y, Inside (a.rule Y)
  frozen : ∀ Y Z, (∀ i, a.past i → lane i Y=lane i Z) → a.Params Y Z
  earlier : ∀ i j, a.past i → a.touched j → Hyp.Lt K i j
  avoids : ¬a.touched 0

def Accept (K : Real M) (scale : Fn M) (a : Move M) (X Y : Real M) :=
  Trial.Map (tally a.area a.span) a.span (Rates.invDelta (scale a.group)) (a.rule Y)
    (a.threshold Y) (a.sign=1) (extract K a.area a.span X) (extract K a.area a.span Y)

def Fresh (a b : Move M) :=
  ∀ i, b.touched i → ¬a.touched i ∧ ¬a.past i

theorem unchanged (v : Full K) (h : RegularAt K scale a₀) (w : RegularAt K scale b₀)
    (m : Fresh a₀ b₀) (p : Accept K scale a₀ X Y) (R B : Real M) :
    Accept K scale a₀ (replace K b₀.area b₀.span R X) (replace K b₀.area b₀.span B Y) := by
  obtain ⟨x,t⟩ := h.frozen Y (replace K b₀.area b₀.span B Y)
    (fun i q => (replace_else K w.dom _ _ _ (fun j => (m i j).2 q)).symm)
  have y (X R : Real M) : Same (tally a₀.area a₀.span) (extract K a₀.area a₀.span X)
      (extract K a₀.area a₀.span (replace K b₀.area b₀.span R X)) := by
    intro i j
    obtain ⟨a,b,_⟩ := locate v h.dom j
    rw [extract_lane K h.dom,extract_lane K h.dom]
    exact (replace_else K w.dom _ _ _ (fun z => (m _ z).1 ⟨a,b⟩)).symm
  rw [Accept,←x,←t]
  exact on_rows (h.defined _) h.large (y _ _) (y _ _) p

theorem enter (v : Full K) (h : RegularAt K scale a₀)
    (m : Trial.Map (tally a₀.area a₀.span) a₀.span (Rates.invDelta (scale a₀.group))
      (a₀.rule Y) (a₀.threshold Y) (a₀.sign=1) R B) (X : Real M) :
    Accept K scale a₀ (replace K a₀.area a₀.span R X) (replace K a₀.area a₀.span B Y) := by
  obtain ⟨x,t⟩ := h.frozen Y (replace K a₀.area a₀.span B Y)
    (fun i q => (replace_else K h.dom _ _ _ (fun j => v.1.1.2.1 i (h.earlier _ _ q j))).symm)
  rw [Accept,←x,←t]
  exact on_rows (h.defined _) h.large (fun i q => (assigned v h.dom _ R X i q).symm)
    (fun i q => (assigned v h.dom _ B Y i q).symm) m

theorem compare (v : Full K) (h : RegularAt K scale a₀) (u : a₀.touched i)
    (w : Accept K scale a₀ R B) (p : Accept K scale a₀ R' B')
    (z : (Hierarchy.order v).Same i B B') (y : MartinLof O B') :
    (lane i R=lane i R' → lane i B=lane i B') ∧
    (MartinLof O R' → Before (lane i R) (lane i R') → Before (lane i B) (lane i B')) := by
  obtain ⟨g,t⟩ := h.frozen B B' (fun j e => z j (h.earlier _ _ e u))
  rw [Accept,←g,←t] at p
  let j := place K a₀.area a₀.span i
  have e (Y) : lane j (extract K a₀.area a₀.span Y)=lane i Y := by
    rw [extract_lane K h.dom,recover v h.dom u.1 u.2]
  have b := compare_rows (h.defined _) h.large (bounded v h.dom u.1 u.2)
    (extract_prior v h.dom u.1 u.2 z) w p (by rw [e]; exact random_lane y i)
  rw [e,e,e,e] at b
  exact ⟨b.1,fun d => b.2 (random_lane d _)⟩

end Move
end Register
end MartinLR.Transfer

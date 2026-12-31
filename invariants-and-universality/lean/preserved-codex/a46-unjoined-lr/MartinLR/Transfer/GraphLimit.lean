import MartinLR.Transfer.FirstPin

/-! The closedness of a single assignment only needs finite use
of its parameter table. No assumption on dyadic uniqueness enters. -/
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

def pullUse (K : Real M) (U : N M → Prop) (n k : N M) :=
  S (sigma k (fun i => cp (row K U n (lo i)) (hi i)))

theorem pull (K : Real M) (d : LocalPred M U) (n k : N M)
    (e : Agree X Y (pullUse K U n k)) :
    Agree (extract K U n X) (extract K U n Y) k := by
  intro i h
  rw [extract_bit K d,extract_bit K d]
  apply e
  have w := Num.norm (IU823FO.V.root M)
  have b : Inside (fun i => cp (row K U n (lo i)) (hi i)) :=
    graph_exists ((((FnV.fixed (rowIn K d n)).call w.lo)).cp w.hi)
  exact ltS.mpr (Bill.member b h)

def LocalParams (a : Move M) :=
  ∀ Y, ∃ k, ∀ Z, Agree Y Z k → a.Params Y Z

theorem assignment {a : Move M} (v : LocalPred M a.area) (d : LocalParams a)
    (u : ∀ k, ∃ R B, Agree X R k ∧ Agree Y B k ∧ Accept K scale a R B) :
    Accept K scale a X Y := by
  let h := tally a.area a.span
  obtain ⟨b,g⟩ := d Y
  have p (k : N M) : ∃ R B, Agree R (extract K a.area a.span X) k ∧
      Agree B (extract K a.area a.span Y) k ∧
      Trial.Map h a.span (Rates.invDelta (scale a.group)) (a.rule Y) (a.threshold Y)
        (a.sign=1) R B := by
    obtain ⟨R,B,r,y,t⟩ := u (b+pullUse K a.area a.span k)
    obtain ⟨f,l⟩ := g B (y.mono (leP _ _))
    rw [Accept,←f,←l] at t
    exact ⟨_,_,pull K v a.span _ (fun _ e => (r _ (tll e (leQ _ _))).symm),
      pull K v a.span _ (fun _ e => (y _ (tll e (leQ _ _))).symm),t⟩
  rw [Accept,Trial.Map]
  split
  next e =>
    apply recognize (n:=a.span)
    intro k
    obtain ⟨R,B,w,y,t⟩ := p (cp h (a.span+k))
    rw [Trial.Map,ite_eq_left e] at t
    rw [←local_pack w,←local_pack y,packed _ t]
  next e =>
    intro k
    obtain ⟨R,B,w,y,t⟩ := p (cp h (a.span+k))
    rw [Trial.Map,ite_eq_right e] at t
    exact keep w y (t k)

def Nearby (K : Real M) (scale : Fn M) (J : Real M → N M → Move M)
    (X Y : Real M) :=
  ∀ k, ∃ n R B, k≤n ∧ Agree X R k ∧ Agree Y B k ∧ Section K scale J n R B

structure Stable (K : Real M) (scale : Fn M) (J : Real M → N M → Move M) : Prop where
  sound : ∀ Y, Sound K scale (J Y)
  row : ∀ Y i, ∃ k, ∀ Z, Agree Y Z k → ∀ j, j≤i → J Z j=J Y j
  rule : ∀ Y i, (J Y i).active → LocalParams (J Y i)
  deadline : ∀ r, ∃ k, ∀ Y i, k≤i → ¬Changed (J Y) i r

theorem limit (a : Stable K scale J) (e : Nearby K scale J X Y) :
    Whole K scale J X Y := by
  constructor
  · intro i w
    apply assignment (a.sound _ _ w).dom (a.rule _ _ w)
    intro k
    obtain ⟨m,p⟩ := a.row Y i
    obtain ⟨n,R,B,u,r,b,g⟩ := e (S i+(k+m))
    have j := p B (b.mono (ll (leQ _ _) (leQ _ _))) i (refl _)
    have f := g.1 i (Sle.mp (ll (leP _ _) u))
    rw [j] at f
    exact ⟨R,B,r.mono (ll (leP _ _) (leQ _ _)),b.mono (ll (leP _ _) (leQ _ _)),f w⟩
  intro i d
  obtain ⟨q,v⟩ := a.deadline i
  obtain ⟨m,p⟩ := a.row Y q
  apply Real.by_bit
  intro j
  obtain ⟨n,R,B,u,r,b,g⟩ := e (S (cp i j)+m)
  have h : lane i R=lane i B := by
    apply g.2
    intro l _
    rcases total q l with y|y
    · exact v _ _ y
    rw [Changed,p B (b.mono (leQ _ _)) l (le_of_lt y)]
    exact d _
  have y := congrArg (fun z => IU823FO.bit z j) h
  have c := Sle.mp (leP (S (cp i j)) m)
  rw [lane_bit,lane_bit] at y
  rw [lane_bit,lane_bit,r _ c,b _ c,y]

end Sequence
end Register
end MartinLR.Transfer

import MartinLR.Grid.Ledger
open IU16410 IU823FO IU821FO IU8111 IU8114
open RR.Internal RR.Internal.Listing RR.Internal.Listing.Lottery
open RR.Internal.Listing.Lottery.Shift RR.Internal.Listing.Lottery.Shift.Energy
open FirstJump.Transfer.Internal FirstJump.Internal.Estimates
noncomputable section
namespace MartinLR.Grid
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical
set_option maxHeartbeats 245000
set_option maxRecDepth 4500
variable {f g : Fn M} {a b c d i j k n m q t x y z : N M}

namespace Schedule.Walk
open Computes MartinLR.Hyp RR.Internal.Cubical FirstJump.Minima.Internal
variable {o : Fn M} {Z K w U Y : Real M} {e : N M}

def gate (Z : Real M) (b : N M) : N M :=
  bit (boundary (addr (lo b)) (bits b) (index b) ≤ rank Z (dep (lo b)+bits b))

theorem rankPC (z : Computes o (IU823FO.bit Z)) (u : Computes o f) :
    Computes o (fun i => rank Z (f i)) := by
  have t := ident (o:=o) |>.right.right
  have d := t.add t
  apply Computes.loop (s:=fun _ => appendBit Z) u (kon 0)
  refine ((Check.eq (z.ap ident.right.left) (kon 0)).choose d d.succ).cong (fun i => ?_)
  unfold appendBit ev
  split <;> rfl

theorem gatePC (z : Computes o (IU823FO.bit Z)) : Computes o (gate Z) := by
  have h := ident (o:=o)
  let b := bitsPC h
  have y := (mulPC h.left.right.right.right.left (powerPC b)).add h.right.right
  have p := rankPC z (h.left.right.right.left.add b)
  refine ((Check.le y p).choose (kon 1) (kon 0)).cong (fun i => ?_)
  unfold gate bit boundary addr index dep
  simp only [plus_eq]

theorem gate_live (Z : Real M) (b : N M) :
    (index b < pow (bits b) ∧ gate Z b = 1) ↔
      live Z (dep (lo b)) (addr (lo b)) (bits b) (index b) := by
  unfold gate live
  apply and_congr_right
  intro _
  unfold bit
  split
  next h => exact iff_of_true rfl h
  next h => exact iff_of_false (fun u => nz u.symm) h

theorem gate_cross (q : ∀ d a, (∃ s, First U e d a s) ↔ a ≤ rank Z d)
    (b : N M) : gate Z b = 1 ↔ ∃ s, First U e (dep (lo b)+bits b)
      (boundary (addr (lo b)) (bits b) (index b)) s := by
  rw [q]
  unfold gate
  by_cases h : boundary (addr (lo b)) (bits b) (index b) ≤ rank Z (dep (lo b)+bits b)
  · exact iff_of_true (bit_eq h) h
  exact iff_of_false (fun u => nz (u.symm.trans (bit_ne h))) h

def machine (K Z : Real M) (d leaf : Fn M) : Ops M :=
  ⟨d,leaf,reserveOp K,gate Z⟩

theorem ready (a : TLe K w) (b : TLe w Y) (z : TLe Z Y)
    (d : Computes (IU823FO.bit w) f) (u : Computes (IU823FO.bit Y) g) :
    (machine K Z f g).Effective (IU823FO.bit Y) := by
  have w' : Computes (IU823FO.bit Y) (IU823FO.bit w) := b
  exact ⟨w'.trans d,u,reservePC (w'.trans a),gatePC z⟩

/-- The complete tree evaluator is uniform over the state and root
    node. A leaf action can depend on all current data. All cuts,
    sibling decisions and reservation updates are computed here. -/
theorem evaluator (h : Full K) (a : TLe K w) (c : TLe (Cut.table K) w)
    (b : TLe w Y) (z : TLe Z Y) (u : Computes (IU823FO.bit Y) g) :
    ∃ d : Fn M, Computes (IU823FO.bit w) d ∧ (machine K Z d g).Correct K ∧
    ∃ F : Fn M, Computes (IU823FO.bit Y) F ∧ ∀ n x,
      (machine K Z d g).Reaches (visit n x 0) (done (F (cp n x)) 0) := by
  obtain ⟨d,t,v⟩ := Cut.tablePC h c
  exact ⟨d,t,v,Ops.compiler h (ready a b z t u) v⟩
end Schedule.Walk

end MartinLR.Grid

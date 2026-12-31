import MartinLR.Transfer.StackOracle

/-! Deterministic slot placement. Every visit reserves enough slots
for an interval of any parent visited earlier, plus a blank. The
unused positions stay blank, independently of all scheduling bits. -/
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

def lanesAt (q : N M) := Schedule.lanes (Allocation.scale J q)
def room (m : N M) := S (sigma m (lanesAt J))
def start (m : N M) := sigma m (room J)
def number (m i : N M) := start J m+i

theorem lanesPC : Computes C.o (lanesAt J) :=
  powerPC (mulPC (kon 24) (sPC J))
theorem roomPC : Computes C.o (room J) :=
  (MartinLR.Weighted.sigmaPC (F:=fun _ => lanesAt J) ident ((lanesPC J).ap ident.right)).succ
theorem startPC : Computes C.o (start J) :=
  MartinLR.Weighted.sigmaPC (F:=fun _ => room J) ident ((roomPC J).ap ident.right)

theorem available (e : q<m) (b : i≤lanesAt J q) : i<room J m :=
  ltS.mpr (ll b (Register.Bill.member (lanesPC J).1 e))

theorem lower (m i : N M) : m≤number J m i := by
  have v : sigma m (fun _ => (1:N M))≤start J m :=
    sigma_mono (inside_const _) (roomPC J).1 (fun j _ => one_le_of_pos (ltS.mpr (zle _)))
  rw [sum_const,show m*1=m by grind] at v
  exact ll v (leP _ _)

theorem advance (e : m<n) (b : i<room J m) (j : N M) : number J m i<number J n j := by
  have d := CDF.prefix_le (roomPC J).1 (Sle.mpr e)
  rw [sigmaS (roomPC J).1] at d
  exact tll (strictR _ b) (ll d (leP _ _))

theorem equal (a : i<room J m) (b : j<room J n) (e : number J m i=number J n j) :
    m=n ∧ i=j := by
  rcases total m n with (rfl|g)|g
  · exact ⟨rfl,cancel e⟩
  · exact (ne_of_lt (advance J g a _) e).elim
  exact (ne_of_lt (advance J g b _) e.symm).elim

def base (q l z : N M) := marker J (root J q) (nodeID J q) (args J q) (stack J q) l z
def pos (q l z i : N M) := number J (base J q l z) i

theorem basePC (q : Computes C.o a) (l : Computes C.o b) (z : Computes C.o f) :
    Computes C.o (fun r => base J (a r) (b r) (f r)) := by
  let w := (configPC J).ap q
  let c := w.right.left
  let x := w.right.right.left
  let m := fanPC c x.left
  let v := mulPC ((mulPC z m).add (slotPC m (kon 1))) (chunkPC c x.left l)
  exact (branchPC J ((pointPC J).left.ap q) c x w.right.right.right v).left

theorem posPC (q : Computes C.o a) (l : Computes C.o b) (z : Computes C.o f)
    (i : Computes C.o g) : Computes C.o (fun r => pos J (a r) (b r) (f r) (g r)) :=
  ((startPC J).ap (basePC J q l z)).add i

def Entry (T : Real M) (q j l z : N M) :=
  0<q ∧ Ticket J O T (root J q) (nodeID J q) (args J q) (stack J q) j l z

theorem entry (h : Ticket J O T k c x t j l z) :
    Entry J O T (lo x) j l z := by
  obtain ⟨k',c',x',t'⟩ := real_call J h.visit
  rw [Entry,k',c',x',t']
  exact ⟨tll (ltS.mpr (zle _)) (ll (J.increments _) (call_bound J h.visit).1),h⟩

theorem early (h : Entry J O T q j l z) : q<base J q l z := by
  have e := (spans J O h.2).1
  rwa [(from_args J h.1).1] at e

theorem allocate (h : Entry J O T q j l z) (b : i≤lanesAt J q) :
    i<room J (base J q l z) := available J (early J O h) b

end Slots
end Book
end Visits
end MartinLR.Transfer

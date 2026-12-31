import MartinLR.Transfer.Packet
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

def blank (M : Model.{u}) : Move M :=
  ⟨False,0,0,fun _ => False,fun _ => False,fun _ _ => 0,fun _ => 0,0⟩

def raw (T : Real M) (d u : N M) :=
  let q := group d
  issue J O T (root J q) (nodeID J q) (args J q) (stack J q)
    (draw d) (level d) (place d) (trial d) u

def program (f : Fn M) (T : Real M) (m : N M) :=
  if code J O T m=0 then blank M else raw J O T (code J O T m) (f m)

theorem active (f : Fn M) :
    (program J O f T m).active ↔ happens J O T m := by
  rw [←active_iff J O,program]
  split
  next h => exact ⟨False.elim,fun e => False.elim (e h)⟩
  next h => exact ⟨fun _ => h,fun _ => True.intro⟩

theorem action_eq (h : ActionAt J O T m q j l z i) (f : Fn M) :
    program J O f T m =
      issue J O T (root J q) (nodeID J q) (args J q) (stack J q) j l z i (f m) := by
  rw [program,ite_eq_right ((active_iff J O).mpr ⟨q,j,l,z,i,h⟩),read J O h]
  simp only [raw,group,draw,level,place,trial,tag,lo_cp,hi_cp]

theorem group_eq (f : Fn M) (T : Real M) (m : N M) :
    (program J O f T m).group=group (code J O T m) := by
  by_cases h : happens J O T m
  · obtain ⟨q,j,l,z,i,w⟩ := h
    rw [action_eq J O w,read J O w]
    simp only [issue,action,group,tag,lo_cp,(from_args J w.1.1).1]
  rw [program,absent J O h,ite_eq_left rfl,group,lo_zero];rfl

theorem bound (h : ActionAt J O T m q j l z i) :
    i<Schedule.lanes (plan (nodeID J q) (lo (args J q))).s := by
  rw [(from_args J h.1.1).1]
  exact h.2.1

include y' in
theorem read_row (f : Fn M) (h : same J O n T U) (b : m≤n) :
    program J O f T m=program J O f U m := by
  by_cases v : happens J O T m
  · obtain ⟨_,_,_,_,_,a⟩ := v
    rw [action_eq J O a,action_eq J O (persists J O y' h b a),same_issue J O y' h b a]
  rw [program,program,←stable J O y' h b,absent J O v,ite_eq_left rfl,ite_eq_left rfl]

include y' in
theorem row (f : Fn M) : FirstRow (program J O f) := by
  intro T U h
  funext m
  exact read_row J O y' f (n:=m) (fun _ _ => by rw [h]) (refl _)

theorem local_rule (h : (program J O f T m).active) : LocalParams (program J O f T m) := by
  obtain ⟨_,_,_,_,_,a⟩ := (active J O _).mp h
  rw [action_eq J O a]
  exact local_params J O _ _ _ _ _ _ _ _ _ _

include eq in
theorem sound (f : Fn M) (T : Real M) :
    Sound C.K (Allocation.scale J) (program J (J.observer B v v' y') f T) := by
  let O := J.observer B v v' y'
  intro m h
  obtain ⟨_,_,_,_,_,a⟩ := (active J O _).mp h
  rw [action_eq J O a]
  exact regular_action J v v' y' eq a.1.2.visit a.1.2.lim a.1.2.ready
    (phase_space J O a.1.2) (bound J O a) _ _

end Slots
end Book
end Visits
end MartinLR.Transfer

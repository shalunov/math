import MartinLR.Transfer.ExcludeSecond
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 1600000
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
variable {R₄ R₅ : Γ → Real M}
variable {d₁ x₁ : Real M} {E : Real M → Prop} {e₁ : N M}
variable (L : Reports.Slots x₁ d₁ E e₁)
open IU8114.Finite
variable {F : Real M} {name : N M}
namespace Numeric
variable {P : N M → Prop} {W V₀ : Γ → Fn M}

def Idle (a : Fn M) (r : N M) (T : Real M) :=
  ∀ m, m<lo (a r) → ¬touches (value (a m) T T) r

def Sheet (K : Real M) (a f : Fn M) (X T : Real M) :=
  (∀ m, live (value (a m) T T) → maps K (hi (value (a m) T T)) (f m) X T) ∧
  ∀ r, Idle a r T → lane r X=lane r T

def Pinned (K : Real M) (a f : Fn M) :=
  ∀ Z R T, MartinLof Z R → Sheet K a f R T → ∀ m,
    History K a f m R T ∧ ∀ Y, History K a f m R Y → value (a m) R Y=value (a m) T T

def Tested {K : Real M} (h : Full K) (a : Fn M) :=
  ∀ f : Fn M, Inside f → Inverse.Cost (Sheet K a f) 1 ∧
    (∀ Z, Pool.StrictAtRandom (Hierarchy.order h).rows Z (Sheet K a f)) ∧ Pinned K a f

include y' key
theorem untouched (T : Real M) (r : N M) (f : Fn M) :
    Idle (report J O) r T ↔ ∀ m, ¬Changed (program J O f T) m r := by
  unfold Idle
  simp only [touches_iff J O y' key f]
  refine ⟨fun g m w => ?_,fun g m _ => g m⟩
  obtain ⟨_,_,_,_,_,t⟩ := (active J O _).mp w.1
  apply g m _ w
  simp only [report,lo_cp]
  exact reserved J O t w.2

theorem sheet_eq (f : Fn M) :
    Sheet C.K (report J O) f=Whole C.K (Allocation.scale J) (program J O f) := by
  funext X T
  apply propext
  simp only [Sheet,untouched J O y' key _ _ f,Whole,running J O y' key f]
  exact and_congr (forall_congr' fun i => imp_congr_right fun b =>
    (read_program J O y' key b T).accept C.K X) Iff.rfl

include eq
theorem tested : Tested C.order (report J (J.observer B v v' y')) := by
  let O := J.observer B v v' y'
  intro f p
  refine ⟨?_,?_,?_⟩
  · rw [sheet_eq J O y' key];exact price J v v' y' eq key p
  · rw [sheet_eq J O y' key];exact strict J v v' y' eq f
  intro Z R T r s m
  rw [sheet_eq J O y' key] at s
  have j := (history_iff J O y' key m f R T).mpr (history J v v' y' eq s m)
  refine ⟨j,fun Y a => ?_⟩
  rw [value_same J v v' y' eq key r a j,value_eq J O y' key,value_eq J O y' key]
  have q := Sequence.copied (sound J v v' y' eq _) s
  by_cases b : happens J O R m
  · obtain ⟨_,_,_,_,_,w⟩ := b
    have e : same J O m R T := fun _ _ => by rw [q]
    obtain ⟨u,r⟩ := same_draw J O y' e (refl _) w
    rw [read_frame J O w,read_frame J O (persists J O y' e (refl _) w),u,r]
  have e : same J O m R T := fun _ _ => by rw [q]
  dsimp only [frame]
  rw [←stable J O y' e (refl _),absent J O b,ite_eq_left rfl,ite_eq_left rfl]
end Numeric

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer

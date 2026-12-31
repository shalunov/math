import MartinLR.Transfer.SameHistory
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

include eq

theorem detail_same (lim : Cut.Limit C.K (cutOf c)) (b : Branches J k c x t (branch J k c x t))
    (a : Usable J k c (lo x) l z) (v₀ : Spaced s n (Chunks.offset c (lo x))) (g : i<n)
    (h : ∀ r, priorArea J (branch J k c x t) k c (lo x) l z s i r → lane r T=lane r U)
    (j r : N M) :
    let O := J.observer B v v' y'
    data J O k c x t j l z s i r T=data J O k c x t j l z s i r U := by
  intro O
  have e := past_bits J _ h
  have p := pick_same J v v' y' eq a b lim v₀ g e r
  dsimp only [data,choice]
  rw [p,frozen J v v' y' eq lim (branchIn J _ _ _ _) e]

include key in
theorem value_same (x : MartinLof Z R)
    (a : History C.K (report J (J.observer B v v' y')) f m R T)
    (b : History C.K (report J (J.observer B v v' y')) f m R U) :
    let O := J.observer B v v' y'
    value (report J O m) R T=value (report J O m) R U := by
  intro O
  have h := (history_iff J O y' key _ _ _ _).mp a
  have h' := (history_iff J O y' key _ _ _ _).mp b
  have g := same_run C.order (sound J v v' y' eq _ _) (definable J O y' key _ _) x h h'
  rw [value_eq J O y' key,value_eq J O y' key]
  by_cases l : happens J O R m
  · obtain ⟨q,j,l,z,i,w⟩ := l
    have act := (active J O f).mpr (show happens J O R m from ⟨_,_,_,_,_,w⟩)
    have p := prior h h' g (refl m) act
    rw [action_eq J O w] at p
    rw [read_frame J O w,read_frame J O w]
    apply congrArg (cp _)
    let d := w.1.2
    have y := detail_same J v v' y' eq d.lim (branch_ok J d.visit d.lim) d.ready
      (phase_space J O d) (bound J O w) p j
      (sampleRank (nodeID J q) q (rankStart J O q j) i R)
    rw [(from_args J w.1.1).1] at y
    exact y
  dsimp only [frame]
  rw [absent J O l,ite_eq_left rfl,ite_eq_left rfl]

theorem history (a : Whole C.K (Allocation.scale J)
    (program J (J.observer B v v' y') f) R T) (m : N M) :
    let O := J.observer B v v' y'
    Run C.K (Allocation.scale J) (program J O f R) m R T := by
  intro O
  have s := sound J v v' y' eq f
  exact runs C.order (s R) (ordered J O eq f R) (row J O y' f _ _ (Sequence.copied s a).symm) a m

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer

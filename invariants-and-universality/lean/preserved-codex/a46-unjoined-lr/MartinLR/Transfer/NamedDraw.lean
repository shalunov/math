import MartinLR.Transfer.Reveal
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
variable {R₄ R₅ : Γ → Real M}
variable {d₁ x₁ : Real M} {E : Real M → Prop} {e₁ : N M}
variable (L : Reports.Slots x₁ d₁ E e₁)
open IU8114.Finite
variable {F : Real M} {name : N M}
variable (allowed : E U)
variable (written : Implements (join d₁ U) e₁ (report J (J.observer B v v' y')))
variable (actual : Joint.graph L C.K U R T) (rand : MartinLof Z R)

def named (q j : N M) :=
  cp q (cp (Walk.exponent (nodeID J q)) (cp (Walk.height (nodeID J q)) j))

def betAt (R F U : Real M) (p name m : N M) (K : Real M) :=
  Signs.atBit (bid L K R F p name) U (L.pos m)

include y' key allowed written
theorem named_at (h : ActionAt J (J.observer B v v' y') T m q j l z i) :
    live (Joint.ticket L U T m) ∧ tagOf (hi (Joint.ticket L U T m))=named J q j := by
  let O := J.observer B v v' y'
  rw [Joint.ticket,Joint.correct L allowed written]
  refine ⟨(running J O y' key (Joint.sign L U) _ _ _).mpr
    ((active J O _).mpr ⟨_,_,_,_,_,h⟩),?_⟩
  unfold tagOf
  rw [info_at J O y' key h]
  simp only [details,named,lo_cp,hi_cp]

theorem live_at (h : live (Joint.ticket L U T m)) :
    happens J (J.observer B v v' y') T m := by
  let O := J.observer B v v' y'
  rw [Joint.ticket,Joint.correct L allowed written,running J O y' key (Joint.sign L U),active] at h
  exact h

theorem belongs (g : Entry J (J.observer B v v' y') T q j l z)
    (h : live (Joint.ticket L U T m)) (e : tagOf (hi (Joint.ticket L U T m))=named J q j) :
    ∃ i, i<lanesAt J q ∧ pos J q l z i=m := by
  let O := J.observer B v v' y'
  obtain ⟨q',j',l',z',i,a⟩ := live_at J v v' y' key L allowed written h
  have d := (named_at J v v' y' key L allowed written a).2.symm.trans e
  have t := cp_inj d
  have u := t.1
  have w := (cp_inj (cp_inj t.2).2).2
  subst q' j'
  obtain ⟨rfl,rfl⟩ := Allocation.unique_pick ((entry_iff J O).mp a.1).2.2.1.2.2
    ((entry_iff J O).mp g).2.2.1.2.2
  exact ⟨i,a.2⟩

include eq
theorem paid_rate (h : live (Joint.ticket L U T m)) :
    2≤factor (hi (Joint.ticket L U T m)) := by
  let O := J.observer B v v' y'
  rw [Joint.ticket,Joint.correct L allowed written] at h ⊢
  have a := (running J O y' key (Joint.sign L U) _ _ _).mp h
  rw [(read_program J O y' key a T).rate]
  exact (sound J v v' y' eq _ _ _ a).large

include actual rand

theorem predict_at (h : ActionAt J (J.observer B v v' y') T m q j l z i) (F : Real M) (p : N M) :
    Possible C.K R (guess L F p m (Cyl U (L.pos m))) (hi (Joint.ticket L U T m))
      (betAt L R F U p (named J q j) m C.K) := by
  have g := named_at J v v' y' key L allowed written h
  obtain ⟨d,a⟩ := possible C.order (paid_rate J v v' y' eq key L allowed written g.1) R
    (guess L F p m (Cyl U (L.pos m)))
  have w (d) := reveal (d:=d) J v v' y' eq key L allowed written actual rand
    (F:=F) (p:=p) (i:=L.pos m) (name:=named J q j)
  obtain ⟨n,b,_,_,v⟩ := ((w _).mp (accepts_bid L key ⟨d,(w d).mpr ⟨m,rfl,g.1,g.2,a⟩⟩))
  obtain rfl := position_unique L b
  exact v

theorem outside (g : Entry J (J.observer B v v' y') T q j l z)
    (F : Real M) (p : N M)
    (a : ∀ i, i<lanesAt J q → n≠L.pos (pos J q l z i)) :
    Signs.atBit (bid L C.K R F p (named J q j)) U n=0 := by
  apply idle
  rintro ⟨d,w⟩
  obtain ⟨m,b,h,t,_⟩ := (reveal J v v' y' eq key L allowed written actual rand).mp w
  obtain ⟨i,l,e⟩ := belongs J v v' y' key L allowed written g h t
  exact a _ l (by rw [e,b])

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer

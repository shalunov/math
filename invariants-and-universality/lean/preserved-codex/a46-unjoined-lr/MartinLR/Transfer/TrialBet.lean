import MartinLR.Transfer.TrueSign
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
variable (access : Computes C.o (Joint.sign L U))
variable (right : ∀ m, n≤m → Agree (guess L F p m (Cyl U (L.pos m))) D (L.len m))


def assigned (U : Real M) (q l z : N M) :=
  look (look (packet J (Joint.sign L U) q) l) z

theorem after_root (h : Ticket J O T k c x t j l z) (i : N M) :
    k<lo x ∧ lo x<pos J (lo x) l z i := by
  have b := ll (J.increments k) (call_bound J h.visit).1
  exact ⟨Sle.mp b,tll (early J O (Slots.entry J O h)) (lower J _ _)⟩

theorem lanes (h : AtCall J k c x t) :
    lanesAt J (lo x)=Schedule.lanes (plan c (lo x)).s := by
  rw [lanesAt,Allocation.scale,node_id J h]

include eq key allowed written actual rand access right

theorem trial_bet (h : n≤k) (g : Allocation.Safe J (J.observer B v v' y') D T k c x t j l z)
    (s : i<lanesAt J (lo x)) :
    let O := J.observer B v v' y'
    let m := pos J (lo x) l z i
    let d := betAt L R F U p (named J (lo x) j) m C.K
    0<Signs.prior d ∧ 0<Signs.target d ∧
      (Signs.sampled d=Signs.prior d → Signs.actual d (Joint.sign L U m)=Signs.target d) ∧
      (ActualWin J O D T k c x t j l z (assigned J L U (lo x) l z) i →
        Signs.count d (Signs.prior d) (Joint.sign L U m)) := by
  intro O m d
  have q := Book.ticket J O g.1
  have a := Slots.entry J O q
  have w : ActionAt J O T m (lo x) j l z i := ⟨a,s,rfl⟩
  have b := predict_at J v v' y' eq key L allowed written actual rand w F p
  have t₀ := actual.1 _ (named_at J v v' y' key L allowed written w).1
  obtain ⟨h₁,h₂⟩ := after_root J O q i
  have bnd : Joint.ticket L U T m≤L.len m := by
    rw [Joint.ticket,Joint.correct L allowed written]
    exact ll (value_le J O y' key m _ _) (le_of_lt (L.reports _ allowed _ written m).1)
  have u := (right m (le_of_lt (llt h (IU823FO.trans h₁ h₂)))).mono bnd
  have i' := s
  rw [lanes J q.visit] at i'
  have e : hi (Joint.ticket L U T m)=data J O k c x t j l z (Allocation.phase J O T (lo x) j) i
      (sampleRank c (lo x) (rankStart J O (lo x) j) i T) T := by
    obtain ⟨f,r,u,t⟩ := real_call J q.visit
    rw [Joint.ticket_eq J O y' key L allowed written,read_frame J O w,hi_cp,f,r,u,t]
  obtain ⟨a',b',c',g'⟩ := sign_result J O (σ:=assigned J L U (lo x) l z)
    (Visits.ordered J B v v' y' k) g i' _ e u rand b t₀
  exact ⟨a',b',c',fun y => g' y (packet_read J O access a s)⟩

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer

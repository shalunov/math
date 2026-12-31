import MartinLR.Transfer.PrefixFormula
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

theorem before (p : L.pos m=i) (U : Real M) :
    (∀ j, j≤m → Joint.stamp L (sample (Cyl U i)) j=Joint.stamp L U j) ∧
    (∀ j, j<m → Joint.sign L (sample (Cyl U i)) j=Joint.sign L U j) := by
  subst i
  have a := agreeCyl (sample_mem (Cyl U (L.pos m)))
  constructor
  · intro j l
    have w : L.pos j≤L.pos m := by
      rcases l with rfl|h
      · exact refl _
      exact le_of_lt (L.posInc _ _ h)
    exact (Joint.stamp_local L (a.mono (ll (le_of_lt (L.before _)) w))).symm
  exact fun _ h => (a _ (L.posInc _ _ h)).symm

theorem position_unique (g : L.pos n=L.pos m) : n=m := by
  rcases total n m with (r|r)|r
  · exact r
  · exact (ne_of_lt (L.posInc _ _ r) g).elim
  exact (ne_of_lt (L.posInc _ _ r) g.symm).elim

theorem accepts_bid (key : Computes o (IU823FO.bit K))
    (h : ∃ d, Offer L K R F p name n d) :
    Offer L K R F p name n (bid L K R F p name n) := by
  dsimp only [bid]
  rw [ite_eq_left h]
  exact (min_spec (P:=Offer L K R F p name n)
    (fun d => offerD L key R F (Num.const _) (Num.const _) (Num.const _) d) h).1

theorem idle (h : ¬∃ d, Offer L K R F p name n d) :
    bid L K R F p name n=0 := by dsimp only [bid];rw [ite_eq_right h]

include eq key allowed written actual

omit eq in
theorem whole :
    let O := J.observer B v v' y'
    Whole C.K (Allocation.scale J) (program J O (Joint.sign L U)) R T := by
  intro O
  rw [←Joint.graph_eq J O y' key L allowed written]
  exact actual

theorem real_history (m : N M) :
    History C.K (Joint.stamp L U) (Joint.sign L U) m R T := by
  let O := J.observer B v v' y'
  rw [Joint.correct L allowed written,history_iff J O y' key]
  exact history J v v' y' eq (whole J v v' y' key L allowed written actual) m

theorem sheet (m : N M) :
    let O := J.observer B v v' y'
    Joint.ticket L U T m=value (report J O m) R T := by
  intro O
  let p := whole J v v' y' key L allowed written actual
  have q := Sequence.copied (sound J v v' y' eq _) p
  rw [Joint.ticket_eq J O y' key L allowed written,value_eq J O y' key]
  by_cases s : happens J O R m
  · obtain ⟨_,_,_,_,_,w⟩ := s
    have e : same J O m R T := fun _ _ => by rw [q]
    obtain ⟨u,r⟩ := same_draw J O y' e (refl _) w
    rw [read_frame J O w,read_frame J O (persists J O y' e (refl _) w),u,r]
  have e : same J O m R T := fun _ _ => by rw [q]
  dsimp only [frame]
  rw [←stable J O y' e (refl _),absent J O s,ite_eq_left rfl,ite_eq_left rfl]

include rand in
theorem reveal :
    Offer L C.K R F p name (Cyl U i) d ↔ ∃ m, L.pos m=i ∧
      live (Joint.ticket L U T m) ∧ tagOf (hi (Joint.ticket L U T m))=name ∧
      Possible C.K R (guess L F p m (Cyl U i)) (hi (Joint.ticket L U T m)) d := by
  let O := J.observer B v v' y'
  have a := Joint.correct L allowed written
  constructor
  · rintro ⟨m,b,Y,t,h⟩
    rw [Cyl,lo_tab] at b
    obtain ⟨u,s⟩ := before L b U
    have g := exchange t u s
    have j := real_history J v v' y' eq key L allowed written actual m
    rw [a] at g j
    have w := value_same J v v' y' eq key rand g j
    refine ⟨m,b,?_⟩
    rw [sheet J v v' y' eq key L allowed written actual,←w]
    dsimp only at h
    rw [u m (refl _),a] at h
    exact h
  rintro ⟨m,b,h⟩
  obtain ⟨u,s⟩ := before L b U
  refine ⟨m,by rw [Cyl,lo_tab,b],T,exchange
    (real_history J v v' y' eq key L allowed written actual m)
      (fun j t => (u j t).symm) (fun j t => (s j t).symm),?_⟩
  rw [sheet J v v' y' eq key L allowed written actual] at h
  dsimp only
  rw [u m (refl _),a]
  exact h

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer

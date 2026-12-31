import MartinLR.Transfer.Numeric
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

def score (d u : N M) (p : Prop) :=
  0<Signs.prior d ∧ 0<Signs.target d ∧
    (Signs.sampled d=Signs.prior d → Signs.actual d u=Signs.target d) ∧
    (p → Signs.count d (Signs.prior d) u)

def ReadyAt (K D T : Real M) (a f : Fn M) (name m : N M) (paid : Prop) :=
  let w := value (a m) T T
  live w ∧ tagOf (hi w)=name ∧ w≤a m ∧ 2≤factor (hi w) ∧
    ∀ Z R D' d, MartinLof Z R → maps K (hi w) (f m) R T → Agree D' D w →
     Possible K R D' (hi w) d → score d (f m) paid

def earns (w i : N M) := look w i=1

def Draw (K D T : Real M) (a f : Fn M) (name s b : N M) :=
  ∃ start w, b<start ∧ Prediction.quota s ≤ tally (earns w) (Schedule.lanes s) ∧
    (∀ i, i<Schedule.lanes s → ReadyAt K D T a f name (start+i) (earns w i)) ∧
    ∀ m, live (value (a m) T T) → tagOf (hi (value (a m) T T))=name →
      ∃ i, i<Schedule.lanes s ∧ start+i=m

def Scores (K Y D T : Real M) (a : Fn M) :=
  ∀ f, Computes (IU823FO.bit Y) f → ∀ b, ∃ q r h j, b<q ∧
    j<Prediction.draws (Prediction.scale q r h) ∧
    Draw K D T a f (cp q (cp r (cp h j))) (Prediction.scale q r h) b

theorem earnsD (w : N M) : LocalPred M (earns w) :=
  fun i => ((Num.const w).look i).eq (Num.const _)

theorem marks (h : LocalPred M P) (n : N M) :
    ∃ w, tally P n ≤ tally (earns w) n ∧ ∀ i, i<n → earns w i → P i := by
  let f := fun i => if P i then (1:N M) else 0
  have u : Inside f := graph_exists
    (Num.cond (h (Num.norm (IU823FO.V.root M))) (Num.const _) (Num.const _))
  refine ⟨tab n f,(tally_card h _).subset (tally_card (earnsD _) _) ?_,?_⟩
  · rintro i ⟨p,d⟩
    refine ⟨?_,d⟩
    rw [earns,look_tab u d];exact ite_eq_left p
  intro i d p
  rw [earns,look_tab u d] at p
  exact byContradiction fun l => ne_of_lt (show (0:N M)<1 from next 0)
    ((ite_eq_right (t:=(1:N M)) l).symm.trans p)

include y' key
theorem label (h : ActionAt J O T m q j l z i) :
    live (value (report J O m) T T) ∧ tagOf (hi (value (report J O m) T T))=named J q j := by
  refine ⟨(running J O y' key C.o _ _ _).mpr ((active J O _).mpr ⟨_,_,_,_,_,h⟩),?_⟩
  unfold tagOf
  rw [info_at J O y' key h]
  simp only [details,named,lo_cp,hi_cp]

theorem belongs (a : Entry J O T q j l z)
    (h : live (value (report J O m) T T)) (t : tagOf (hi (value (report J O m) T T))=named J q j) :
    ∃ i, i<lanesAt J q ∧ pos J q l z i=m := by
  rw [running J O y' key C.o,active] at h
  obtain ⟨q',j',l',z',i,e⟩ := h
  have d := cp_inj ((label J O y' key e).2.symm.trans t)
  have u := d.1
  have w := (cp_inj (cp_inj d.2).2).2
  subst q' j'
  obtain ⟨rfl,rfl⟩ := Allocation.unique_pick ((entry_iff J O).mp e.1).2.2.1.2.2
    ((entry_iff J O).mp a).2.2.1.2.2
  exact ⟨i,e.2⟩
end Numeric

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer

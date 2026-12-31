import MartinLR.Transfer.GoodLimit
open IU16410 IU823FO IU821FO IU8111 IU8114
noncomputable section
namespace MartinLR.Transfer
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
open Classical FirstJump.Transfer.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift
set_option maxHeartbeats 3000000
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

variable {P : N M → Prop}

def Drawn (P : N M → Prop) (c i w : N M) :=
  Lottery.Box (plan c i).trials (plan c i).layout.atoms w ∧
  ∀ j, P (cp i j) → (plan c i).layout.Occupied (plan c i).trials w j

def PriceBound (U : Tables M) (k c i : N M) :=
  let p := plan c i
  let E := Limit.Error p U (R J k c i) (Q J O k)
  LocalPred M E ∧ pow (6*p.s)*totalWords p.layout.atoms p.trials (fun z => Grid.bit (E z)) ≤
    2*volume p.layout.atoms p.trials

def Alternative (U : Tables M) (D : Real M) (k c i w : N M) :=
  Limit.Error (plan c i) U (R J k c i) (Q J O k) w ∨
  ∃ j l z, Limit.Good (plan c i) U (R J k c i) (Q J O k) w D j l z

theorem at_grid (H : Catalogue w) (u : TLe (join w X) Y) (a' : TLe A₀ Y)
    (y : C.o=IU823FO.bit Y) (v : AtLimit J (J.observer H u a' y) P D T k c x t) :
    let O := J.observer H u a' y
    ∃ a, ∃ h : Computes C.o a, Branches J k c x t a ∧
      PriceBound J O (data J O h.1 T k c (lo x)) k c (lo x) ∧
      ∀ z, Drawn P c (lo x) z → Alternative J O (data J O h.1 T k c (lo x)) D k c (lo x) z := by
  intro O
  obtain ⟨a,h,b⟩ := branches J v.1 v.2.2.1
  have m := valid_table J H u a' y v.1 v.2.2.1 h.1 T
  refine ⟨a,h,b,Limit.cost m (pow_pos _) (pow_pos _),fun z l => ?_⟩
  exact or_iff_not_imp_left.mpr (good J O v h.1 b m l.1 l.2)

theorem late_grid (H : Catalogue w) (u : TLe (join w X) Y) (a' : TLe A₀ Y)
    (y : C.o=IU823FO.bit Y) (h : Late J (J.observer H u a' y) D T) :
    let O := J.observer H u a' y
    ∃ b, ∀ k, b≤k → ∀ P, LocalPred M P →
      ∃ c x t, AtLimit J O P D T k c x t ∧
        ∃ a, ∃ h : Computes C.o a, Branches J k c x t a ∧
          PriceBound J O (data J O h.1 T k c (lo x)) k c (lo x) ∧
          ∀ z, Drawn P c (lo x) z → Alternative J O (data J O h.1 T k c (lo x)) D k c (lo x) z := by
  intro O
  obtain ⟨b,v⟩ := late_limits J y H u a' h
  refine ⟨b,fun k l P p => ?_⟩
  obtain ⟨c,x,t,g⟩ := v k l P p
  exact ⟨c,x,t,g,at_grid J H u a' y g⟩

end Visits
end MartinLR.Transfer

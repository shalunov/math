import MartinLR.Transfer.JointCopy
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
namespace Joint
variable {d₁ x₁ : Real M} {E : Real M → Prop} {e₁ : N M}
variable (L : Reports.Slots x₁ d₁ E e₁)
variable {T₀ T₁ T₂ : N M → Real M}
open IU8114.Finite
variable {R : Real M}

include y' key

theorem ticket_eq (h : E R) (a : Implements (join d₁ R) e₁ (report J O)) (T : Real M) (m : N M) :
    ticket L R T m=frame J O m T T := by
  rw [ticket,correct L h a,value_eq J O y' key]

theorem untouched_iff (h : E R) (a : Implements (join d₁ R) e₁ (report J O)) (T : Real M) (r : N M) :
    untouched L r R T ↔ ∀ m, ¬Changed (program J O (sign L R) T) m r := by
  unfold untouched ticket
  rw [correct L h a]
  simp only [touches_iff J O y' key (sign L R)]
  refine ⟨fun g m w => ?_,fun g m _ => g m⟩
  obtain ⟨_,_,_,_,_,t⟩ := (active J O _).mp w.1
  apply g m _ w
  simp only [report,lo_cp]
  exact reserved J O t w.2

theorem graph_eq (h : E R) (a : Implements (join d₁ R) e₁ (report J O)) :
    graph L C.K R=Whole C.K (Allocation.scale J) (program J O (sign L R)) := by
  funext X T
  apply propext
  simp only [graph,untouched_iff J O y' key L h a,Whole]
  unfold ticket
  rw [correct L h a]
  simp only [running J O y' key (sign L R)]
  exact and_congr (forall_congr' fun i => imp_congr_right fun b =>
    (read_program J O y' key b T).accept C.K X) Iff.rfl

include eq

theorem graph_cost (h : E R)
    (a : Implements (join d₁ R) e₁ (report J (J.observer B v v' y'))) :
    Inverse.Cost (graph L C.K R) 1 := by
  rw [graph_eq J _ y' key L h a]
  exact price J v v' y' eq key (signIn L _)

theorem graph_strict (h : E R)
    (a : Implements (join d₁ R) e₁ (report J (J.observer B v v' y'))) :
    Pool.StrictAtRandom (Hierarchy.order C.order).rows (join d₁ R) (graph L C.K R) := by
  rw [graph_eq J _ y' key L h a]
  exact strict J v v' y' eq _ _

end Joint

end Slots
end Book
end Visits
end MartinLR.Transfer

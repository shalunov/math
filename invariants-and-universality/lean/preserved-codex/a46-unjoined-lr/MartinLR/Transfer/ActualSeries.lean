import MartinLR.Transfer.FrontFormula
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

theorem generous (q : N M) : q+2≤4*Allocation.scale J q := by
  apply Grid.slack (3*q+4*Walk.exponent (nodeID J q)+4*Walk.height (nodeID J q)+38)
  change q+2+_=4*(q+Walk.exponent (nodeID J q)+Walk.height (nodeID J q)+10)
  grind

include y' eq key

theorem series (p : Inside f) :
    Series C.K (Allocation.scale J) (program J (J.observer B v v' y') f) := by
  let O := J.observer B v v' y'
  refine ⟨row J O y' f,stable_program J v v' y' eq f,(sPC J).1,generous J,?_,?_⟩
  · intro n
    refine ⟨beginAt J O n,fun T => ⟨sound J v v' y' eq f T,ordered J O eq f T,actionD J O y' f T,
      groupD J O y' f T,?_,fun _ b h => span_bound J O y' h b,capacity J O y' f T n⟩⟩
    exact fun i x y => frontD J O y' key p i (RV.const T) x y
  exact fun i x y => frontD J O y' key p i y x y

theorem price (p : Inside f) :
    Inverse.Cost (Whole C.K (Allocation.scale J) (program J (J.observer B v v' y') f)) 1 :=
  Sequence.cost C.order (series J v v' y' eq key p)

omit key in
theorem strict (f : Fn M) (Z : Real M) :
    Pool.StrictAtRandom (Hierarchy.order C.order).rows Z
      (Whole C.K (Allocation.scale J) (program J (J.observer B v v' y') f)) :=
  Sequence.strict C.order (sound J v v' y' eq f) (row J _ y' f) Z

end Slots
end Book
end Visits
end MartinLR.Transfer

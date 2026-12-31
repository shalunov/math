import MartinLR.Transfer.JointGraph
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

def History (K : Real M) (a f : Fn M) (m : N M) (X T : Real M) :=
  ∀ i, i≤m → live (value (a i) X T) →
    (i<m → maps K (hi (value (a i) X T)) (f i) X T) ∧
    ∀ r, earlierRows (hi (value (a i) X T)) r →
      (∀ j, j<i → ¬touches (value (a j) X T) r) → lane r X=lane r T

def Run (K : Real M) (δ : Fn M) (V : N M → Move M) (m : N M) (X T : Real M) :=
  ∀ i, i≤m → (V i).active →
    (i<m → Move.Accept K δ (V i) X T) ∧
    ∀ r, (V i).past r → (∀ j, j<i → ¬Changed V j r) → lane r X=lane r T

theorem exchange (h : History K a f m R T)
    (p : ∀ i, i≤m → a i=b i) (s : ∀ i, i<m → f i=g i) : History K b g m R T := by
  intro i u l
  rw [←p i u] at l ⊢
  obtain ⟨x,y⟩ := h i u l
  refine ⟨fun t => ?_,fun r w v => y r w (fun j d => ?_)⟩
  · rw [←s i t]
    exact x t
  rw [p j (ll (le_of_lt d) u)]
  exact v j d

include y' key in
theorem history_iff (m : N M) (f : Fn M) (R T : Real M) :
    History C.K (report J O) f m R T ↔ Run C.K (Allocation.scale J) (program J O f R) m R T := by
  simp only [History,Run,running J O y' key f,touches_iff J O y' key f]
  refine forall_congr' fun i => imp_congr_right fun _ => imp_congr_right fun h => ?_
  let w := read_program J O y' key h T
  rw [w.prior,w.accept C.K R]

theorem runs {V'₀ : Real M → N M → Move M} (v : Full K) (s : Sound K δ (V'₀ R)) (d : Ordered (V'₀ R))
    (p : V'₀ T=V'₀ R) (w : Whole K δ V'₀ R T) (m : N M) :
    Run K δ (V'₀ R) m R T := by
  unfold Whole at w
  rw [p] at w
  intro i _ h
  refine ⟨fun _ => w.1 i h,fun r a b => w.2 r ?_⟩
  intro j e
  rcases total i j with (rfl|u)|u
  · exact v.1.1.2.1 _ ((s i h).earlier _ _ a e.2)
  · exact (d _ _ u h e.1 r e.2).2 a
  exact b _ u e

end Forecast

end Slots
end Book
end Visits
end MartinLR.Transfer

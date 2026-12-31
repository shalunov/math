import MartinLR.Passage.Sample
open IU16410 IU823FO IU821FO IU8111 IU8114 RR.Internal
open RR.Internal.Listing RR.Internal.Listing.Lottery RR.Internal.Listing.Lottery.Shift.Energy
noncomputable section
namespace MartinLR.Weighted
universe u
variable {M : Model.{u}}
open Classical Computes
set_option maxHeartbeats 3000000
set_option maxRecDepth 5500
variable {Γ : Type u} {A : Ctx M Γ} {i j k : Γ → N M}
variable {o a b c d : Fn M} {B X Y : Real M}
variable {n m s t h p q v w x y z : N M}
open Shift
open RR.Internal.Listing.Lottery.Shift.Energy (cond)
variable {C e l : N M} {L : Real M → Table M}

variable {R V₀ U E E₀ A₀ : Fn M} {d₀ k₀ : N M}

/-- The empirical counts only need one-sided approximation at the
finitely many inspected cells. They may exceed the approximating law. -/
structure Discrepancy (R U E : Fn M) (n k d : N M) : Prop where
  realIn : Inside R
  errorIn : Inside E
  orders : ∀ g, g < k → R g ≠ 0 → Ordering n g
  below : ∀ g, g < k → R g ≤ plus (U g) (E g)
  accurate : eight (sigma k E) ≤ pow d

theorem Cell.exact_discrepancy (c : Cell R V₀ U E n k₀ d₀) :
    Discrepancy R U E n k₀ d₀ :=
  ⟨c.realIn,c.errorIn,c.valid,fun g l => ll (c.majorizes g l) (c.lower g l),c.accurate⟩

theorem Discrepancy.reads (c : Cell A₀ V₀ U E₀ n k₀ d₀)
    (b : Discrepancy R U E n k₀ d₀) (p : Level n w)
    (r : six (pow d₀) < eight (sigma k₀ R))
    (v : ten (expected R k₀ w) ≤ times (pow t) (pow d₀)) :
    candidate U n (pow t) k₀ d₀ w :=
  ⟨p,.inr ⟨c.small _,p,majority r b.accurate v
    (tail_bound b.realIn c.approxIn b.errorIn p b.below _)⟩⟩

theorem Discrepancy.bound (c : Cell A₀ V₀ U E₀ n k₀ d₀)
    (b : Discrepancy R U E n k₀ d₀) (l : Level n w)
    (a : six (pow d₀) < eight (sigma k₀ R)) :
    times (pow (cutoff U n k₀ d₀ w)) (pow d₀) ≤ twenty (expected R k₀ w) := by
  have h := cutoff_spec c.approxIn l k₀ d₀
  rcases casesN (cutoff U n k₀ d₀ w) with z | ⟨i,z⟩
  · rw [z,power_left,stretch_zero]
    have v := mass_lower b.realIn l b.orders
    have y : eight (sigma k₀ R) ≤ eight (expected R k₀ w) :=
      sum_mono (sum_mono (sum_mono v v) (sum_mono v v)) (sum_mono (sum_mono v v) (sum_mono v v))
    exact ll (six_le _) (ll (le_of_lt a) (ll y (ll (leP _ _) (leP _ _))))
  have p : i < cutoff U n k₀ d₀ w := z ▸ next _
  have v := le_of_lt (tll p h.1.1)
  have y := (total (ten (expected R k₀ w)) (times (pow i) (pow d₀))).resolve_left
    (fun g => h.2 _ p ⟨v,b.reads c l a g⟩)
  rw [z,pow_next,add_times]
  exact sum_mono (le_of_lt y) (le_of_lt y)

end MartinLR.Weighted

import MartinLR.Passage.Precision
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

variable {G F : Process M} {c₀ : Coins m} {k₀ d₀ : N M}

/-- Hypotheses on a terminal, dyadic subprobability vector on orders. -/
structure Terminal (c : Coins m) (F : Process M) (n k d : N M) : Prop where
  code : Scalar F
  known : ∀ g, g < k → Window c.width (F g)
  valid : ∀ x g, g < k → F g x ≠ 0 → Ordering n g
  total : ∀ x, sigma k (atTape F x) ≤ pow d

theorem Terminal.inside (a : Terminal c₀ F n k₀ d₀) (l : N M) (r : Real M) :
    Inside (projected c₀ F l r) := by
  have t : Scalar (fun g y => F g (patch l r y)) :=
    fun i x => a.code i (patchD (Num.const l) (RV.const r) x)
  exact mass_terms c₀ t

theorem Terminal.localCap (a : Terminal c₀ F n k₀ d₀) (l : N M) (r : Real M) :
    sigma k₀ (projected c₀ F l r) ≤ pow (plus d₀ c₀.width) := by
  let P := fun g y => F g (patch l r y)
  have t : Scalar P := fun i x => a.code i (patchD (Num.const l) (RV.const r) x)
  have z := mass_mono c₀ (Scalar.row (sumD t) k₀) (constM (pow d₀))
    (fun y => a.total (patch l r y))
  change Energy.mass c₀ (partialSum P k₀) ≤ times m (pow d₀) at z
  rw [mass_sum c₀ t,times_comm,power_left,←times_size c₀ d₀] at z
  exact z

theorem Terminal.localOrder (a : Terminal c₀ F n k₀ d₀) (l : N M) (r : Real M)
    (g : N M) (b : g < k₀) (h : projected c₀ F l r g ≠ 0) : Ordering n g := by
  apply Classical.byContradiction
  intro v
  have t : F g = (fun _ => 0) :=
    funext fun y => not_not.mp fun e => v (a.valid y g b e)
  apply h
  unfold projected Energy.cond
  rw [t]
  exact times_zero m

theorem histogram_order (c : Coins m) (G : Process M)
    (v : ∀ y, Reading.leftIn B c.width y → Ordering n (G n y)) (l : N M) (r : Real M)
    (d g : N M) (h : scaledHist c (Reading.leftIn B c.width) (G n) l r d g ≠ 0) :
    Ordering n g := by
  apply Classical.byContradiction
  intro b
  have z : outcome (Reading.leftIn B c.width) (G n) g = fun _ => 0 := by
    funext y
    apply ite_eq_right
    exact fun u => b (u.2.symm ▸ v y u.1)
  apply h
  unfold scaledHist histogram Energy.cond
  rw [z]
  change stretch (times m 0) d = 0
  rw [times_zero,←power_left,times_zero]

end MartinLR.Weighted

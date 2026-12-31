import MartinLR.Recovery.Sections
open IU16410 IU823FO IU821FO IU8111 IU8114
open FirstJump.Minima.Internal FirstJump.Internal.Shifted
open Classical RR.Internal Reading
noncomputable section
namespace MartinLR.Recovery.Hidden
universe u
variable {M : Model.{u}} {Γ : Type u} {A : Ctx M Γ}
set_option maxHeartbeats 3400000
set_option maxRecDepth 4600
variable {x y z r s t b m c U V W : Real M} {i j k n w : N M}
variable {P Q : Real M → Prop} {F G : N M → Real M → Prop}
variable {X Y : Γ → Real M} {I J K : Γ → N M}

open Consumer Chart Listing.Lottery Listing.Lottery.Shift Listing.Lottery.Shift.Energy
open FirstJump.Majorants.Internal (Coherent quoteD limitD)
open FirstJump.Majorants.Internal.L2
variable {f : Fn M} {W₀ : Γ → Fn M} {a d q p l : N M} {L : Γ → N M}

variable {N₀ : N M} {B C : Real M → N M}

def lOne (c : Coins N₀) (B C : Real M → N M) :=
  Energy.mass c (fun z => Rounding.distance (B z) (C z))

theorem first_moment (c : Coins N₀) (u : Measured B) (v : Measured C)
    (r : Region M P) (l : Local c.width P) (e : Thin P (S k))
    (f : ∀ x, B x ≤ pow p) (g : ∀ x, C x ≤ pow p)
    (t : ∀ x, ¬P x → Approx (B x) (C x) (S k) (pow p)) :
    stretch (lOne c B C) k ≤ times (pow p) N₀ := by
  let D := fun z => Rounding.distance (B z) (C z)
  have a : Measured D := fun z => FirstJump.Coding.Internal.absD (u z) (v z)
  have b : Energy.mass c (Energy.scale (pow (S k)) D) ≤
      Energy.mass c (budgetError P p (S k)) := by
    apply mass_mono c (scaleM _ a) (errorM r _ _)
    intro x
    change times (pow (S k)) (D x) ≤ _
    rw [power_left]
    by_cases y : P x
    · rw [budgetError,ind,ite_eq_left y,times_one]
      exact ll (stretch_mono _ (FirstJump.Coding.Internal.abs_box (f x) (g x))) (leQ ..)
    exact ll (dist_of_approx (t x y)) (leP ..)
  have h := ll b (error_bound c r l e p)
  rw [mass_scale _ _ a,power_left,stretch_s] at h
  exact ev_cancel h

theorem neighbor (v : Brackets f) (b : Rounding.Cube f)
    (r : BandCut f a k n x) (s : BandCut f a k n y)
    (e : Agree x y n) (u : n ≤ i) (w : n ≤ j) (t : widthAt k ≤ p)
    (c : Coins N₀) (l : ev i ≤ c.width) (g : ev j ≤ c.width) :
    stretch (lOne c (Approximation f a i p x) (Approximation f a j p y)) k ≤
      times (pow p) N₀ := by
  let B := Approximation f a i p x
  let C := Approximation f a j p y
  let P := fun z => ¬Approx (B z) (C z) (S k) (pow p)
  have m : Measured B := approx_section v.inside _ _ _ _
  have h : Measured C := approx_section v.inside _ _ _ _
  have z : Region M P := by
    intro Γ A X x
    let a := stretchD (m x) (Num.const (S k))
    let b := stretchD (h x) (Num.const (S k))
    exact ((a.le (b.add (Num.const _))).and (b.le (a.add (Num.const _)))).neg
  have q : Local c.width P := by
    intro r s a'
    unfold P B C
    rw [approx_window f a i p x r s (a'.mono l),approx_window f a j p y r s (a'.mono g)]
    exact id
  have j' : Thin P (S k) := by
    apply (Thin.either r s).sub
    intro z u'
    apply or_iff_not_imp_left.mpr
    intro z₁ z₂
    have d : approx f a n p (insert x z) = approx f a n p (insert y z) :=
      approxW f a n p _ _ (insert_agree (fun _ _ => rfl) e)
    have h₁ : Approx (B z) (approx f a n p (insert x z)) (S (S k)) (pow p) :=
      ⟨band_side v b (not_not.mp z₁) u (refl _) p t,band_side v b (not_not.mp z₁) (refl _) u p t⟩
    rw [d] at h₁
    exact u' (h₁.chain
      ⟨band_side v b z₂ (refl _) w p t,band_side v b z₂ w (refl _) p t⟩)
  exact first_moment c m h z q j' (fun _ => approx_cap b _ _ _ _)
    (fun _ => approx_cap b _ _ _ _) (fun _ v => not_not.mp v)
end MartinLR.Recovery.Hidden

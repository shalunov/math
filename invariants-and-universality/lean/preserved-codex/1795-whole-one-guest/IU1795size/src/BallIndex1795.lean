import GroundIndex1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Size
open IU1795.Ordinary.Cauchy
open IU1795.Ordinary.Fourth
open IU1795.Ordinary.Transport
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
open IU1795.Ordinary.Normalize IU1795.Ordinary.Weight IU1795.Ordinary.Canonical
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V O K Θ J Y Rl : S.{u}}
  {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}}
  {H : Hosts V} {C : Coding V O K Rl} {N : Clock O}
variable {W U₀ P₀ A₀ D₀ E₀ I₀ s d a b f v w r t n i g j h bank : S.{u}}
open InvariantsUniversality.Omission
open scoped BigOperators

variable {U P A₁ I δ Z e o Q X : S.{u}}

def BallAt (X D₀ Y v k x s : S.{u}) :=
  ∀ y ∈ X, y ∈ s ↔ below D₀ Y x y (pairSet v k)

def AtIndex (O U X D₀ Y f v R₀ s i : S.{u}) :=
  ∃ a ∈ U, ∃ k ∈ O, pairSet (pairSet a k) i ∈ R₀ ∧
    ∃ x ∈ X, pairSet a x ∈ f ∧ BallAt X D₀ Y v k x s

variable {R₀ : S.{u}} {g₀ : Weight.Raw.{u}}
variable (guest : Images.MetricGuest V N g₀ D₀ Y)
include guest in
theorem indexD (c : Frame V m) (ho : O ∈ V) (hu : U ∈ V) (hf : f ∈ V) (hr : R₀ ∈ V) :
    Relation c (AtIndex O U g₀.X D₀ Y f (N.tick 1) R₀) :=
  fun s i => (con c hu).some ((con c ho).some
    (((con c hr).edge ((var c).wk.pair (var c)) i.wk.wk).and
      ((con c guest.sound.carrier).some (((con c hf).edge (var c).wk.wk (var c)).and
        ((con c guest.sound.carrier).all (((var c).mem s.wk.wk.wk.wk).bi
          (belowD guest.metric.distance guest.metric.values (var c).wk (var c)
            ((con c (c.down ho (N.mem 1))).pair (var c).wk.wk))))))))

include guest in
theorem twice (x y z : S.{u}) (n k : ℕ) (pos : 0 < n)
    (a : below D₀ Y x y (rad N 1 (k+1))) (b : below D₀ Y y z (rad N 1 (k+1))) :
    below D₀ Y x z (rad N n k) := by
  obtain ⟨r,h,u,w⟩ := guest.metric.triangle x y z 1 (k+1) 1 (k+1) one_pos one_pos a b
  refine ⟨_,h,u,(guest.metric.cuts _ _ _ u).upper _ _ n k pos ?_ w⟩
  have e : (1 * 2^(k+1) + 1 * 2^(k+1)) * 2^k = (2:ℕ)^(k+1+(k+1)) := by
    rw [pow_add 2 (k+1) (k+1),pow_succ]
    ring
  rw [e]
  exact Nat.le_mul_of_pos_left _ pos

include guest in
theorem flip {x₀ y₀ : S.{u}} (a : below D₀ Y x₀ y₀ r) : below D₀ Y y₀ x₀ r := by
  obtain ⟨t,h,u,w⟩ := a
  exact ⟨_,h,guest.metric.symm _ _ _ u,w⟩

end IU1795.Ordinary.Size
end

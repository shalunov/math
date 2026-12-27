import RealClassNorm1795
import ClarksonCompletion

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Banach
open IU1795.Ordinary.Norm
open IU1795.Ordinary.Total
open IU1795.Ordinary.Linear
open IU1795.Ordinary.Scalar
open IU1795.Ordinary.Size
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

variable {S₀ F₀ R₀ T₀ Z₀ δ₀ : S.{u}}

variable {L : Line V N X} {ops : Operations L} {R₁ : Rules c W N}
    {x₀ y₀ z₀ : Site W →₀ ℝ}
variable {k : ℕ} {r₁ r₂ : ℝ} {D₁ : Coordinates R₁ ops U}
variable {p Γ : S.{u}}

open scoped Classical
variable {T₁ ν mapping base test : S.{u}} {l : Digit.{u} k → S.{u}}

open Filter Topology
variable {α : Type (u+2)} [NormedAddCommGroup α] [NormedSpace ℝ α]
  {C₀ Y₀ B₀ : S.{u}}

def Law (α : Type (u+2)) [NormedAddCommGroup α] [NormedSpace ℝ α] (p : ℝ) :=
  ∀ x y : α, ‖(2 : ℝ)⁻¹ • (x + y)‖ ^ p + ‖(2 : ℝ)⁻¹ • (x - y)‖ ^ p ≤
    (‖x‖ ^ p + ‖y‖ ^ p) / 2

open UniformSpace

theorem completedLaw (R₁ : Rules c W N) (hp : 2 < r₁) :
    letI := group R₁ r₁ hp
    letI := linear R₁ r₁ hp
    Law (Completion (Site W →₀ ℝ)) r₁ := by
  let _ := group R₁ r₁ hp
  let _ := linear R₁ r₁ hp
  exact IU179.clarksonCompletion hp (IU179.realClarkson (allowed R₁)
    (fun _ _ h t => allowedDown h t) (allowedOne R₁) (rate R₁) (fee_pos R₁) _ hp)

def PowerAt (ops : Operations L) (p g a d : S.{u}) :=
  ∃ b ∈ X, pairSet a b ∈ g ∧ pairSet (pairSet b p) d ∈ ops.powers

variable (d₁ : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))

omit [NormedSpace ℝ α] in
theorem classPower (ops : Operations L) (hp : p ∈ X) (l : 2 < L.val p)
    (meas : Measured L d₁ g) (ha : a ∈ U) :
    ∃ z ∈ X, PowerAt ops p g a z ∧ L.val z = ‖d₁.val a‖ ^ L.val p := by
  obtain ⟨b,hb,v⟩ := (meas.2.1.2 _ ha).1
  obtain ⟨z,hz,u,_⟩ := calculate ops.pow hb hp
  have eq := meas.2.2 _ _ v
  refine ⟨_,hz,⟨_,hb,v,u⟩,?_⟩
  rw [exponent L ops _ _ _ u (by rw [eq]; exact norm_nonneg _) (by linarith),eq]

def Comparison (ops : Operations L) (p g l a b i j : S.{u}) :=
  ∃ a' b' i' j' t s z, PowerAt ops p g a a' ∧ PowerAt ops p g b b' ∧
    PowerAt ops p g i i' ∧ PowerAt ops p g j j' ∧
    pairSet (pairSet a' b') t ∈ ops.plus ∧ pairSet (pairSet i' j') s ∈ ops.plus ∧
    pairSet (pairSet t l) z ∈ ops.times ∧ pairSet z s ∉ ops.order

end IU1795.Ordinary.Banach
end

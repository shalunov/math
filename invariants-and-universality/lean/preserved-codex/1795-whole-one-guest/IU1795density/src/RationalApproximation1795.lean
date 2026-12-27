import RealCompletion1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Density
open IU1795.Ordinary.Banach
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

open UniformSpace

def Rational (x : Site W →₀ ℝ) := ∀ i, ∃ a : ℚ, (a:ℝ) = x i

theorem rationalSingle (i : Site W) (r : ℚ) : Rational (Finsupp.single i (r:ℝ)) := by
  intro j
  by_cases h : i = j
  · exact ⟨r,by simp [h]⟩
  exact ⟨0,by simp [h]⟩

theorem approximateReal (R₁ : Rules c W N) (hp : 2 < r₁) (x : Site W →₀ ℝ) :
    letI := group R₁ r₁ hp
    ∀ ε : ℝ, 0 < ε → ∃ y, Rational y ∧ dist x y < ε := by
  let _ := group R₁ r₁ hp
  let _ := linear R₁ r₁ hp
  induction x using Finsupp.induction with
  | zero => exact fun _ h => ⟨0,fun _ => ⟨0,by simp⟩,by simpa⟩
  | single_add i a x _ _ ih =>
    intro ε he
    obtain ⟨y,r,h⟩ := ih (ε/2) (half_pos he)
    let f := fun z : ℝ => z • (Finsupp.single i (1:ℝ))
    have cf : Continuous f := continuous_id.smul continuous_const
    obtain ⟨δ,pos,u⟩ := Metric.continuousAt_iff.mp (cf.continuousAt (x := a))
      (ε/2) (half_pos he)
    obtain ⟨q,lo,hi⟩ := exists_rat_btwn (show a < a + δ by linarith)
    have near := u (x := (q:ℝ)) (by rw [Real.dist_eq,abs_of_pos (sub_pos.mpr lo)]; linarith)
    have val (z : ℝ) : f z = Finsupp.single i z := by
      rw [show f z = z • Finsupp.single i 1 from rfl,Finsupp.smul_single,smul_eq_mul,mul_one]
    rw [val,val,dist_comm] at near
    refine ⟨Finsupp.single i (q:ℝ) + y,?_,?_⟩
    · intro j
      obtain ⟨b,hb⟩ := rationalSingle i q j
      obtain ⟨d,hd⟩ := r j
      exact ⟨b+d,by rw [Rat.cast_add,hb,hd,Finsupp.add_apply]⟩
    exact (dist_add_add_le _ _ _ _).trans_lt (by linarith)

theorem realizeRat (D : Coordinates R₁ ops U) (h : Rational x₀) :
    ∃ v ∈ U, D.val v = x₀ := by
  apply D.realize
  intro i
  obtain ⟨r,hr⟩ := h i
  obtain ⟨_,hb,u⟩ := (ops.fn.2 _ (ratIn N r)).1
  exact ⟨_,hb,(ops.atRat _ _ u).trans hr⟩

end IU1795.Ordinary.Density
end

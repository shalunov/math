import ClassClarkson1795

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

open UniformSpace

def Analytic (ops : Operations L) (p : S.{u})
    (d₁ : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α)) :=
  ∃ h g, ActionOn L d₁ h ∧ Measured L d₁ g ∧ CodedClarkson ops p U A₁ I h g ∧
    Law α (L.val p) ∧
    ∀ a ∈ U, ∀ b ∈ U, ‖d₁.val a‖ = 1 → ‖d₁.val b‖ = 1 →
      ‖(2 : ℝ)⁻¹ • (d₁.val a + d₁.val b)‖ ≤
        (1 - (‖d₁.val a - d₁.val b‖ / 2) ^ L.val p) ^ (1 / L.val p)

theorem banachModel (d₁ : Evaluation V N U P e A₁ I Z δ (normAddGroupNorm α))
    [CompleteSpace α] (c : Frame V m) (choice : InternalChoice V)
    (hq : OrderCode V N Q) (th : Thresholds V N Γ) (ops : Operations L)
    (hp : p ∈ X) (l : 2 < L.val p) (act : ActionOn L d₁ h) (law : Law α (L.val p))
    (tp : Top d₁ o) (om : Omitted V N T₁ (tuple U e A₁ I o Z δ)) :
    ∃ Y₀ P₀ E₀ A₀ I₀ Z₀ δ₀ o' f, ∃ d₂ : Evaluation V N Y₀ P₀ E₀ A₀ I₀ Z₀ δ₀ (normAddGroupNorm α),
      Analytic ops p d₂ ∧ Images.MetricGuest V N (tuple Y₀ E₀ A₀ I₀ o' Z₀ δ₀) δ₀ Z₀ ∧
      InternallyComplete V N Y₀ δ₀ Z₀ ∧ Omitted V N T₁ (tuple Y₀ E₀ A₀ I₀ o' Z₀ δ₀) ∧
      Images.TopEmbedding V (tuple U e A₁ I o Z δ) (tuple Y₀ E₀ A₀ I₀ o' Z₀ δ₀) f ∧
      (∀ a d, pairSet a d ∈ f → d₂.val d = d₁.val a) ∧
      ∀ a ∈ Y₀, ∀ ε : ℝ, 0 < ε → ∃ x ∈ U, dist (d₂.val a) (d₁.val x) < ε := by
  obtain ⟨C₀,⟨q⟩⟩ := sequences d₁ c
  obtain ⟨Y₀,⟨cl⟩⟩ := classes d₁ q c
  obtain ⟨P₀,E₀,A₀,I₀,Z₀,δ₀,d₂,eq⟩ := model d₁ q cl c hq
  obtain ⟨o',td⟩ := topology d₂ c
  obtain ⟨f,hf,fn,r⟩ := constants d₁ q cl c
  have e := embedding d₁ d₂ c tp td hf fn (by rw [eq]; exact r)
  obtain ⟨h',act'⟩ := classAction d₁ q cl act c d₂ eq
  obtain ⟨g,meas⟩ := classNorm d₂ c L th
  have coded := codedClarkson d₂ ops hp l meas act' law
  refine ⟨_,_,_,_,_,_,_,_,_,d₂,⟨_,_,act',meas,coded,law,
    fun _ _ _ _ x y => IU179.clarksonMidpoint l law x y⟩,
    metricGuest d₂ c td,complete d₁ q cl d₂ c choice eq,
    omission c (sound d₁ c tp) (sound d₂ c td) e om,e,?_,?_⟩
  · rw [eq]; exact r
  rw [eq]
  exact fun _ ha _ h => dense d₁ q cl ha h

theorem ambientAction (alg : Algebra D₁) (hp : 2 < r₁) :
    letI := group R₁ r₁ hp
    letI := linear R₁ r₁ hp
    ∀ d₁ : Evaluation V N U alg.square alg.zero alg.plus alg.negative Z δ
      (normAddGroupNorm (Site W →₀ ℝ)), d₁.val = D₁.val → ActionOn L (ambient d₁) alg.times := by
  let _ := group R₁ r₁ hp
  let _ := linear R₁ r₁ hp
  intro d₁ eq
  refine ⟨alg.scale.1,⟨_,alg.productIn,alg.rectangle,alg.scale.2.1⟩,fun a b z h => ?_⟩
  change (↑(d₁.val z) : Completion (Site W →₀ ℝ)) = L.val a • ↑(d₁.val b)
  rw [eq,← Completion.coe_smul]
  exact congrArg _ (alg.scale.2.2 _ _ _ h)

end IU1795.Ordinary.Banach
end

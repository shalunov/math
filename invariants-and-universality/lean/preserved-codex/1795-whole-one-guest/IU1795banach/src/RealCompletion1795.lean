import BanachModel1795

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

theorem complete_analytic_17_9_5 (alg : Algebra D₁) (choice : InternalChoice V)
    (hq : OrderCode V N Q) (th : Thresholds V N Γ)
    (hp : p ∈ X) (l : 2 < L.val p)
    (om : letI := group R₁ (L.val p) l
          ∀ o Z δ, Images.MetricGuest V N (tuple U alg.zero alg.plus alg.negative o Z δ) δ Z →
          ∀ q : Evaluation V N U alg.square alg.zero alg.plus alg.negative Z δ
            (normAddGroupNorm (Site W →₀ ℝ)), q.val = D₁.val →
            Omitted V N T₁ (tuple U alg.zero alg.plus alg.negative o Z δ)) :
    letI := group R₁ (L.val p) l
    letI := linear R₁ (L.val p) l
    ∃ Y₀ P₀ E₀ A₀ I₀ Z₀ δ₀ o' f, ∃ d₂ : Evaluation V N Y₀ P₀ E₀ A₀ I₀ Z₀ δ₀
        (normAddGroupNorm (Completion (Site W →₀ ℝ))),
      Analytic ops p d₂ ∧ Images.MetricGuest V N (tuple Y₀ E₀ A₀ I₀ o' Z₀ δ₀) δ₀ Z₀ ∧
      InternallyComplete V N Y₀ δ₀ Z₀ ∧ Omitted V N T₁ (tuple Y₀ E₀ A₀ I₀ o' Z₀ δ₀) ∧
      f ∈ V ∧ SetFunction U Y₀ f ∧
      (∀ a d, pairSet a d ∈ f → d₂.val d = ↑(D₁.val a)) ∧
      ∀ a ∈ Y₀, ∀ ε : ℝ, 0 < ε → ∃ x ∈ U, dist (d₂.val a) ↑(D₁.val x) < ε := by
  let _ := group R₁ (L.val p) l
  let _ := linear R₁ (L.val p) l
  obtain ⟨Z,δ,d₁,eq⟩ := evaluate D₁ alg th hp l
  obtain ⟨o,top⟩ := topology (ambient d₁) c
  have omitted := om o Z δ (metricGuest (ambient d₁) c top) d₁ eq
  obtain ⟨_,_,_,_,_,_,_,_,_,d₂,an,metric,complete,omit₀,emb,read,dense⟩ :=
    banachModel (ambient d₁) c choice hq th ops hp l (ambientAction alg l d₁ eq)
      (completedLaw R₁ l) top omitted
  refine ⟨_,_,_,_,_,_,_,_,_,d₂,an,metric,complete,omit₀,emb.inside,emb.inj.1,?_,?_⟩
  · rw [← eq]; exact read
  rw [← eq]; exact dense

end IU1795.Ordinary.Banach
end

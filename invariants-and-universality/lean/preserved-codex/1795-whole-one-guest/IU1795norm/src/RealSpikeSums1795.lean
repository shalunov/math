import RealMetric1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Norm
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
variable {T ν mapping base test : S.{u}} {l : Digit.{u} k → S.{u}}

def Spikes (D : Coordinates R₁ ops U) (E : S.{u}) :=
  ∀ x, ∀ hx : x ∈ W, ∀ v, pairSet x v ∈ E → D.val v = Finsupp.single (pt hx) 1

theorem digitSum (alg : Algebra D₁) (read : Spikes D₁ E₀)
    (hf : ∀ i, cell (N.tick k) (l i) w ∈ W)
    (t : List (Digit.{u} k)) (nd : t.Nodup)
    (sum : Images.block (tuple U alg.zero alg.plus alg.negative o Z δ) E₀ w
      (fun i => pairSet (N.tick k) (l i)) t a) :
    a ∈ U ∧ D₁.val a = ∑ i ∈ t.toFinset, Finsupp.single (pt (hf i)) 1 := by
  induction t generalizing a with
  | nil =>
    have e : a.Equiv alg.zero := sum
    have ha := (PSet.Mem.congr_left e).mpr alg.zeroIn
    exact ⟨ha,by simpa using ((D₁.same _ ha _ alg.zeroIn).mp e).trans alg.atZero⟩
  | cons i is ih =>
    obtain ⟨x,hx,y,hy,op⟩ := sum
    obtain ⟨ni,ns⟩ := List.nodup_cons.mp nd
    have ha := (typed alg.add.2.1 (show pairSet (pairSet x y) a ∈ alg.plus from op)).2
    refine ⟨ha,?_⟩
    simp only [alg.add.2.2 x y a op,read _ (hf i) x hx,(ih ns hy).2,List.toFinset_cons,
      Finset.sum_insert (show i ∉ is.toFinset by simpa using ni)]

end IU1795.Ordinary.Norm
end

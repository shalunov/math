import RealGuest1795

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

variable {old d' : Weight.Raw.{u}}
  (s₁ : Images.AdditiveGuest V old) (s₂ : Images.AdditiveGuest V d')
  (emb : Images.TopEmbedding V old d' f)

include s₁ s₂ emb
theorem atUnit : pairSet old.e d'.e ∈ f := by
  obtain ⟨u,hu,x⟩ := (emb.inj.1.2 _ s₁.sound.unit).1
  obtain ⟨_,_,j⟩ := (s₂.sound.unary.2 _ hu).1
  have r := (s₂.sound.invLaw j).2
  have op := emb.map (s₁.sound.left _ s₁.sound.unit) x x x
  have w := (s₂.sound.assoc r op).mp (s₂.sound.left _ hu)
  exact (PSet.Mem.congr_left (pairSet_congr (.refl _) (s₂.det w r))).mp x

theorem pullMultiple (ha : a ∈ old.X) (u : pairSet a b ∈ f) (k : ℕ)
    (t : Multiple d' b k d) :
    ∃ x ∈ old.X, Multiple old a k x ∧ pairSet x d ∈ f := by
  induction k generalizing d with
  | zero =>
    exact ⟨_,s₁.sound.unit,.refl _,
      (PSet.Mem.congr_left (pairSet_congr (.refl _) (show d.Equiv d'.e from t))).mpr
        (atUnit s₁ s₂ emb)⟩
  | succ k ih =>
    obtain ⟨z,_,m,r⟩ := t
    obtain ⟨x,hx,l,v⟩ := ih m
    obtain ⟨y,hy,q⟩ := s₁.total hx ha
    obtain ⟨_,_,w⟩ := (emb.inj.1.2 _ hy).1
    have eq := s₂.det (emb.map q v u w) r
    exact ⟨_,hy,⟨_,hx,l,q⟩,(PSet.Mem.congr_left (pairSet_congr (.refl _) eq)).mp w⟩

theorem unitMultiple (ha : a ∈ old.X) (u : pairSet a b ∈ f) (k : ℕ)
    (t : Multiple d' b k d'.e) :
    ∃ x ∈ old.X, Multiple old a k x ∧ x.Equiv old.e := by
  obtain ⟨x,hx,l,v⟩ := pullMultiple s₁ s₂ emb ha u k t
  exact ⟨_,hx,l,emb.inj.2 _ s₂.sound.unit _ hx _ s₁.sound.unit v (atUnit s₁ s₂ emb)⟩

end IU1795.Ordinary.Density
end

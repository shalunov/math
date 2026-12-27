import RealCoordinates1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Linear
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

variable (D₁ : Coordinates R₁ ops U)

def At (X e v a b : S.{u}) :=
  pairSet a b ∈ v ∨ b.Equiv e ∧ ∀ y ∈ X, pairSet a y ∉ v

theorem atD (hx : X ∈ V) (he : e ∈ V) (q : T c R x) (u : T c R y) (l : T c R z) :
    D c R (fun w => At X e (x w) (y w) (z w)) :=
  (q.edge u l).or ((l.eq (con c he)).and ((con c hx).all (q.wk.edge u.wk (var c)).neg))

theorem coeff (hv : v ∈ U) (ha : a ∈ W) (hb : b ∈ X) :
    At X ops.zero v a b ↔ L.val b = D₁.val v (pt ha) := by
  have r := D₁.read _ hv
  rw [At,r.edge ha hb]
  constructor
  · rintro (⟨_,h⟩|⟨z,h⟩)
    · exact h
    rw [(L.eq hb ops.zeroIn).mp z,ops.atZero]
    by_contra k
    obtain ⟨y,hy,t⟩ := r.available (pt ha)
    exact h _ hy ((r.edge ha hy).mpr ⟨Ne.symm k,t⟩)
  intro h
  by_cases z : D₁.val v (pt ha) = 0
  · exact .inr ⟨(L.eq hb ops.zeroIn).mpr (h.trans (z.trans ops.atZero.symm)),
      fun _ hy w => ((r.edge ha hy).mp w).1 z⟩
  exact .inl ⟨z,h⟩

def Input (X e : S.{u}) (scalar : Bool) (v a b : S.{u}) :=
  if scalar then b.Equiv v else At X e v a b

def inVal (scalar : Bool) (a : S.{u}) (i : Site W) :=
  if scalar then L.val a else D₁.val a i

theorem inputD (hx : X ∈ V) (he : e ∈ V) (scalar : Bool) (q : T c R x)
    (u : T c R y) (l : T c R z) :
    D c R (fun w => Input X e scalar (x w) (y w) (z w)) := by
  cases scalar
  · exact atD hx he q u l
  exact l.eq q

theorem inputIff (scalar : Bool) (hv : v ∈ (if scalar then X else U)) (ha : a ∈ W)
    (hb : b ∈ X) : Input X ops.zero scalar v a b ↔ L.val b = inVal D₁ scalar v (pt ha) := by
  cases scalar
  · exact coeff D₁ hv ha hb
  exact L.eq hb hv

theorem inputTotal (scalar : Bool) (hv : v ∈ (if scalar then X else U)) (i : Site W) :
    ∃ b ∈ X, L.val b = inVal D₁ scalar v i := by
  cases scalar
  · exact (D₁.read _ hv).available i
  exact ⟨_,hv,rfl⟩

end IU1795.Ordinary.Linear
end

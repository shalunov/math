import SumTerms1795

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary.Total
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

def NatAt (ops : Operations L) (n x : S.{u}) :=
  SumOver ops n (fun _ y => y.Equiv ops.one) x

theorem natAtD (ops : Operations L) (n : T c R x) (d : T c R y) :
    D c R (fun u => NatAt ops (x u) (y u)) :=
  sumOverD ops (fun _ _ y => y.Equiv ops.one) n d
    ((var c).eq (con c (c.down L.inside ops.oneIn)))

theorem natAt (ops : Operations L) (c : Frame V m) (down : ∀ n ∈ O, Normalize.sub n O)
    (eq : n.Equiv (N.tick k)) : ∃ d ∈ X, NatAt ops n d ∧ L.val d = k := by
  obtain ⟨d,hd,s,y⟩ := sumOverWrite (v₀ := fun _ => (1:ℝ)) (r₀ := fun _ y => y.Equiv ops.one)
    ops c down eq (fun _ y => y.eq (con c (c.down L.inside ops.oneIn)))
    (fun _ => ⟨_,ops.oneIn,.refl _,ops.atOne⟩)
  exact ⟨_,hd,s,by simpa using y⟩

theorem natRead (down : ∀ n ∈ O, Normalize.sub n O) (eq : n.Equiv (N.tick k))
    (u : NatAt ops n d) : L.val d = k := by
  have read := sumOverRead (r₀ := fun _ y => y.Equiv ops.one) (v₀ := fun _ => (1:ℝ)) down eq (fun _ _ ha h =>
    ((L.eq ha ops.oneIn).mp h).trans ops.atOne) u
  simpa using read

def RealCode (L : Line V N X) (r : ℝ) := ∃ a ∈ X, L.val a = r

theorem calculate {F : ℝ → ℝ → ℝ}
    (op : Op L ops.P f F) (ha : a ∈ X) (hb : b ∈ X) :
    ∃ z ∈ X, pairSet (pairSet a b) z ∈ f ∧ L.val z = F (L.val a) (L.val b) := by
  obtain ⟨_,hz,e⟩ := (op.2.1.2 _ ((prodPair ops.pairs).mpr ⟨ha,hb⟩)).1
  exact ⟨_,hz,e,op.2.2 _ _ _ e⟩

theorem reciprocal (ops : Operations L) (ha : a ∈ X) :
    ∃ z ∈ X, pairSet a z ∈ ops.reciprocal ∧ L.val z = (L.val a)⁻¹ := by
  obtain ⟨_,hz,e⟩ := (ops.inv.2.1.2 _ ha).1
  exact ⟨_,hz,e,ops.inv.2.2 _ _ e⟩

end IU1795.Ordinary.Total
end

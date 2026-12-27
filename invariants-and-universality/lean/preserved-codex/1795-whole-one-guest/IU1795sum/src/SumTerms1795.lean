import SumReadback1795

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

def SumOver (ops : Operations L) (n : S.{u}) (r : S.{u} → S.{u} → Prop) (d : S.{u}) :=
  ∃ f ∈ V, SetFunction n X f ∧
    (∀ i ∈ n, ∀ y ∈ X, pairSet i y ∈ f → r i y) ∧ TotalOf ops n f d

theorem sumOverD (ops : Operations L) (r : A → S.{u} → S.{u} → Prop)
    (hn : T c R x) (hd : T c R y)
    (h : D c (bind m (bind m (bind m R))) (fun u => r u.2.2.2 u.2.1 u.1)) :
    D c R (fun u => SumOver ops (x u) (r u) (y u)) :=
  ((functionD hn.wk (con c L.inside) (var c)).and
    ((hn.wk.all ((con c L.inside).all
      (((var c).wk.wk.edge (var c).wk (var c)).imp h))).and
        (totalD ops hn.wk (var c) hd.wk))).existsV

variable {v₀ : Fin k → ℝ} {r₀ : S.{u} → S.{u} → Prop}

theorem sumOverRead (down : ∀ n ∈ O, Normalize.sub n O) (eq : n.Equiv (N.tick k))
    (read : ∀ i : Fin k, ∀ a ∈ X, r₀ (N.tick i.val) a → L.val a = v₀ i)
    (u : SumOver ops n r₀ d) : L.val d = ∑ i, v₀ i := by
  obtain ⟨f,_,fn,t,h⟩ := u
  refine readSum eq ⟨fn,fun i => ?_⟩ h
  have hi := (ticks down eq).mpr ⟨i,.refl _⟩
  obtain ⟨a,ha,e⟩ := (fn.2 _ hi).1
  exact ⟨_,ha,e,read i _ ha (t _ hi _ ha e)⟩

theorem sumOverWrite (ops : Operations L) (c : Frame V m)
    (down : ∀ n ∈ O, Normalize.sub n O) (eq : n.Equiv (N.tick k))
    (dr : Relation c r₀)
    (put : ∀ i : Fin k, ∃ a ∈ X, r₀ (N.tick i.val) a ∧ L.val a = v₀ i) :
    ∃ d ∈ X, SumOver ops n r₀ d ∧ L.val d = ∑ i, v₀ i := by
  choose a ha r z using put
  obtain ⟨f,hf,fn,u⟩ := clockGraph c L.omega down L.inside eq a ha
  have seq : Codes L n f v₀ := ⟨fn,fun i => ⟨_,ha i,u i,z i⟩⟩
  obtain ⟨d,hd,t,g⟩ := writeSum ops c down eq seq
  refine ⟨_,hd,⟨_,hf,fn,?_,t⟩,g⟩
  intro x hx y _ w
  obtain ⟨i,e⟩ := (ticks down eq).mp hx
  have q := unique fn (u i) ((shift e).mp w)
  exact (dr.congr (c.down L.omega (N.mem _)) (c.down L.inside (ha i)) e.symm q).mp (r i)

end IU1795.Ordinary.Total
end

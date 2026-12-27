import OrdinaryCompletePrime1795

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

structure Catalog where
  Ix : Type u
  body : Ix → PSet.{u}

def ords (θ : Cardinal.{u}) : Catalog.{u} := ⟨θ.ord.ToType,fun i => ordPreset i.toOrd.val⟩

def Catalog.rep (C : Catalog.{u}) (M : Hull.{u}) (x : S.{u}) :=
  ∃ i : C.Ix, Has M i ∧ x.Equiv (old M (C.body i))

theorem ordRep (h : a ∈ segment M θ) : (ords θ).rep M a := by
  unfold IU1794.Extension.Internal.Ordinary.segment at h
  rw [ordPreset,old_mem] at h
  exact h

def pairs (C D : Catalog.{u}) : Catalog.{u} :=
  ⟨C.Ix × D.Ix,fun i => groundPair (C.body i.1) (D.body i.2)⟩

def lists (C : Catalog.{u}) : Catalog.{u} :=
  ⟨List C.Ix,fun l => .mk (Digit.{u} l.length) fun i => C.body (l.get i.down)⟩

theorem Catalog.rep.move {C : Catalog.{u}} (r : C.rep M a) (u : b.Equiv a) : C.rep M b := by
  obtain ⟨i,h,e⟩ := r
  exact ⟨_,h,u.trans e⟩

theorem pairSize {C D : Catalog.{u}} (h : ℵ₀ ≤ θ) (l : #C.Ix ≤ θ) (r : #D.Ix ≤ θ) :
    #(pairs C D).Ix ≤ θ := by
  change #(C.Ix × D.Ix) ≤ θ
  rw [mk_prod,lift_id,lift_id]
  exact (mul_le_mul' l r).trans_eq (mul_eq_self h)

theorem listSize {C : Catalog.{u}} (h : ℵ₀ ≤ θ) (l : #C.Ix ≤ θ) : #(lists C).Ix ≤ θ :=
  (mk_list_le_max _).trans (max_le h l)

variable {Pos : Type u} [Preorder Pos] {e₀ : Presentation Pos B}

def PairLaw (C D : Catalog.{u}) (M : Hull.{u}) :=
  ∀ x y, C.rep M x → D.rep M y → (pairs C D).rep M (pairSet x y)

theorem pairClub (e₀ : Presentation Pos B) (κ θ : Cardinal.{u}) (C D : Catalog.{u}) :
    ∀ᶠ M in club, ∀ F : FilterOn M Pos, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      Link e₀ F m → PairLaw C D M := by
  have both : ∀ᶠ M in club, ∀ x : C.Ix, Has M x → ∀ y : D.Ix, Has M y →
      Has M (x,y) ∧ Own M (C.body x) ∧ Own M (D.body y) := by
    apply diagonalS
    intro x
    apply diagonalS
    intro y
    exact (has (x,y)).and ((own _).and (own _))
  filter_upwards [both] with M h F G m l a b u v
  obtain ⟨x,hx,i⟩ := u
  obtain ⟨y,hy,j⟩ := v
  obtain ⟨k,p,q⟩ := h x hx y hy
  exact ⟨(x,y),k,(pairSet_congr i j).trans (l.toChart.oldPair p q).symm⟩

end IU1795.Ordinary.Size
end

import Graphs1795
import Mathlib.Data.Nat.Pairing

/-! Two disjoint families of bit positions in the *ordinary* omega.
Their incidence graphs are ground sets, available in the same extension. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace IU1795.Ordinary
open Filter Cardinal EastonBV EastonBV.Name IU1631 IU1632 IU1794 IU1794.Extension
open IU1794.Extension.Internal IU1794.Extension.Internal.Ordinary
universe u
variable {B : Type u} [CompleteBooleanAlgebra B] {M : Hull.{u}} {G : Generic M B}
  {κ θ : Cardinal.{u}} {V : SetObj.{u}}
variable {m : Interpretation G κ θ} {c : Frame V m}
  {A : Type (u+2)} {R : Env B → A → Prop} {x y z : A → S.{u}} {p q : A → Prop}

structure Sockets (V O : S.{u}) where
  tag : S.{u}
  line : S.{u}
  tagIn : tag ∈ V
  lineIn : line ∈ V
  left : ∀ i ∈ O, ∃ z ∈ O, pairSet i z ∈ tag
  right : ∀ i ∈ O, ∀ j ∈ O, ∃ z ∈ O, pairSet (pairSet i j) z ∈ line
  uniqueL : ∀ i j z, pairSet i z ∈ tag → pairSet j z ∈ tag → PSet.Equiv i j
  uniqueR : ∀ i j z, pairSet i z ∈ line → pairSet j z ∈ line → PSet.Equiv i j
  apart : ∀ i j z, pairSet i z ∈ tag → pairSet j z ∈ line → False

abbrev num (i : N.{u}) := ordLabel (ℵ₀ : Cardinal.{u}).ord i
def evens (d : N.{u} ≃ ℕ) (i : N.{u}) := d.symm (2 * d i)
def odds (d : N.{u} ≃ ℕ) (i : N.{u} × N.{u}) := d.symm (2 * Nat.pair (d i.1) (d i.2) + 1)
def tagCode (d : N.{u} ≃ ℕ) : PSet.{u} :=
  .mk N fun i => groundPair (num i) (num (evens d i))
def lineCode (d : N.{u} ≃ ℕ) : PSet.{u} :=
  .mk (N × N) fun i => groundPair (groundPair (num i.1) (num i.2)) (num (odds d i))

variable {P : Type u} [Preorder P] {e : Presentation P B} {H : FilterOn M P}
theorem sockets (e : Presentation P B) (κ θ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ H : FilterOn M P, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      Chart e H m → ∀ V : S.{u}, base M ⊆ V → Nonempty (Sockets V (segment M ℵ₀)) := by
  obtain ⟨dn⟩ := Cardinal.denumerable_iff.mpr (mk_ord_toType (ℵ₀ : Cardinal.{u}))
  let _ := dn
  let d := Denumerable.eqv N.{u}
  filter_upwards [own (tagCode d),own (lineCode d),
    each (fun M i => Has M i) (fun i : N.{u} => has i),
    each (fun M i => Has M i) (fun i : N.{u} × N.{u} => has i),
    each (fun M i => Own M (num i)) (fun i => own _)]
    with M hl hr hn hp ho H G m t V sub
  let a (i : N.{u}) := old M (num i)
  have inj {i j} (h : (a i).Equiv (a j)) : i = j :=
    ordLabel_inj _ _ _ ((t.oldEq (ho i) (ho j)).mp h)
  have enum (z) : z ∈ segment M ℵ₀ ↔ ∃ i, z.Equiv (a i) := by
    unfold segment
    rw [ordPreset,old_mem]
    exact ⟨fun ⟨i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i,hn i,h⟩⟩
  have l (x z) : pairSet x z ∈ old M (tagCode d) ↔
      ∃ i, x.Equiv (a i) ∧ z.Equiv (a (evens d i)) := by
    rw [old_mem]
    constructor
    · rintro ⟨i,_,h⟩
      exact ⟨i,groundPair_inj (h.trans (t.oldPair (ho i) (ho _)))⟩
    · rintro ⟨i,hi,hz⟩
      exact ⟨i,hn i,(pairSet_congr hi hz).trans (t.oldPair (ho i) (ho _)).symm⟩
  have r (x z) : pairSet x z ∈ old M (lineCode d) ↔
      ∃ i : N × N, x.Equiv (pairSet (a i.1) (a i.2)) ∧ z.Equiv (a (odds d i)) := by
    have step (i : N.{u} × N.{u}) :
        (old M (groundPair (groundPair (num i.1) (num i.2)) (num (odds d i)))).Equiv
          (pairSet (pairSet (a i.1) (a i.2)) (a (odds d i))) :=
      (t.oldPair (t.cl.pairs _ (ho _) _ (ho _)) (ho _)).trans
        (pairSet_congr (t.oldPair (ho _) (ho _)) (.refl _))
    rw [old_mem]
    constructor
    · rintro ⟨i,_,h⟩
      exact ⟨i,groundPair_inj (h.trans (step i))⟩
    · rintro ⟨i,hi,hz⟩
      exact ⟨i,hp i,(pairSet_congr hi hz).trans (step i).symm⟩
  refine ⟨old M (tagCode d),old M (lineCode d),
    PSet.subset_iff.mp sub ((base_mem _).mpr ⟨_,hl,.refl _⟩),
    PSet.subset_iff.mp sub ((base_mem _).mpr ⟨_,hr,.refl _⟩),?_,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi⟩ := (enum _).mp hx
    exact ⟨_,(enum _).mpr ⟨_,.refl _⟩,(l _ _).mpr ⟨i,hi,.refl _⟩⟩
  · intro x hx y hy
    obtain ⟨i,hi⟩ := (enum _).mp hx
    obtain ⟨j,hj⟩ := (enum _).mp hy
    exact ⟨_,(enum _).mpr ⟨_,.refl _⟩,(r _ _).mpr ⟨(i,j),pairSet_congr hi hj,.refl _⟩⟩
  · intro x y z hx hy
    obtain ⟨i,hi,h⟩ := (l _ _).mp hx
    obtain ⟨j,hj,k⟩ := (l _ _).mp hy
    have he := d.symm.injective (inj (h.symm.trans k))
    have eij : i = j := d.injective (by omega)
    subst j
    exact hi.trans hj.symm
  · intro x y z hx hy
    obtain ⟨i,hi,h⟩ := (r _ _).mp hx
    obtain ⟨j,hj,k⟩ := (r _ _).mp hy
    have he : 2 * Nat.pair (d i.1) (d i.2) + 1 = 2 * Nat.pair (d j.1) (d j.2) + 1 :=
      d.symm.injective (inj (h.symm.trans k))
    have eq := Nat.pairEquiv.injective (a₁ := (d i.1,d i.2)) (a₂ := (d j.1,d j.2))
      (show Nat.pair (d i.1) (d i.2) = Nat.pair (d j.1) (d j.2) by omega)
    have eij := Prod.ext (d.injective (congrArg Prod.fst eq)) (d.injective (congrArg Prod.snd eq))
    subst j
    exact hi.trans hj.symm
  · intro x y z hx hy
    obtain ⟨i,_,h⟩ := (l _ _).mp hx
    obtain ⟨j,_,k⟩ := (r _ _).mp hy
    have he : 2 * d i = 2 * Nat.pair (d j.1) (d j.2) + 1 :=
      d.symm.injective (inj (h.symm.trans k))
    omega

end IU1795.Ordinary
end

import VectorCatalog1795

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

def named (θ : Cardinal.{u}) (i : θ.ord.ToType) := ordPreset (i.toOrd.val)

theorem namedSep (θ : Cardinal.{u}) :
    ∀ᶠ M in club, ∀ i : θ.ord.ToType, Has M i → ∀ j : θ.ord.ToType, Has M j →
      (old M (named θ i)).Equiv (old M (named θ j)) → i = j := by
  apply diagonalS
  intro i
  apply diagonalS
  intro j
  rcases lt_trichotomy i.toOrd.val j.toOrd.val with h | h | h
  · exact (old_lt h).mono fun _ hm e => (PSet.mem_irrefl _
      ((PSet.Mem.congr_right e).mpr hm)).elim
  · exact Eventually.of_forall fun _ _ =>
      Ordinal.ToType.mk.symm.injective (Subtype.ext h)
  exact (old_lt h).mono fun _ hm e => (PSet.mem_irrefl _
    ((PSet.Mem.congr_right e).mp hm)).elim

structure Register (M : Hull.{u}) (V : S.{u}) (θ : Cardinal.{u}) (C : Catalog.{u})
    (R₀ : S.{u}) : Prop where
  inside : R₀ ∈ V
  total : ∀ x, C.rep M x → ∃ i ∈ segment M θ, pairSet x i ∈ R₀
  unique : ∀ x y i, pairSet x i ∈ R₀ → pairSet y i ∈ R₀ → x.Equiv y

variable {Pos : Type u} [Preorder Pos]

theorem indexClub (e₀ : Presentation Pos B) (κ θ : Cardinal.{u})
    (C : Catalog.{u}) (size : #C.Ix ≤ θ) :
    ∀ᶠ M in club, ∀ F : FilterOn M Pos, ∀ G : Generic M B, ∀ m : Interpretation G κ θ,
      Link e₀ F m → ∀ V : S.{u}, V.Equiv (extension F) → ∃ r, Register M V θ C r := by
  obtain ⟨f⟩ := (show Nonempty (C.Ix ↪ θ.ord.ToType) from size.trans_eq (mk_ord_toType θ).symm)
  let r : PSet.{u} := .mk C.Ix fun i => groundPair (C.body i) (named θ (f i))
  have closed : ∀ᶠ M in club, ∀ i : C.Ix, Has M i →
      Has M (f i) ∧ Own M (C.body i) ∧ Own M (named θ (f i)) := by
    apply diagonalS
    intro i
    exact (has _).and ((own _).and (own _))
  filter_upwards [own r,closed,namedSep θ] with M h cl sep F G m l V same
  have read (x y) (e : pairSet x y ∈ old M r) :
      ∃ i : C.Ix, Has M i ∧ x.Equiv (old M (C.body i)) ∧ y.Equiv (old M (named θ (f i))) := by
    rw [old_mem] at e
    obtain ⟨i,hi,z⟩ := e
    exact ⟨i,hi,groundPair_inj (z.trans (l.toChart.oldPair (cl i hi).2.1 (cl i hi).2.2))⟩
  refine ⟨old M r,(PSet.Mem.congr_right same).mpr (PSet.subset_iff.mp
    (l.toChart.base_in l.code) ((base_mem _).mpr ⟨_,h,.refl _⟩)),?_,?_⟩
  · rintro x ⟨i,hi,u⟩
    obtain ⟨t,a,b⟩ := cl _ hi
    refine ⟨old M (named θ (f i)),?_,?_⟩
    · unfold IU1794.Extension.Internal.Ordinary.segment
      rw [ordPreset,old_mem]
      exact ⟨f i,t,.refl _⟩
    rw [old_mem]
    exact ⟨i,hi,(pairSet_congr u (.refl _)).trans (l.toChart.oldPair a b).symm⟩
  intro x y i u v
  obtain ⟨a,ha,s,t⟩ := read _ _ u
  obtain ⟨b,hb,w,z⟩ := read _ _ v
  have eq := f.injective (sep _ (cl _ ha).1 _ (cl _ hb).1 (t.symm.trans z))
  subst b
  exact s.trans w.symm

end IU1795.Ordinary.Size
end

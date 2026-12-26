import MBV.BpStarCap

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 450000
noncomputable section
universe u
namespace MixedBV
open Set Cardinal Ordinal Order EastonGround EastonBV EastonBV.Name SparseSpectrum
open scoped Classical
variable {ρ : Cardinal.{u}} {P : Type u} [Preorder P]
local notation "V" => DeltaCount.Stage ρ
local notation "B" => PosetRO P
local notation "I" => Index ρ
namespace StarCover

variable (l : Levels ρ) (Y : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ))
    (e : Points ρ ≃ DeltaCount.Stage ρ)

/-- At any ordinary vertex, even after restriction to a color piece, the
only neighbors added to the original support are opposite anchors. -/
theorem support (c : Bool) (x : V) (d : B) {r : Cardinal.{u}}
    (hi : ℵ₀ ≤ r) (hc : ρ.ord.cof ≤ r)
    (hs : #{y | d ⊓ Y.bit x y ≠ ⊥} ≤ r) :
    #{y | d ⊓ (graph l Y e).bit (e (c,.inr x)) y ≠ ⊥} ≤ r := by
  let S := {y | d ⊓ Y.bit x y ≠ ⊥}
  let anchor (i : I) := e (!c,.inl i)
  let ordinary (y : S) := e (!c,.inr y.val)
  have sub : {y | d ⊓ (graph l Y e).bit (e (c,.inr x)) y ≠ ⊥} ⊆
      range anchor ∪ range ordinary := by
    intro y hy
    obtain ⟨⟨b,t⟩,rfl⟩ := e.surjective y
    change d ⊓ (graph l Y e).bit (e (c,.inr x)) (e (b,t)) ≠ ⊥ at hy
    rw [edge] at hy
    rcases eq_or_ne c b with rfl|ne
    · exact (hy (by simp)).elim
    rw [ite_eq_right ne] at hy
    have eq : b = !c := by cases c <;> cases b <;> simp_all
    subst b
    rcases t with i|z
    · exact Or.inl ⟨i,rfl⟩
    · exact Or.inr ⟨⟨z,hy⟩,rfl⟩
  exact (mk_le_mk_of_subset sub).trans ((mk_union_le _ _).trans (Cardinal.add_le_of_le hi
    (mk_range_le.trans ((mk_ord_toType _).trans_le hc)) (mk_range_le.trans hs)))

/-- Keep the root and private leaves on the first side and the selected arms
on the second side. Their colors and leaf enumerations are unchanged. -/
def read (hr : ρ.IsSingular) {b : V → Cardinal.{u}} (hi : ∀ k, ρ.ord.cof ≤ b k)
    {a : DegreeChoices P ρ} (R : StarRead b a Y) : StarRead b a (graph l Y e) where
  root := e (false,.inr R.root)
  arm i := e (true,.inr (R.arm i))
  edge i := by
    rw [edge,ite_eq_right (by decide)]
    exact R.edge i
  bound := by
    have hω : ℵ₀ ≤ ρ.ord.cof :=
      Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (isSuccLimit_ord hr.aleph0_le))
    simpa only [top_inf_eq] using support l Y e false R.root ⊤ hω le_rfl
      (by simpa only [top_inf_eq] using R.bound)
  short i k := by
    have hω : ℵ₀ ≤ ρ.ord.cof :=
      Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (isSuccLimit_ord hr.aleph0_le))
    exact support l Y e true (R.arm i) (a.pick i k) (hω.trans (hi k)) (hi k) (R.short i k)
  leaves i k := by
    obtain ⟨f,inj,le⟩ := R.leaves i k
    refine ⟨fun z => e (false,.inr (f z)),?_,?_⟩
    · intro x y h
      exact inj (Sum.inr.inj (Prod.mk.inj (e.injective h)).2)
    · intro z
      rw [edge,ite_eq_right (by decide)]
      exact le z

#print axioms support
#print axioms read
end StarCover

/-- The anchored double cover of the fixed-point test guest. The original
choice sequence is used in the witness, including its actual color pieces. -/
theorem bip_star {P : Type u} [Preorder P] {ρ : Cardinal.{u}} (hr : ρ.IsSingular) (l : Levels ρ) (b : (DeltaCount.Stage ρ) → Cardinal.{u})
    (hi : ∀ k, ρ.ord.cof ≤ b k) (lt : ∀ k, b k < ρ) (a : DegreeChoices P ρ) :
    ∃ X : BooleanSimpleGraph (PosetRO P) (DeltaCount.Stage ρ), Capped l X ∧ Nonempty (BipLayout X) ∧
      Nonempty (StarRead b a X) := by
  have hω : ℵ₀ ≤ ρ.ord.cof :=
    Ordinal.aleph0_le_cof_iff.2 (Ordinal.one_lt_cof_iff.2 (isSuccLimit_ord hr.aleph0_le))
  obtain ⟨Y,hY,⟨R⟩⟩ := fixed_star hr l b (fun k => hω.trans (hi k)) lt a
  obtain ⟨e⟩ := (Cardinal.eq (α := StarCover.Points ρ) (β := (DeltaCount.Stage ρ))).mp
    ((StarCover.size hr).trans (mk_ord_toType _).symm)
  exact ⟨StarCover.graph l Y e,StarCover.capped l Y e hr hY,
    ⟨StarCover.layout l Y e R.root⟩,⟨StarCover.read l Y e hr hi R⟩⟩

#check bip_star
#print axioms bip_star
end MixedBV
end

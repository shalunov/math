module
public import RelativeGenericOpen14

@[expose] public section
noncomputable section
open Set Cardinal AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
open Slab
variable {K L T : Type} [Field K] [Field L] [Algebra ℂ L] [Field T] [Algebra ℂ T]
    [Algebra L T] [IsScalarTower ℂ L T] {n k m r v : ℕ}

/-- A finite Laurent equation with support in an affine sublattice is, after
    an invertible monomial, the image of a concrete nonzero equation on that
    sublattice. No saturation or primitive basis is needed for this descent. -/
theorem affine_support_descent (F : LaurentRing K m) (hF : F ≠ 0)
    (a : Row m) (U : Row r →+ Row m)
    (included : ∀ t ∈ F.coeff.support, t-a ∈ Set.range U) :
    ∃ G : LaurentRing K r, G ≠ 0 ∧
      F = single a 1 * coset U (1 : Multiplicative (Row r) →* Kˣ) G := by
  classical
  choose u hu using included
  let s := F.coeff.support.attach
  let G : LaurentRing K r := ∑ t ∈ s, single (u t.val t.property) (F.coeff t.val)
  have e : single a (1:K) * coset U (1 : Multiplicative (Row r) →* Kˣ) G = F := by
    rw [show G = _ from rfl,map_sum,Finset.mul_sum]
    simp only [coset_single,MonoidHom.one_apply,Units.val_one,mul_one,single_mul_single,one_mul,
      hu,add_sub_cancel]
    change (∑ t ∈ F.coeff.support.attach, single t.val (F.coeff t.val) : LaurentRing K m) = _
    rw [Finset.sum_attach (f := fun t => (single t (F.coeff t) : LaurentRing K m))]
    exact sum_coeff_single F
  exact ⟨G,fun h => hF (by simpa [h] using e.symm),e.symm⟩

/-- Dimension obstruction used in the full-affine-support proof: restricting
    the original generic map to any sublattice containing its equation up to
    a translate forces a rank loss for every selected tuple in the projected
    Laurent algebra, including coordinate functions coming from the base. -/
theorem projected_rank_drop (φ : LaurentRing L m →ₐ[L] T) (F : LaurentRing L m)
    (hF : F ≠ 0) (hz : φ F = 0) (a : Row m) (U : Row r →+ Row m)
    (included : ∀ t ∈ F.coeff.support, t-a ∈ Set.range U) (slow : Algebra.trdeg ℂ L = (k+1:ℕ))
    (x : Fin v → LaurentRing L r)
    (indep : AlgebraicIndependent ℂ ((φ.comp (coset U 1)).restrictScalars ℂ ∘ x)) :
    v ≤ k+r := by
  obtain ⟨G,hG,e⟩ := affine_support_descent F hF a U included
  let ψ := (φ.comp (coset U (1 : Multiplicative (Row r) →* Lˣ))).restrictScalars ℂ
  have hzero : ψ G = 0 := by
    rw [e,map_mul] at hz
    exact (mul_eq_zero.mp hz).resolve_left ((unit_single' a (one_ne_zero : (1:L) ≠ 0)).map φ).ne_zero
  have h := (independent_kernel ψ x indep hG hzero).cardinalMk_le_trdeg
  rw [mk_option,mk_fin,laurent_tower,slow] at h
  have t : v+1 ≤ (k+1)+r := by exact_mod_cast h
  omega

/-- In one fast torus coordinate a nonunit irreducible equation automatically
    has full affine Newton support; this includes the codimension-one endpoint
    where the maximality argument through a proper intermediate space is unavailable. -/
theorem full_support_one (F : LaurentRing K 1) (hF : Irreducible F) :
    FullQ (supportDirections F) := by
  classical
  have card : 1 < F.coeff.support.card := by
    by_contra! h
    have hn : F.coeff.support.Nonempty := by
      apply Finset.nonempty_iff_ne_empty.mpr
      intro e
      exact hF.ne_zero (AddMonoidAlgebra.coeff_injective (by simpa using Finsupp.support_eq_empty.mp e))
    obtain ⟨a,ha⟩ := Finset.card_eq_one.mp (le_antisymm h hn.card_pos)
    have eq := sum_coeff_single F
    change (∑ i ∈ F.coeff.support, single i (F.coeff i)) = F at eq
    rw [ha,Finset.sum_singleton] at eq
    apply hF.not_isUnit
    rw [← eq]
    exact unit_single' _ (Finsupp.mem_support_iff.mp (ha ▸ Finset.mem_singleton_self a))
  obtain ⟨a,ha,b,hb,hne⟩ := Finset.one_lt_card.mp card
  let e := a-b
  have h0 : e 0 ≠ 0 := by
    intro h
    apply hne
    funext i
    rw [Subsingleton.elim i 0]
    exact sub_eq_zero.mp h
  have he : e ∈ supportDirections F := Submodule.subset_span ⟨a,ha,b,hb,rfl⟩
  intro x
  refine ⟨e 0,h0,?_⟩
  have eq : (e 0) • x = (x 0) • e := by
    funext i
    rw [Subsingleton.elim i 0]
    exact mul_comm _ _
  rw [eq]
  exact (supportDirections F).smul_mem _ he

end EAC.ResultI.Count.HP.Path.Relative
end

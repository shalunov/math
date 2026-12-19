module
public import LinearZeros
@[expose] public section
noncomputable section
open Set Module Submodule
namespace EAC.ResultI.Count

variable {A : Type} [CommRing A] [IsDomain A] [Algebra ℂ A]

theorem coordinate_bound (hd : Algebra.trdeg ℂ A ≤ 1) (t : A)
    {J : Type} [Fintype J] (a : J → A) :
    ∃ C : ℕ, ∀ g ∈ span ℂ (range a), g ≠ 0 →
      ∀ (I : Type) [Fintype I] (φ : I → A →ₐ[ℂ] ℂ), Function.Injective (fun i => φ i t) →
        (∀ i, φ i g = 0) → Fintype.card I ≤ C := by
  classical
  by_cases ht : Transcendental ℂ t
  · have hi : AlgebraicIndependent ℂ (fun _ : Fin 1 => t) :=
      algebraicIndependent_unique_type_iff.mpr ht
    have ha := (hi.isTranscendenceBasis_of_trdeg_le_of_finite (by simpa using hd)).isAlgebraic
    rw [range_const] at ha
    exact uniform_coordinate t ha a
  · obtain ⟨p,hp,h⟩ := not_not.mp ht
    refine ⟨p.roots.toFinset.card,fun g _ _ I _ φ hi _ => ?_⟩
    have hr (i : I) : φ i t ∈ p.roots.toFinset := by
      rw [Multiset.mem_toFinset,Polynomial.mem_roots hp,Polynomial.IsRoot,← Polynomial.coe_aeval_eq_eval,
        Polynomial.aeval_algHom_apply, h,map_zero]
    simpa using Finset.card_le_card_of_injOn (s := Finset.univ)
      (t := p.roots.toFinset) (fun i => φ i t) (fun i _ => hr i) hi.injOn

variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K] {V : Set (Point n)}
    {q : (Point n → ℂ) →ₐ[ℂ] K}

abbrev Aff (q : (Point n → ℂ) →ₐ[ℂ] K) := Algebra.adjoin ℂ (ran q Prod.fst)

def coord (q : (Point n → ℂ) →ₐ[ℂ] K) (i : Fin n) : Aff q :=
  ⟨q (fun p => p.1 i),Algebra.subset_adjoin (mem_range_self i)⟩

theorem aff_degree (hq : Generic V q) (hc : AddDim V 1) : Algebra.trdeg ℂ (Aff q) ≤ 1 := by
  obtain ⟨B,hB⟩ := exists_isTranscendenceBasis ℂ (Aff q)
  let u : Aff q →ₐ[ℂ] functionField q := Subalgebra.inclusion
    (IntermediateField.algebra_adjoin_le_adjoin ℂ (ran q Prod.fst))
  have hi : Function.Injective u := fun _ _ h => Subtype.ext (congrArg (fun z : functionField q => z.val) h)
  have h := (hB.1.map' (f := u) hi).cardinalMk_le_trdeg
  rwa [hB.cardinalMk_eq_trdeg,degree_one hq hc] at h

def At (q : (Point n → ℂ) →ₐ[ℂ] K) (x : Vec n) (e : Aff q →ₐ[ℂ] ℂ) :=
  ∀ i, e (coord q i) = x i

theorem at_point (hq : Generic V q) {p : Point n} (hp : p ∈ V) :
    ∃ e, At q p.1 e := by
  obtain ⟨e,he⟩ := evaluation q (F := Prod.fst) (t := p.1) (by
    intro f hf h
    exact hq.2 _ (hf.comp (fun (v : Coord n → ℂ) i => v (.inl i)) (fun _ => Poly.x _)) h p hp)
  exact ⟨e,fun i => he _ (Poly.x i) _ rfl⟩

/-- Uniform zero count on distinct additive vectors. The possible equations
are the entire complex span, and their coefficients may depend on the fiber. -/
theorem affine_zeros (hq : Generic V q) (hc : AddDim V 1) {J : Type} [Fintype J]
    (a : J → Aff q) :
    ∃ C : ℕ, ∀ g ∈ span ℂ (range a), g ≠ 0 → ∀ s : Finset (Vec n),
      (∀ x ∈ s, ∃ e, At q x e ∧ e g = 0) → s.card ≤ C := by
  classical
  choose D hD using fun j => coordinate_bound (aff_degree hq hc) (coord q j) a
  refine ⟨∏ j, D j,fun g hg hn s hs => ?_⟩
  let T := fun j => s.image (fun x => x j)
  have ht (j : Fin n) : (T j).card ≤ D j := by
    have H (u : T j) : ∃ e : Aff q →ₐ[ℂ] ℂ, e (coord q j) = u.val ∧ e g = 0 := by
      obtain ⟨x,hx,he⟩ := Finset.mem_image.mp u.property
      obtain ⟨e,he',hz⟩ := hs x hx
      exact ⟨e,(he' j).trans he,hz⟩
    choose φ hφ hz using H
    have hi : Function.Injective (fun i => φ i (coord q j)) :=
      fun u v he => Subtype.ext ((hφ u).symm.trans (he.trans (hφ v)))
    simpa using hD j g hg hn (T j) φ hi hz
  let r : s → (j : Fin n) → T j := fun x j =>
    ⟨x.val j,Finset.mem_image_of_mem _ x.property⟩
  have hi : Function.Injective r := fun x y he =>
    Subtype.ext (funext fun j => congrArg Subtype.val (congrFun he j))
  have h := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_coe,Fintype.card_pi] at h
  exact h.trans (Finset.prod_le_prod fun j _ => by simpa using ht j)

end EAC.ResultI.Count
end

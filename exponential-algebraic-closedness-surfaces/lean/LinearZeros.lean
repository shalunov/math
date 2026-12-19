module
public import Filtration
@[expose] public section
noncomputable section
open Set Module Submodule
namespace EAC.ResultI.Count
variable {A : Type} [CommRing A] [Algebra ℂ A]
variable {t : A} {W : Submodule ℂ A}

/-- Every separating finite family of values of t can be interpolated in a single layer. -/
theorem interpolate (h1 : 1 ∈ unionSpace t W) {I : Type} [Fintype I]
    (φ : I → A →ₐ[ℂ] ℂ) (hi : Function.Injective (fun i => φ i t)) :
    ∃ n, ∀ j ≥ n, Function.Surjective
      (((AlgHom.pi φ).toLinearMap).comp (layer t W j).subtype) := by
  classical
  let b (i : I) : A := ∏ k ∈ Finset.univ.erase i,
      (t - algebraMap ℂ A (φ k t)) * algebraMap ℂ A (φ i t - φ k t)⁻¹
  have h (i : I) : b i ∈ Algebra.adjoin ℂ ({t} : Set A) := by
    apply Subalgebra.prod_mem
    intro k _
    exact Subalgebra.mul_mem _ (Subalgebra.sub_mem _
      (Algebra.subset_adjoin (mem_singleton _)) (Subalgebra.algebraMap_mem _ _))
      (Subalgebra.algebraMap_mem _ _)
  have val (i k : I) : φ k (b i) = if i = k then 1 else 0 := by
    simp only [b,map_prod,map_mul,map_sub,AlgHom.commutes]
    split_ifs with he
    · subst k
      exact Finset.prod_eq_one fun j hj =>
        mul_inv_cancel₀ (sub_ne_zero.mpr (hi.ne (Finset.mem_erase.mp hj).1.symm))
    · exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm he,Finset.mem_univ _⟩)
        (by simp)
  have hh (i : I) : ∃ n, b i ∈ layer t W n :=
    (big_iff _ _).mp (by simpa using stable _ _ (h i) 1 h1)
  choose m hm using hh
  obtain ⟨n,hn⟩ := Finite.bddAbove_range m
  refine ⟨n,fun j hj v => ⟨⟨∑ i, v i • b i,?_⟩,?_⟩⟩
  · exact sum_mem fun i _ => smul_mem _ _ (inc t W ((hn (mem_range_self i)).trans hj) (hm i))
  · funext k
    change φ k (∑ i, v i • b i) = v k
    simp [map_sum,map_smul,val,smul_eq_mul]

variable [IsDomain A]

theorem count_via_rank [FiniteDimensional ℂ W] (h1 : 1 ∈ unionSpace t W)
    {g : A} (hg : g ≠ 0) {d : ℕ}
    (h : ∀ n, ∀ x ∈ layer t W n, g*x ∈ layer t W (n+d))
    {I : Type} [Fintype I] (φ : I → A →ₐ[ℂ] ℂ) (hi : Function.Injective (fun i => φ i t))
    (hz : ∀ i, φ i g = 0) : Fintype.card I ≤ d * finrank ℂ W := by
  obtain ⟨n,hn⟩ := interpolate h1 φ hi
  let U := layer t W n
  let V := layer t W (n+d)
  have : FiniteDimensional ℂ U := finite_layer _ _ _
  have : FiniteDimensional ℂ V := finite_layer _ _ _
  let e := (AlgHom.pi φ).toLinearMap.comp V.subtype
  have he : LinearMap.range e = ⊤ := LinearMap.range_eq_top.mpr (hn _ (by omega))
  let m : U →ₗ[ℂ] V := ((LinearMap.mulLeft ℂ g).comp U.subtype).codRestrict V fun x => h n x x.property
  have hm (x : U) : m x ∈ LinearMap.ker e := by
    rw [LinearMap.mem_ker]
    funext i
    change φ i (g*x.val) = 0
    rw [map_mul,hz,zero_mul]
  have inj : Function.Injective (m.codRestrict (LinearMap.ker e) hm) := by
    intro x y hxy
    exact Subtype.ext (mul_left_cancel₀ hg (congrArg (fun z : LinearMap.ker e => z.val.val) hxy))
  have hb := LinearMap.finrank_le_finrank_of_injective inj
  have hh := e.finrank_range_add_finrank_ker
  rw [he,finrank_top,finrank_pi] at hh
  have H : finrank ℂ V ≤ finrank ℂ U + d*finrank ℂ W := growth t W n d
  omega

/-- Uniformity in *all* complex linear combinations, even if the
coefficients are chosen after choosing the finite set of points. -/
theorem uniform_coordinate (t : A) (ht : Algebra.IsAlgebraic (Algebra.adjoin ℂ ({t} : Set A)) A)
    {J : Type} [Fintype J] (a : J → A) :
    ∃ C : ℕ, ∀ g ∈ span ℂ (range a), g ≠ 0 →
      ∀ (I : Type) [Fintype I] (φ : I → A →ₐ[ℂ] ℂ), Function.Injective (fun i => φ i t) →
        (∀ i, φ i g = 0) → Fintype.card I ≤ C := by
  classical
  let S := Algebra.adjoin ℂ ({t} : Set A)
  obtain ⟨r,hr,hi⟩ := Algebra.IsAlgebraic.exists_integral_multiples S (Finset.univ.image a)
  let f : J → A := fun j => r.val * a j
  let B := Algebra.adjoin S (range f)
  have : Module.Finite S B := Algebra.finite_adjoin_of_finite_of_isIntegral
    (finite_range f) (by rintro _ ⟨j,rfl⟩; exact hi _ (Finset.mem_image_of_mem a (Finset.mem_univ j)))
  obtain ⟨N,v,hv⟩ := (show ∃ N : ℕ, ∃ v : Fin N → B, span S (range v) = ⊤ from Module.Finite.exists_fin)
  let b : Fin N → A := fun i => (v i).val
  let U := span ℂ (range b)
  have : FiniteDimensional ℂ U := Module.Finite.span_of_finite _ (finite_range b)
  have hall (x : B) : x.val ∈ unionSpace t U := by
    have hx : x ∈ span S (range v) := hv.symm ▸ mem_top
    induction hx using span_induction with
    | mem x h =>
      obtain ⟨i,rfl⟩ := h
      exact base_le _ _ (subset_span (mem_range_self (f := b) i))
    | zero => exact zero_mem _
    | add x y _ _ hx hy => exact add_mem hx hy
    | smul s x _ hx => exact stable t U s.property x hx
  have mult (u : J × Fin N) : ∃ d, f u.1 * b u.2 ∈ layer t U d :=
    (big_iff t U).mp (hall (⟨f u.1,Algebra.subset_adjoin (mem_range_self _)⟩ * v u.2))
  choose k hk using mult
  obtain ⟨d,hd⟩ := Finite.bddAbove_range k
  refine ⟨d * finrank ℂ U,fun g hga hg I _ φ hin hz => ?_⟩
  have hx : r.val * g ≠ 0 := mul_ne_zero (fun h => hr (Subtype.ext h)) hg
  apply count_via_rank (t := t) (W := U) (g := r.val*g) (hall 1) hx _ φ hin
  · intro i
    rw [map_mul,hz,mul_zero]
  apply by_generators
  intro i
  have H : span ℂ (range a) ≤ (layer t U d).comap (LinearMap.mulLeft ℂ (r.val*b i)) := by
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    change r.val * b i * a j ∈ layer t U d
    rw [mul_right_comm]
    exact inc t U (hd (mem_range_self (j,i))) (hk (j,i))
  rw [mul_right_comm]
  exact H hga
end EAC.ResultI.Count
end

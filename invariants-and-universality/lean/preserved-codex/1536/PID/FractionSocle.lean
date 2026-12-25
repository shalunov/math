module

public import PID.FractionBasic
public import Mathlib.LinearAlgebra.DFinsupp
public import Mathlib.Data.Finsupp.ToDFinsupp

/-! The torsion socle is essential. Embed its simple summands separately and
extend the whole map into a direct sum of copies of K/R by Baer's criterion. -/

@[expose] public section
namespace PIDVariant
open Submodule.IsPrincipal Cardinal
open scoped Classical nonZeroDivisors
noncomputable section
universe u

variable (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M]

def socle : Submodule R M :=
  ⨆ S ∈ {S : Submodule R M | IsSimpleModule R S}, S

theorem socle_semisimple : IsSemisimpleModule R (socle R M) := by
  apply isSemisimpleModule_biSup_of_isSemisimpleModule_submodule
  intro S h
  have : IsSimpleModule R S := h
  infer_instance

variable [IsDomain R] [IsPrincipalIdealRing R]

omit [IsPrincipalIdealRing R] in
theorem annihilator_ne_bot (hT : Module.IsTorsion R M) (x : M) :
    Ideal.torsionOf R M x ≠ ⊥ := by
  obtain ⟨a, ha⟩ := hT (x := x)
  intro he
  have hm : (a : R) ∈ Ideal.torsionOf R M x := ha
  rw [he] at hm
  exact nonZeroDivisors.coe_ne_zero a hm

/-- Select a nonzero multiple whose annihilator is a maximal ideal (p). -/
theorem socle_multiple (hT : Module.IsTorsion R M) {x : M} (hx : x ≠ 0) :
    ∃ b : R, b • x ≠ 0 ∧ b • x ∈ socle R M := by
  let I := Ideal.torsionOf R M x
  have h0 : generator I ≠ 0 :=
    mt (eq_bot_iff_generator_eq_zero I).mpr (annihilator_ne_bot R M hT x)
  have hu : ¬ IsUnit (generator I) := fun h =>
    hx ((Ideal.torsionOf_eq_top_iff R x).mp (I.eq_top_of_isUnit_mem (generator_mem I) h))
  obtain ⟨p, hp, b, hb⟩ := WfDvdMonoid.exists_irreducible_factor hu h0
  have hb0 : b ≠ 0 := fun h => h0 (by rw [hb, h, mul_zero])
  have hn : b • x ≠ 0 := by
    intro hz
    obtain ⟨c, hc⟩ := (mem_iff_generator_dvd I).mp (show b ∈ I from hz)
    rw [hb, mul_comm p, mul_assoc] at hc
    exact hp.not_isUnit (isUnit_of_dvd_one ⟨c, mul_left_cancel₀ hb0
      ((mul_one b).trans hc)⟩)
  have hk : p • b • x = 0 := by
    rw [← mul_smul, ← hb]
    exact generator_mem I
  let J := Ideal.torsionOf R M (b • x)
  have hJ : J ≠ ⊤ := mt (Ideal.torsionOf_eq_top_iff R _).mp hn
  have hmax : J.IsMaximal := by
    have h : (Ideal.span {p}).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hp
    have he := h.eq_of_le hJ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hk))
    exact he ▸ h
  have hs : IsSimpleModule R (Submodule.span R {b • x}) :=
    (Ideal.quotTorsionOfEquivSpanSingleton R M (b • x)).isSimpleModule_iff.mp
      (isSimpleModule_iff_isCoatom.mpr hmax.1)
  refine ⟨b, hn, ?_⟩
  have hle : Submodule.span R {b • x} ≤ socle R M := by
    unfold socle
    refine le_iSup_of_le (Submodule.span R {b • x}) ?_
    exact le_iSup_of_le hs le_rfl
  exact hle (Submodule.mem_span_singleton_self _)

/-- In particular, every nonzero submodule of a torsion module meets the socle. -/
theorem socle_essential (hT : Module.IsTorsion R M) (N : Submodule R M) (hN : N ≠ ⊥) :
    ∃ x : M, x ≠ 0 ∧ x ∈ N ∧ x ∈ socle R M := by
  have ex : ∃ x ∈ N, x ≠ (0 : M) := by
    by_contra! he
    exact hN ((Submodule.eq_bot_iff N).mpr he)
  obtain ⟨x, hx, hn⟩ := ex
  obtain ⟨b, hb, hs⟩ := socle_multiple R M hT hn
  exact ⟨_, hb, N.smul_mem b hx, hs⟩

theorem simple_torsion_embedding [IsSimpleModule R M] (hT : Module.IsTorsion R M) :
    ∃ f : M →ₗ[R] FracQuot R, Function.Injective f := by
  have := IsSimpleModule.nontrivial R M
  obtain ⟨x, hx⟩ := exists_ne (0 : M)
  let I := Ideal.torsionOf R M x
  have h0 := mt (eq_bot_iff_generator_eq_zero I).mpr (annihilator_ne_bot R M hT x)
  have h : ∃ f : (R ⧸ I) →ₗ[R] FracQuot R, Function.Injective f := by
    have emb := exists_residue_embedding R (generator I) h0
    rw [Ideal.span_singleton_generator I] at emb
    obtain ⟨f, hf, _⟩ := emb
    exact ⟨f, hf⟩
  obtain ⟨f, hf⟩ := h
  let e : (R ⧸ I) ≃ₗ[R] M := (LinearMap.toSpanSingleton R M x).quotKerEquivOfSurjective
    (IsSimpleModule.toSpanSingleton_surjective R hx)
  exact ⟨f ∘ₗ e.symm.toLinearMap, hf.comp e.symm.injective⟩

omit [IsDomain R] [IsPrincipalIdealRing R] in
theorem torsion_submodule (hT : Module.IsTorsion R M) (N : Submodule R M) :
    Module.IsTorsion R N := by
  intro x
  obtain ⟨a, ha⟩ := hT (x := (x : M))
  exact ⟨a, Subtype.ext ha⟩

theorem semisimple_torsion_embedding [IsSemisimpleModule R M]
    (hT : Module.IsTorsion R M) (α : Type u) (hα : #M ≤ #α) :
    ∃ f : M →ₗ[R] (α →₀ FracQuot R), Function.Injective f := by
  obtain ⟨s, e, _, hs⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R M
  have hsimple (i : s) : ∃ f : i.val →ₗ[R] FracQuot R, Function.Injective f := by
    have := hs i
    exact simple_torsion_embedding R _ (torsion_submodule R M hT i.val)
  choose f hf using hsimple
  have hn (i : s) : ∃ x : i.val, x ≠ 0 := by
    have := hs i
    have := IsSimpleModule.nontrivial R i.val
    exact exists_ne 0
  choose x hx using hn
  let g := fun i : s => e.symm (DFinsupp.single i (x i))
  have hg : Function.Injective g := by
    intro i j hij
    by_contra hne
    have he := DFunLike.congr_fun (e.symm.injective hij) i
    rw [DFinsupp.single_eq_same, DFinsupp.single_eq_of_ne hne] at he
    exact hx i he
  obtain ⟨a⟩ := (le_def s α).mp ((mk_le_of_injective hg).trans hα)
  let l : (Π₀ i : s, i.val) →ₗ[R] (Π₀ _ : s, FracQuot R) :=
    DFinsupp.mapRange.linearMap f
  have hl : Function.Injective l := by
    intro y z he
    exact DFinsupp.ext fun i => hf i (DFunLike.congr_fun he i)
  let d := (finsuppLequivDFinsupp (ι := s) (M := FracQuot R) R).symm
  exact ⟨Finsupp.lmapDomain _ R a ∘ₗ d.toLinearMap ∘ₗ l ∘ₗ e.toLinearMap,
    (Finsupp.mapDomain_injective a.injective).comp
      (d.injective.comp (hl.comp e.injective))⟩

theorem torsion_embedding (hT : Module.IsTorsion R M) (α : Type u) (hα : #M ≤ #α) :
    ∃ f : M →ₗ[R] (α →₀ FracQuot R), Function.Injective f := by
  let S := socle R M
  have := socle_semisimple R M
  obtain ⟨g, hg⟩ := semisimple_torsion_embedding R S (torsion_submodule R M hT S)
    α ((mk_subtype_le _).trans hα)
  obtain ⟨f, hf⟩ := (fracQuot_copies_baer R α).extension_property S.subtype
    S.injective_subtype g
  refine ⟨f, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro x hx
  by_contra hne
  obtain ⟨b, hb, hs⟩ := socle_multiple R M hT hne
  let y : S := ⟨_, hs⟩
  have he : g y = 0 := by
    rw [← hf]
    change f (b • x) = 0
    rw [map_smul, hx, smul_zero]
  exact hb (congrArg Subtype.val (hg (he.trans (map_zero g).symm)))

#print axioms socle_essential
#print axioms torsion_embedding

end
end PIDVariant

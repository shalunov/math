module
public import PID.FractionTorsionHull

/-! The injective hull, including the classification sentence of §15.3.6. -/

@[expose] public section
namespace PIDVariant
open IsDedekindDomain
open scoped Classical nonZeroDivisors
noncomputable section
universe u
variable {R M N L : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] [AddCommGroup L] [Module R L]

theorem IsHull.unique {e : M →ₗ[R] N} {f : M →ₗ[R] L} (he : IsHull e) (hf : IsHull f) :
    ∃ d : N ≃ₗ[R] L, d.toLinearMap ∘ₗ e = f := by
  obtain ⟨g,hg⟩ := (Module.Baer.of_injective hf.1).extension_property e he.2.1 f
  have hg' := he.2.2.injective_extension hf.2.1 hg
  obtain ⟨t,ht⟩ := (Module.Baer.of_injective he.1).extension_property g hg' LinearMap.id
  have ht' : Function.Injective t := hf.2.2.injective_extension he.2.1
    (by rw [← hg, ← LinearMap.comp_assoc, ht, LinearMap.id_comp])
  have hs : Function.Surjective g := fun y => ⟨t y, ht' (DFunLike.congr_fun ht (t y))⟩
  exact ⟨LinearEquiv.ofBijective g ⟨hg',hs⟩,hg⟩

variable [IsDomain R] [IsPrincipalIdealRing R]

abbrev HullModel (R I : Type u) [CommRing R] {J : Type u} (p : J → HeightOneSpectrum R) :=
  (I →₀ FractionRing R) × PrimarySum p

set_option backward.isDefEq.respectTransparency false in
theorem hull_model_injective (I : Type u) {J : Type u} (p : J → HeightOneSpectrum R) :
    Module.Injective R (HullModel R I p) := by
  apply Module.Baer.injective
  apply baer_of_divisible
  intro a ha x
  obtain ⟨y,hy⟩ := finsupp_divisible R (fraction_divisible R) ha x.1
  obtain ⟨z,hz⟩ := primarySum_divisible p ha x.2
  exact ⟨(y,z), Prod.ext hy hz⟩

/- The full non-torsion component is the localization of M. Its structure
map has torsion kernel. Essentiality follows by clearing a denominator and
then clearing the discrepancy in the primary components. -/
set_option backward.isDefEq.respectTransparency false in
theorem exists_hull (R M : Type u) [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [Module R M] :
    ∃ (I J : Type u) (p : J → HeightOneSpectrum R)
      (e : M →ₗ[R] HullModel R I p), IsHull (R := R) (N := HullModel R I p) e := by
  let T := Submodule.torsion R M
  obtain ⟨J,p,g,hg,hgi,hge⟩ := torsion_hull
    (Submodule.torsion_isTorsion (R := R) (M := M))
  obtain ⟨f,hf⟩ := (Module.Baer.of_injective hg).extension_property T.subtype T.injective_subtype g
  let V := LocalizedModule R⁰ M
  let q := LocalizedModule.mkLinearMap R⁰ M
  let I := Module.Free.ChooseBasisIndex (FractionRing R) V
  let d : V ≃ₗ[R] (I →₀ FractionRing R) :=
    (Module.Free.chooseBasis (FractionRing R) V).repr.restrictScalars R
  let e : M →ₗ[R] HullModel R I p := (d.toLinearMap ∘ₗ q).prod f
  have hq (x : M) : q x = 0 ↔ x ∈ T := IsLocalizedModule.eq_zero_iff R⁰ q
  have hf' (x : T) : f x = g x := DFunLike.congr_fun hf x
  refine ⟨I,J,p,e,hull_model_injective I p,?_,?_⟩
  · refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have h1 : d (q x) = 0 := congrArg Prod.fst hx
    have ht := (hq x).mp (d.map_eq_zero_iff.mp h1)
    have h2 : g ⟨x,ht⟩ = 0 := (hf' ⟨x,ht⟩).symm.trans (congrArg Prod.snd hx)
    exact congrArg Subtype.val (hgi (h2.trans (map_zero g).symm))
  · rintro ⟨v,w⟩ hn
    by_cases hv : v = 0
    · subst v
      obtain ⟨a,ha,x,hx⟩ := hge w (fun hw => hn (Prod.ext rfl hw))
      refine ⟨a,fun hh => ha (congrArg Prod.snd hh),x,Prod.ext ?_ ((hf' x).trans hx)⟩
      change d (q x) = a • (0 : I →₀ FractionRing R)
      rw [(hq x).mpr x.property, map_zero, smul_zero]
    obtain ⟨⟨x,a⟩,ha : a • d.symm v = q x⟩ := IsLocalizedModule.surj R⁰ q (d.symm v)
    have hd : d (q x) = (a : R) • v := by
      rw [← ha, Submonoid.smul_def, map_smul, d.apply_symm_apply]
    obtain ⟨b,hb⟩ := primarySum_torsion p (x := f x - (a : R) • w)
    have hw : (b : R) • f x = (b : R) • (a : R) • w :=
      sub_eq_zero.mp ((smul_sub (b : R) (f x) ((a : R) • w)).symm.trans hb)
    refine ⟨(b : R) * (a : R), ?_, (b : R) • x, Prod.ext ?_ ?_⟩
    · intro hh
      have h0 : ((b : R) * (a : R)) • v = 0 := congrArg Prod.fst hh
      exact hv ((smul_eq_zero.mp h0).resolve_left
        (mul_ne_zero (nonZeroDivisors.coe_ne_zero b) (nonZeroDivisors.coe_ne_zero a)))
    · change d (q ((b : R) • x)) = ((b : R) * (a : R)) • v
      rw [map_smul, map_smul, hd, mul_smul]
    · change f ((b : R) • x) = ((b : R) * (a : R)) • w
      rw [map_smul, hw, mul_smul]

theorem hull_classification {e : M →ₗ[R] N} (he : IsHull e) :
    ∃ (I J : Type u) (p : J → HeightOneSpectrum R), Nonempty (N ≃ₗ[R] HullModel R I p) := by
  obtain ⟨I,J,p,_,hf⟩ := exists_hull R M
  obtain ⟨d,_⟩ := he.unique hf
  exact ⟨I,J,p,⟨d⟩⟩

#print axioms exists_hull
#print axioms hull_classification
end
end PIDVariant

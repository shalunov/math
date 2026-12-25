module
public import PID.FractionPrimary

/-! Taking injective hulls of each simple constituent of the socle. -/

@[expose] public section
namespace PIDVariant
open IsDedekindDomain
open scoped Classical nonZeroDivisors
noncomputable section
universe u

variable {R M N I : Type u} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]

theorem EssentialImage.injective_extension {S : Type u} [AddCommGroup S] [Module R S]
    {i : S →ₗ[R] M} (hi : EssentialImage i) {g : S →ₗ[R] N} (hg : Function.Injective g)
    {f : M →ₗ[R] N} (hf : f ∘ₗ i = g) : Function.Injective f := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  by_contra hn
  obtain ⟨a,ha,s,hs⟩ := hi x hn
  have he : g s = 0 := by rw [← hf, LinearMap.comp_apply, hs, map_smul, hx, smul_zero]
  exact ha (hs.symm.trans ((congrArg i (hg (he.trans (map_zero g).symm))).trans (map_zero i)))

/-- Each coordinate can be brought into the required submodule by
multiplying by a scalar, without killing the whole vector. -/
theorem essential_sum {X Y : I → Type u}
    [∀ i, AddCommGroup (X i)] [∀ i, Module R (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Module R (Y i)]
    (f : ∀ i, X i →ₗ[R] Y i) (hf : ∀ i, EssentialImage (f i)) :
    EssentialImage (DFinsupp.mapRange.linearMap f) := by
  intro y hy
  have h (s : Finset I) :
      ∃ c : R, c • y ≠ 0 ∧ ∀ i ∈ s, c • y i ∈ LinearMap.range (f i) := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, by rw [one_smul]; exact hy, fun i hi => False.elim (by simp at hi)⟩
    | @insert i s _ ih =>
      obtain ⟨a,ha,hs⟩ := ih
      by_cases h0 : a • y i = 0
      · refine ⟨a, ha, fun j hj => ?_⟩
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact ⟨0, (map_zero _).trans h0.symm⟩
        · exact hs j hj
      obtain ⟨b,hb,hmem⟩ := hf i _ h0
      refine ⟨b*a, ?_, fun j hj => ?_⟩
      · rw [mul_smul]
        exact fun hz => hb (DFunLike.congr_fun hz i)
      · rw [mul_smul]
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hmem
        · exact (LinearMap.range (f j)).smul_mem _ (hs j hj)
  obtain ⟨a,ha,hm⟩ := h y.support
  refine ⟨a,ha,?_⟩
  change a • y ∈ LinearMap.range (DFinsupp.mapRange.linearMap f)
  rw [DFinsupp.range_mapRangeLinearMap]
  intro i _
  change a • y i ∈ LinearMap.range (f i)
  by_cases hi : i ∈ y.support
  · exact hm i hi
  · rw [DFinsupp.notMem_support_iff.mp hi, smul_zero]
    exact Submodule.zero_mem _

set_option backward.isDefEq.respectTransparency false

variable [IsDomain R] [IsPrincipalIdealRing R]

abbrev PrimarySum (p : I → HeightOneSpectrum R) := Π₀ i, Primary (p i)

theorem primarySum_divisible (p : I → HeightOneSpectrum R) {a : R} (ha : a ≠ 0)
    (x : PrimarySum p) : ∃ y : PrimarySum p, a • y = x := by
  induction x using DFinsupp.induction with
  | h0 => exact ⟨0, smul_zero _⟩
  | ha i b x _ _ ih =>
    obtain ⟨y, rfl⟩ := ih
    obtain ⟨z, rfl⟩ := primary_divisible (p i) ha b
    refine ⟨DFinsupp.single i z + y, DFinsupp.ext fun j => ?_⟩
    by_cases he : j = i
    · subst j
      change a • ((DFinsupp.single i z : PrimarySum p) i + y i) = (DFinsupp.single i (a • z) : PrimarySum p) i + a • y i
      rw [DFinsupp.single_eq_same, DFinsupp.single_eq_same, smul_add]
    · change a • ((DFinsupp.single i z : PrimarySum p) j + y j) = (DFinsupp.single i (a • z) : PrimarySum p) j + a • y j
      rw [DFinsupp.single_eq_of_ne he, DFinsupp.single_eq_of_ne he, zero_add, zero_add]

omit [IsPrincipalIdealRing R] in
theorem primarySum_torsion (p : I → HeightOneSpectrum R) : Module.IsTorsion R (PrimarySum p) := by
  intro x
  induction x using DFinsupp.induction with
  | h0 => exact ⟨1, smul_zero _⟩
  | ha i b x _ _ ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨c,hc⟩ := fracQuot_torsion R (x := b.val)
    have hz : c • b = 0 := Subtype.ext hc
    refine ⟨a*c, DFinsupp.ext fun j => ?_⟩
    have hj : (a : R) • x j = 0 := DFunLike.congr_fun ha j
    change ((a : R) * (c : R)) • ((DFinsupp.single i b : PrimarySum p) j + x j) = 0
    rw [smul_add, mul_smul, mul_comm, mul_smul, hj, smul_zero, add_zero]
    by_cases he : j = i
    · subst j
      rw [DFinsupp.single_eq_same, show (c : R) • b = 0 from hz, smul_zero]
    · rw [DFinsupp.single_eq_of_ne he, smul_zero, smul_zero]

theorem torsion_hull (hT : Module.IsTorsion R M) :
    ∃ (J : Type u) (p : J → HeightOneSpectrum R) (f : M →ₗ[R] PrimarySum p), IsHull (R := R) (M := M) (N := PrimarySum p) f := by
  let S := socle R M
  have := socle_semisimple R M
  obtain ⟨s, d, _, hs⟩ := IsSemisimpleModule.exists_linearEquiv_dfinsupp R S
  have h (i : s) : ∃ (p : HeightOneSpectrum R) (e : i.val →ₗ[R] Primary p), IsHull e := by
    have := hs i
    exact simple_hull (torsion_submodule R S (torsion_submodule R M hT S) i.val)
  choose p e he using h
  let g : S →ₗ[R] PrimarySum p := DFinsupp.mapRange.linearMap e ∘ₗ d.toLinearMap
  have hg : Function.Injective g := by
    intro x y hxy
    exact d.injective <| DFinsupp.ext fun i => (he i).2.1 (DFunLike.congr_fun hxy i)
  have hB := baer_of_divisible R (Q := PrimarySum p) (primarySum_divisible p)
  obtain ⟨f,hf⟩ := hB.extension_property S.subtype S.injective_subtype g
  have hS : EssentialImage S.subtype := by
    intro x hx
    obtain ⟨a,ha,hs⟩ := socle_multiple R M hT hx
    exact ⟨a,ha,⟨_,hs⟩,rfl⟩
  refine ⟨s,p,f,hB.injective,hS.injective_extension (N := PrimarySum p) (f := f) (g := g) hg hf,fun y hy => ?_⟩
  obtain ⟨a,ha,x,hx⟩ := essential_sum e (fun i => (he i).2.2) y hy
  refine ⟨a,ha,S.subtype (d.symm x),?_⟩
  rw [← LinearMap.comp_apply, hf]
  change DFinsupp.mapRange.linearMap e (d (d.symm x)) = _
  rw [d.apply_symm_apply, hx]

#print axioms essential_sum
#print axioms torsion_hull
end
end PIDVariant

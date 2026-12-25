module

public import PID.FractionSocle
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! The universal divisible module from §15.3.6. The first component
rationalizes the quotient by torsion. The second extends the socle embedding. -/

@[expose] public section
namespace PIDVariant
open Cardinal
open scoped Classical nonZeroDivisors
noncomputable section
universe u

/-- Choose coordinates with at most one index per vector. -/
theorem vector_embedding (K M α : Type u) [Field K] [AddCommGroup M] [Module K M]
    (h : #M ≤ #α) : ∃ f : M →ₗ[K] (α →₀ K), Function.Injective f := by
  let b := Module.Free.chooseBasis K M
  obtain ⟨e⟩ := (le_def _ α).mp ((mk_le_of_injective b.injective).trans h)
  exact ⟨Finsupp.lmapDomain _ K e ∘ₗ b.repr.toLinearMap,
    (Finsupp.mapDomain_injective e.injective).comp b.repr.injective⟩

theorem copies_size (α B : Type u) [Infinite α] [Zero B] (h : #B ≤ #α) :
    #(α →₀ B) ≤ #α := by
  rcases subsingleton_or_nontrivial B with hs|hn
  · exact (le_one_iff_subsingleton.mpr inferInstance).trans
      (one_le_aleph0.trans (aleph0_le_mk α))
  · rw [mk_finsupp_of_infinite]
    exact max_le le_rfl h

section Domain
variable (R M α : Type u) [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]
  [Countable R] [Infinite α]

omit [IsDomain R] in
theorem fraction_copies_size : #(α →₀ FractionRing R) ≤ #α := by
  apply copies_size
  rw [mk_fractionRing]
  exact mk_le_aleph0.trans (aleph0_le_mk α)

omit [IsDomain R] in
theorem host_size : #(FreeHost R α) ≤ #α := by
  have hQ : #((α →₀ FracQuot R)) ≤ #α := by
    apply copies_size
    apply (mk_le_of_surjective (integralCopy R).mkQ_surjective).trans
    rw [mk_fractionRing]
    exact mk_le_aleph0.trans (aleph0_le_mk α)
  rw [FreeHost, mk_prod, lift_id, lift_id]
  exact (mul_le_mul' (fraction_copies_size R α) hQ).trans_eq
    (Cardinal.mul_eq_self (aleph0_le_mk α))

/-- A torsion-free module embeds in its localization at the nonzero scalars.
That localization is a K-vector space, still within the original infinite bound. -/
theorem rationalize_embedding [Module.IsTorsionFree R M] (h : #M ≤ #α) :
    ∃ f : M →ₗ[R] (α →₀ FractionRing R), Function.Injective f := by
  let V := LocalizedModule R⁰ M
  let q : M →ₗ[R] V := LocalizedModule.mkLinearMap R⁰ M
  have hq : Function.Injective q := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    obtain ⟨a, ha, he⟩ := (LocalizedModule.mem_ker_mkLinearMap_iff
      (M := M) (S := R⁰) (m := x)).mp hx
    exact (smul_eq_zero.mp he).resolve_left (nonZeroDivisors.ne_zero ha)
  have hV : #V ≤ #α := by
    have hS : #(↥R⁰) ≤ #α := mk_le_aleph0.trans (aleph0_le_mk α)
    have hv := OreLocalization.cardinalMk_le_max R⁰ M
    rw [lift_id, lift_id] at hv
    exact hv.trans (max_le hS h)
  obtain ⟨g, hg⟩ := vector_embedding (FractionRing R) V α hV
  exact ⟨(g.restrictScalars R) ∘ₗ q, hg.comp hq⟩

variable [IsPrincipalIdealRing R]

/-- The full cogenerator construction, for arbitrary modules within the size bound. -/
theorem exists_host_embedding (h : #M ≤ #α) :
    ∃ f : M →ₗ[R] FreeHost R α, Function.Injective f := by
  let T := Submodule.torsion R M
  obtain ⟨g, hg⟩ := torsion_embedding R T (Submodule.torsion_isTorsion (R := R) (M := M)) α
    ((mk_subtype_le _).trans h)
  obtain ⟨f, hf⟩ := (fracQuot_copies_baer R α).extension_property
    T.subtype T.injective_subtype g
  obtain ⟨k, hk⟩ := rationalize_embedding R (M ⧸ T) α
    ((mk_le_of_surjective T.mkQ_surjective).trans h)
  refine ⟨(k ∘ₗ T.mkQ).prod f, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro x hx
  have hkx : k (T.mkQ x) = 0 := congrArg Prod.fst hx
  have ht : x ∈ T := (Submodule.Quotient.mk_eq_zero T).mp (hk (hkx.trans (map_zero k).symm))
  have hfx : f x = 0 := congrArg Prod.snd hx
  have hgx : g ⟨x, ht⟩ = 0 := by rw [← hf]; exact hfx
  exact congrArg Subtype.val (hg (hgx.trans (map_zero g).symm))

end Domain

/-- For a field, K alone suffices. This statement makes no countability
assumption because it uses the base field itself as its fraction field. -/
theorem field_embedding (R M α : Type u) [Field R] [AddCommGroup M] [Module R M]
    (h : #M ≤ #α) :
    IsFractionRing R R ∧ ∃ f : M →ₗ[R] (α →₀ R), Function.Injective f :=
  ⟨inferInstance, vector_embedding R M α h⟩

#print axioms host_size
#print axioms rationalize_embedding
#print axioms exists_host_embedding
#print axioms field_embedding

end
end PIDVariant

module
public import StrictCompactIncidence14
@[expose] public section
noncomputable section
open Set Filter Topology Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Return14
open Count.HP.Path.Relative
variable {R T : Type} [CommRing R] [IsDomain R] [CommRing T] [IsDomain T]
  [Algebra ℂ R] [Algebra ℂ T] [Algebra R T] [IsScalarTower ℂ R T] [FaithfulSMul R T]
  [Algebra.FiniteType ℂ R] [Algebra.FiniteType ℂ T]

/-- Equal-dimensional dominant affine maps have actual source closed
points above a nonempty principal open, not just extension-valued points. -/
theorem finite_degree_places {D : ℕ} (low : trdeg ℂ R=D) (up : trdeg ℂ T≤D) :
    ∃a:R,a≠0 ∧ ∀τ:R→ₐ[ℂ]ℂ,τ a≠0 → ∃ω:T→ₐ[ℂ]ℂ,∀r,ω (algebraMap R T r)=τ r := by
  let K:=FractionRing T
  let j:=IsScalarTower.toAlgHom ℂ T K
  have td : trdeg ℂ T=D := le_antisymm up (low ▸ trdeg_le_of_injective (IsScalarTower.toAlgHom ℂ R T) (FaithfulSMul.algebraMap_injective R T))
  obtain ⟨B,hB⟩:=exists_isTranscendenceBasis ℂ T
  letI : Algebra.IsAlgebraic T K := IsLocalization.isAlgebraic K (nonZeroDivisors T)
  have kd : trdeg ℂ K=D :=
    ((hB.algebraMap_comp (A:=K)).cardinalMk_eq_trdeg.symm.trans hB.cardinalMk_eq_trdeg).trans td
  letI : Algebra.IsAlgebraic R K := alg_of_equal_finite_degree low kd
  obtain ⟨m,f,surj⟩:=Algebra.FiniteType.iff_quotient_mvPolynomial''.mp (inferInstance : Algebra.FiniteType ℂ T)
  let z (i : Fin m) := j (f (X i))
  let S:=Algebra.adjoin R (range z)
  have incl (b:T) : j b ∈ S := by
    obtain ⟨P,rfl⟩:=surj b
    induction P using MvPolynomial.induction_on with
    | C a =>
      rw [MvPolynomial.algHom_C,j.commutes]
      rw [IsScalarTower.algebraMap_apply ℂ R K]
      exact S.algebraMap_mem _
    | add P Q p q => simpa only [map_add] using S.add_mem p q
    | mul_X P i p => simpa only [map_mul] using S.mul_mem p (Algebra.subset_adjoin (mem_range_self i) : z i∈S)
  let h := j.codRestrict (S.restrictScalars ℂ) incl
  obtain ⟨a,ne,open_⟩:=spread_over_complex z (fun i=>Algebra.IsAlgebraic.isAlgebraic (R:=R) (z i))
  refine ⟨a,ne,fun τ live=>?_⟩
  obtain ⟨ρ,over⟩:=open_ τ live
  refine ⟨ρ.comp h,fun r=>?_⟩
  have e : h (algebraMap R T r)=algebraMap R S r := Subtype.ext ((IsScalarTower.algebraMap_apply R T K r).symm)
  exact (congrArg ρ e).trans (over r)

/-- A compact projective witness for a Zariski-dense generic incidence
extends to every closed point, without a proper mapping theorem. -/
theorem ring_compact_incidence {D : ℕ} (low : trdeg ℂ R=D) (up : trdeg ℂ T≤D)
    {ι E : Type} [TopologicalSpace E] (param : ι→R) (B : Set E) (compact : IsCompact B)
    (I : Set ((ι→ℂ) × E)) (closed : IsClosed I)
    (generic : ∀ω:T→ₐ[ℂ]ℂ,∃x∈B,((fun i=>ω (algebraMap R T (param i))),x)∈I) :
    ∀τ:R→ₐ[ℂ]ℂ,∃x∈B,((fun i=>τ (param i)),x)∈I := by
  obtain ⟨a,ne,open_⟩:=finite_degree_places low up
  intro τ
  obtain ⟨σ,live,lim⟩:=Normal14.affine_dense τ a ne
  choose ω over using fun j=>open_ (σ j) (live j)
  choose x mem inc using fun j=>generic (ω j)
  let U:=Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨v,hv,vlim⟩:=compact.ultrafilter_le_nhds' (U.map x)
    (show B∈U.map x by change ∀ᶠ j in (U:Filter ℕ),x j∈B; exact .of_forall mem)
  refine ⟨v,hv,?_⟩
  have pl : Tendsto (fun j i=>σ j (param i)) (U : Filter ℕ) (𝓝 (fun i=>τ (param i))) :=
    tendsto_pi_nhds.mpr fun i=>lim _
  have xl : Tendsto x (U:Filter ℕ) (𝓝 v) := vlim
  exact closed.mem_of_tendsto (pl.prodMk_nhds xl) (.of_forall fun j=>by simpa only [over j] using inc j)
end EAC.ResultI.Return14
end

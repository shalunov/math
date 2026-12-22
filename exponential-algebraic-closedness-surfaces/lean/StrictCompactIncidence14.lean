module
public import StrictActualChow14
public import RelativeFinitePlace14
@[expose] public section
noncomputable section
open Set Filter Topology Algebra
open scoped Classical
namespace EAC.ResultI.Return14
open Count.HP.Path.Relative
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra ℂ R] [Algebra R K]
  [Algebra ℂ K] [IsScalarTower ℂ R K] [FaithfulSMul R K] {ι : Type} [Fintype ι]

/-- A dominant generically finite affine cover admits genuine complex
points above every complex place in one principal open. This is
a closed-point statement with exact equality, not merely a comparison
of kernels after field extension. -/
theorem spread_over_complex (z : ι→K) (alg : ∀i,IsAlgebraic R (z i)) :
    ∃a:R,a≠0 ∧ ∀τ:R→ₐ[ℂ]ℂ,τ a≠0→∃ω:Algebra.adjoin R (range z)→ₐ[ℂ]ℂ,
      ∀r:R,ω (algebraMap R _ r)=τ r := by
  obtain ⟨a,na,spread⟩:=finite_curve_spread z alg
  refine ⟨a,na,fun τ live=>?_⟩
  obtain ⟨L,_,_,ψ,dim,ker⟩:=spread ℂ τ live
  have dz : Algebra.trdeg ℂ L=0 := le_antisymm (dim.trans_eq (trdeg_eq_zero_iff.mpr (inferInstance : Algebra.IsAlgebraic ℂ ℂ))) (bot_le)
  letI : Algebra.IsAlgebraic ℂ L := trdeg_eq_zero_iff.mp dz
  let ρ : L→ₐ[ℂ]ℂ := IsAlgClosed.lift
  let S := Algebra.adjoin R (range z)
  let ω := ρ.comp ψ
  refine ⟨ω,fun r=>?_⟩
  have killed : ψ (algebraMap R S (r-algebraMap ℂ R (τ r)))=0 := (ker _).mpr (by simp [map_sub,τ.commutes])
  have diff : ψ (algebraMap R S r) = algebraMap ℂ L (τ r) := by
    have e : ψ (algebraMap R S r)=ψ (algebraMap ℂ S (τ r)) := by
      simpa only [map_sub,←IsScalarTower.algebraMap_apply ℂ R S,sub_eq_zero] using killed
    exact e.trans (ψ.commutes _)
  change ρ (ψ (algebraMap R S r))=τ r
  rw [diff,ρ.commutes]
  rfl

/-- Compactifying just the source witness turns generic incidence over
the dense principal open into existence at *every* closed point of
the hypersurface. The selected witnesses may approach projective infinity. -/
theorem compact_incidence_extension [Algebra.FiniteType ℂ R] (z : ι→K) (alg : ∀i,IsAlgebraic R (z i))
    {d : ℕ} (param : Fin d→R) {E : Type} [PseudoMetricSpace E] (B : Set E) (compact : IsCompact B)
    (I : Set (Vec d × E)) (closed : IsClosed I)
    (generic : ∀ω:Algebra.adjoin R (range z)→ₐ[ℂ]ℂ,∃x∈B,
      (fun i=>ω (algebraMap R _ (param i)),x)∈I) :
    ∀τ:R→ₐ[ℂ]ℂ,∃x∈B,(fun i=>τ (param i),x)∈I := by
  obtain ⟨a,na,open_places⟩:=spread_over_complex z alg
  intro τ
  obtain ⟨σ,live,lim⟩:=Normal14.affine_dense τ a na
  choose ω ho using fun j=>open_places (σ j) (live j)
  choose x mem inc using fun j=>generic (ω j)
  let U:=Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨v,hv,vlim⟩:=compact.ultrafilter_le_nhds' (U.map x) (show B ∈ U.map x by change ∀ᶠ j in (U:Filter ℕ),x j∈B; exact Filter.Eventually.of_forall mem)
  refine ⟨v,hv,?_⟩
  have plim : Tendsto (fun j i=>σ j (param i)) (U : Filter ℕ) (𝓝 (fun i=>τ (param i))) :=
    tendsto_pi_nhds.mpr (fun i=>lim (param i))
  have xl : Tendsto x (U : Filter ℕ) (𝓝 v) := vlim
  apply closed.mem_of_tendsto (plim.prodMk_nhds xl)
  apply Filter.Eventually.of_forall
  intro j
  simpa only [ho j] using inc j
end EAC.ResultI.Return14
end

module
public import ECCountResolvedCloud16
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Normal14
variable {d:ℕ}
theorem rank_limit_le {E:Type} [NormedAddCommGroup E][NormedSpace ℝ E][FiniteDimensional ℝ E]
    (M:ℕ→E→L[ℝ]E){P:E→L[ℝ]E}(lim:Tendsto M atTop (𝓝 P)){j:ℕ}
    (bd:∀i,finrank ℝ (M i).toLinearMap.range≤j):finrank ℝ P.toLinearMap.range≤j:=by
  by_contra! more
  have bad:(j+1:ℕ)≤P.toLinearMap.rank:=by
    change ((j+1:ℕ):Cardinal)≤Module.rank ℝ P.toLinearMap.range
    rw [←Module.finrank_eq_rank];exact_mod_cast more
  have h:=lim.eventually ((isOpen_setOfPred_nat_le_rank (𝕜:=ℝ) (E:=E) (F:=E) (j+1)).mem_nhds bad)
  obtain ⟨i,hi⟩:=h.exists
  change ((j+1:ℕ):Cardinal)≤Module.rank ℝ (M i).toLinearMap.range at hi
  rw [←Module.finrank_eq_rank] at hi
  have ge:j+1≤finrank ℝ (M i).toLinearMap.range:=by exact_mod_cast hi
  exact (Nat.not_succ_le_self j) (ge.trans (bd _))

/-- One common subsequence of the approximating matrices for the entire
finite chart/face catalogue, selected independently of target points.
Convergence of vectors in the moving ranges forces every limit into
one fixed range, with no rank inflation. -/
theorem finite_plane_limits {J:Type}[Fintype J](d:ℕ)(S:ℕ→J→Submodule ℝ (Space d))(r:J→ℕ)
    (rk:∀m j,finrank ℝ (S m j)≤r j):∃φ:ℕ→ℕ,StrictMono φ ∧∃T:J→Submodule ℝ (Space d),
      (∀j,finrank ℝ (T j)≤r j) ∧
      ∀(j:J)(ψ:ℕ→ℕ),Tendsto ψ atTop atTop→∀(x:ℕ→Space d)(v:Space d),
        (∀ᶠi in atTop,x i∈S (φ (ψ i)) j)→Tendsto x atTop (𝓝 v)→v∈T j:=by
  classical
  let H:=EuclideanSpace ℝ (Fin d)
  let e:H ≃L[ℝ] Space d:=PiLp.continuousLinearEquiv 2 ℝ (fun _:Fin d=>ℝ)
  let A (m:ℕ)(j:J):Submodule ℝ H:=(S m j).map e.symm.toLinearMap
  let Q (m:ℕ)(j:J):H→L[ℝ]H:=(A m j).starProjection
  have fit(m:ℕ):Q m∈closedBall (0:J→H→L[ℝ]H) 1:=by
    rw [mem_closedBall,dist_zero_right];apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    exact fun j=>(A m j).starProjection_norm_le
  obtain ⟨P,_,φ,mon,conv⟩:=(isCompact_closedBall (0:J→H→L[ℝ]H) 1).tendsto_subseq fit
  let T (j:J):=(P j).toLinearMap.range.map e.toLinearMap
  refine ⟨φ,mon,T,fun j=>?_,fun j ψ top x v mem lim=>?_⟩
  · change finrank ℝ ((P j).toLinearMap.range.map e.toLinearMap)≤_
    rw [LinearEquiv.finrank_map_eq e.toLinearEquiv]
    apply rank_limit_le (fun i=>Q (φ i) j) (tendsto_pi_nhds.mp conv j)
    intro i;change finrank ℝ (A (φ i) j).starProjection.range≤_
    rw [Submodule.range_starProjection]; dsimp only [A];rw [LinearEquiv.finrank_map_eq e.symm.toLinearEquiv];exact rk _ _
  · have pc:Tendsto (fun i=>Q (φ (ψ i)) j) atTop (𝓝 (P j)):=(tendsto_pi_nhds.mp conv j).comp top
    have vc:Tendsto (fun i=>e.symm (x i)) atTop (𝓝 (e.symm v)):=e.symm.continuous.continuousAt.tendsto.comp lim
    have ct:Continuous (fun u:(H→L[ℝ]H) × H=>u.1 u.2):=continuous_fst.clm_apply continuous_snd
    have applied:=ct.continuousAt.tendsto.comp (pc.prodMk_nhds vc)
    have eq: (fun i=>Q (φ (ψ i)) j (e.symm (x i)))=ᶠ[atTop] fun i=>e.symm (x i):=mem.mono fun i h=>
      (A _ j).starProjection_eq_self_iff.mpr ⟨x i,h,rfl⟩
    have fix:P j (e.symm v)=e.symm v:=tendsto_nhds_unique (applied.congr' eq) vc
    exact ⟨e.symm v,⟨e.symm v,fix⟩,e.apply_symm_apply v⟩
end EAC.ResultI.Phase15
end

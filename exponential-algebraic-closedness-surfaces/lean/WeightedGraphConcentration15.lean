module
public import WeightedCutMultiple15
public import WeightedThinVanishing15
public import WeightedAreaDomination15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Function ENNReal
namespace EAC.ResultI.Weighted15

/-- No concentration of the genuine projected Jacobian on any proper
algebraic cut of the *original graph*. The pieces, atlas, and rates at which
the neighborhood and smoothing widths shrink may all depend on the index. -/
theorem graph_cut_vanishing {n e:ℕ} (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (e+1))
    (p:Fin e→MvPolynomial (Fin n) ℂ) (f:MvPolynomial (Fin n) ℂ) (nf:∃x∈S,eval x f≠0)
    (B:Set (Vec n)) (compact:IsCompact B) {I:Type} [Countable I]
    (Ω s:ℕ→I→Set (Vec e)) (χ:ℕ→I→Vec e→Vec n)
    (os:∀m i,IsOpen (Ω m i)) (ms:∀m i,MeasurableSet (s m i)) (sub:∀m i,s m i⊆Ω m i)
    (sm:∀m i,ContDiffOn ℂ 1 (χ m i) (Ω m i)) (inj:∀m i,InjOn (χ m i) (s m i))
    (hits:∀m i,MapsTo (χ m i) (s m i) (S∩B))
    (sep:∀m,Pairwise (Disjoint on (fun i=>χ m i '' s m i)))
    (K:Finset (Fin e)) (R C:ℝ) (cp:0≤C) (ε δ:ℕ→ℝ) (ep:∀i,0<ε i)
    (e0:Tendsto ε atTop (𝓝 0)) (d0:Tendsto δ atTop (𝓝 0))
    (near:∀m i x,x∈s m i → ‖eval (χ m i x) f‖≤δ m)
    (inbox:∀m i,MapsTo (fun v j=>eval (χ m i v) (p j)) (s m i) (stripBox K R C (ε m))):
    Tendsto (fun m=>((ENNReal.ofReal (ε m))⁻¹)^K.card*
      (∑'i,∫⁻v in s m i,(detDensity (fun w j=>eval (χ m i w) (p j)) v)^2)) atTop (𝓝 0):=by
  obtain ⟨G,H,gn,eq⟩:=cut_multiple S pr up p f nf
  obtain ⟨C',bound⟩:=compact.exists_bound_of_continuousOn H.continuous_eval.continuousOn
  let c:=max 0 C'
  let T:=fun m=>stripBox K R C (ε m) ∩ {x|‖eval x G‖≤δ m*c}
  have tm (m):MeasurableSet (T m):=(stripBox_meas ..).inter ((isClosed_le G.continuous_eval.norm continuous_const).measurableSet)
  have images (m i):MapsTo (fun v j=>eval (χ m i v) (p j)) (s m i) (T m):=by
    intro x hx
    refine ⟨inbox m i hx,?_⟩
    change ‖eval _ G‖≤_
    rw [eq _ (hits m i hx).1,norm_mul]
    exact mul_le_mul (near m i x hx) ((bound _ (hits m i hx).2).trans (le_max_right _ _)) (norm_nonneg _) ((norm_nonneg _).trans (near m i x hx))
  obtain ⟨D,hd⟩:=projected_area_domination S pr up p
  have norm0:Tendsto (fun m=>((ENNReal.ofReal (ε m))⁻¹)^K.card*volume (T m)) atTop (𝓝 0):=
    thin_polynomial_vanishing K R C cp G gn ε _ ep e0 (by simpa using d0.mul_const c)
  have end0:=ENNReal.Tendsto.const_mul (a:=(D:ℝ≥0∞)) norm0 (Or.inr (by simp))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _ : ℕ=>(0:ℝ≥0∞)) tendsto_const_nhds (by simpa using end0) (fun _=>bot_le)
  intro m
  have bound':=hd (Ω m) (s m) (χ m) (os m) (ms m) (sub m) (sm m) (inj m)
    (fun i x hx=>(hits m i hx).1) (sep m) (T m) (tm m) (images m)
  calc
    _ ≤ ((ENNReal.ofReal (ε m))⁻¹)^K.card*(D*volume (T m)):=mul_le_mul' le_rfl bound'
    _ = _:=by ac_rfl
end EAC.ResultI.Weighted15
end

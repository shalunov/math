module
public import WeightedDiskBox15
public import WeightedCountableCauchy15
public import WeightedContractionEstimate15
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Function ENNReal
namespace EAC.ResultI.Weighted15

/-- Extend weak Stokes across a proper algebraic cut: a normal derivative of
its radial ε-cutoff inserts df.  One full bank containing df gains ε² in
square mass, while its companion has o(1) square mass. Thus the 1/ε cutoff
error tends to zero even through the singular locus, with no tubular-volume
or bounded-slope assumption at singularities. -/
theorem cutoff_jacobian_error {n e:ℕ} (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (e+1))
    (p q:Fin e→MvPolynomial (Fin n) ℂ) (j:Fin e) (nf:∃x∈S,eval x (p j)≠0)
    (B:Set (Vec n)) (compact:IsCompact B) {I:Type} [Countable I] (Ω s:ℕ→I→Set (Vec e)) (χ:ℕ→I→Vec e→Vec n)
    (os:∀m i,IsOpen (Ω m i)) (ms:∀m i,MeasurableSet (s m i)) (sub:∀m i,s m i⊆Ω m i)
    (sm:∀m i,ContDiffOn ℂ 1 (χ m i) (Ω m i)) (inj:∀m i,InjOn (χ m i) (s m i))
    (hits:∀m i,MapsTo (χ m i) (s m i) (S∩B))
    (sep:∀m,Pairwise (Disjoint on (fun i=>χ m i '' s m i)))
    (ε:ℕ→ℝ) (ep:∀m,0<ε m) (lim:Tendsto ε atTop (𝓝 0))
    (near:∀m i x,x∈s m i → ‖eval (χ m i x) (p j)‖≤ε m):
    let P:=fun m i v k=>eval (χ m i v) (p k)
    let Q:=fun m i v k=>eval (χ m i v) (q k)
    Tendsto (fun m=>(ENNReal.ofReal (ε m))⁻¹*
      (∑'i,∫⁻v in s m i,detDensity (P m i) v*detDensity (Q m i) v)) atTop (𝓝 0):=by
  intro P Q
  let p₀:Vec n→Vec e:=fun x k=>eval x (p k)
  let q₀:Vec n→Vec e:=fun x k=>eval x (q k)
  obtain ⟨R,pbd⟩:=compact.exists_bound_of_continuousOn (show Continuous p₀ from continuous_pi fun k=>(p k).continuous_eval).continuousOn
  obtain ⟨A,qbd⟩:=compact.exists_bound_of_continuousOn (show Continuous q₀ from continuous_pi fun k=>(q k).continuous_eval).continuousOn
  let μ:=fun m i=>(volume:Measure (Vec e)).restrict (s m i)
  let sq:=fun m=>∑'i,∫⁻v,detDensity (Q m i) v^2 ∂μ m i
  obtain ⟨D,hd⟩:=projected_area_domination S pr up p
  let k:ℝ≥0∞:=(D:ℝ≥0∞)*(((ENNReal.ofReal (2*R))^2)^(e-1)*4)
  have kn:k≠⊤:=by dsimp [k];finiteness
  have van:Tendsto sq atTop (𝓝 0):=by
    have h:=graph_cut_vanishing S pr up q (p j) nf B compact Ω s χ os ms sub sm inj hits sep
      ∅ A 0 le_rfl ε ε ep lim lim near (fun m i v hv=>in_fullBox (qbd _ (hits m i hv).2) _)
    simpa only [Finset.card_empty,pow_zero,one_mul] using h
  have sqp (m): (∑'i,∫⁻v,detDensity (P m i) v^2 ∂μ m i)≤k*(ENNReal.ofReal (ε m))^2:=by
    have h:=hd (Ω m) (s m) (χ m) (os m) (ms m) (sub m) (sm m) (inj m) (fun i x hx=>(hits m i hx).1)
      (sep m) (diskBox j R (ε m)) (diskBox_meas ..) (fun i x hx=>in_diskBox (pbd _ (hits m i hx).2) (near m i x hx))
    rw [diskBox_volume] at h
    simpa only [k,mul_assoc] using h
  have mb (f:Fin e→MvPolynomial (Fin n) ℂ) (m:ℕ) (i:I):
      AEMeasurable (detDensity (fun v l=>eval (χ m i v) (f l))) (μ m i):=
    detDensity_ae (os m i) (ms m i) (sub m i) (contDiffOn_pi.mpr fun l=>holomorphic_projection_smooth (sm m i) (f l))
  have zero:Tendsto (fun m=>k^(1/2:ℝ)*(sq m)^(1/2:ℝ)) atTop (𝓝 0):=by
    have h:=van.ennrpow_const (1/2:ℝ)
    rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h
    simpa only [mul_zero] using ENNReal.Tendsto.const_mul (a:=k^(1/2:ℝ)) h (Or.inr (ENNReal.rpow_ne_top_of_nonneg (by norm_num) kn))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _ : ℕ=>(0:ℝ≥0∞)) tendsto_const_nhds zero (fun _=>bot_le)
  intro m
  let a:=ENNReal.ofReal (ε m)
  have c:=countable_cauchy (μ m) (fun i=>detDensity (P m i)) (fun i=>detDensity (Q m i)) (mb p m) (mb q m)
  have sqid:(a^2)^(1/2:ℝ)=a:=by rw [←ENNReal.rpow_two,←ENNReal.rpow_mul];norm_num
  calc
    _ ≤ a⁻¹*(((k*a^2)^(1/2:ℝ))*(sq m)^(1/2:ℝ)):=by
      exact mul_le_mul' le_rfl (c.trans (mul_le_mul' (ENNReal.rpow_le_rpow (sqp m) (by norm_num)) le_rfl))
    _ = _:=by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),sqid]
      calc
        _ = (a⁻¹*a)*(k^(1/2:ℝ)*(sq m)^(1/2:ℝ)):=by ac_rfl
        _ = _:=by rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_ne_zero_iff.mpr (ep m)) ENNReal.ofReal_ne_top,one_mul]
end EAC.ResultI.Weighted15
end

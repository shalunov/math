module
public import WeightedCylinderLevi15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial
open scoped Classical ENNReal ComplexConjugate
namespace EAC.ResultI.Weighted15
variable {n e:ℕ}
/-- Total variation bound for an actual complex coefficient with a fixed
compact spatial support. No smoothness in the transverse parameter needed. -/
theorem cycleCoeff_sup_bound (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (e+1))
    (π:Vec n→Vec e) (p q:Fin e→Normal14.BP n) (K:Set (Vec n)) (hc:IsCompact K):
    ∃C:ℝ,0≤C ∧ ∀(h:Vec n→ℂ) (M:ℝ),0≤M→(∀x,‖h x‖≤M)→(∀x∉K,h x=0)→‖cycleCoeff S π p q h‖≤M*C:=by
  let T:=mask K (fun g v=>bankJac p g v*bankJac q g v)
  let N:=∫⁻u,frameTrace S π T u
  have nf:N≠⊤:=trace_pair_finite S pr up π K hc p q
  refine ⟨N.toReal,ENNReal.toReal_nonneg,?_⟩;intro h M mn bound off
  have bd (g:Vec e→Vec n) (v:Vec e):‖coeffForm h p q g v‖ₑ≤ENNReal.ofReal M*T g v:=by
    by_cases m:g v∈K
    · dsimp only [T,mask];rw [if_pos m]
      change _≤ENNReal.ofReal M*(ENNReal.ofReal ‖polyDet p g v‖*ENNReal.ofReal ‖polyDet q g v‖)
      rw [←ofReal_norm];simp only [coeffForm,norm_mul,Complex.norm_conj]
      rw [←ENNReal.ofReal_mul (norm_nonneg _),←ENNReal.ofReal_mul mn];apply ENNReal.ofReal_le_ofReal
      rw [←mul_assoc];gcongr;apply bound
    · simp [coeffForm,T,mask,m,off _ m]
  have dom (u):‖frameTrace S π (coeffForm h p q) u‖ₑ≤ENNReal.ofReal M*frameTrace S π T u:=by
    simpa using trace_enorm_sum (I:=Unit) S π (coeffForm h p q) (fun _=>T) (ENNReal.ofReal M) (fun g v _=>by simpa using bd g v) u
  have en:‖cycleCoeff S π p q h‖ₑ≤ENNReal.ofReal M*N:=calc
    _≤∫⁻u,‖frameTrace S π (coeffForm h p q) u‖ₑ:=enorm_integral_le_lintegral_enorm _
    _≤∫⁻u,ENNReal.ofReal M*frameTrace S π T u:=lintegral_mono dom
    _=_:=lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  simpa only [←ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _),ENNReal.toReal_mul,ENNReal.toReal_ofReal mn] using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top nf) en

theorem slice_continuous (S:Set (Vec n)) (pr:ClosedPrime S) (up:¬AtLeast S id (e+1))
    (π:Vec n→Vec e) (p q:Fin e→Normal14.BP n) (h:Vec (n+1)→ℂ) (hc:Continuous h) (hk:HasCompactSupport h):
    Continuous (fun t:ℂ=>cycleCoeff S π p q (h∘timePair t)):=by
  let K:=tailVec '' tsupport h
  have kc:IsCompact K:=hk.image (continuous_iff_continuousAt.mpr fun y=>(tail_analytic y).continuousAt)
  have off (t:ℂ) (x:Vec n) (xn:x∉K):h (timePair t x)=0:=image_eq_zero_of_notMem_tsupport (fun mem=>xn ⟨timePair t x,mem,rfl⟩)
  have cont (t:ℂ):Continuous (h∘timePair t):=hc.comp (continuous_iff_continuousAt.mpr fun _=>(timePair_analytic analyticAt_const analyticAt_id).continuousAt)
  have comp (t:ℂ):HasCompactSupport (h∘timePair t):=HasCompactSupport.of_support_subset_isCompact kc (fun x hx=>by_contra fun xn=>hx (off t x xn))
  obtain ⟨C,cn,bd⟩:=cycleCoeff_sup_bound S pr up π p q K kc
  apply continuous_iff_continuousAt.mpr;intro t
  rw [Metric.continuousAt_iff];intro ε ep
  have cp:0<C+1:=by linarith
  let η:=ε/(C+1)
  have epos:0<η:=div_pos ep cp
  obtain ⟨δ,dp,ud⟩:=Metric.uniformContinuous_iff.mp (hk.uniformContinuous_of_continuous hc) η epos
  refine ⟨δ,dp,fun {w} wt=>?_⟩
  change dist (cycleCoeff S π p q (h∘timePair w)) (cycleCoeff S π p q (h∘timePair t))<ε
  rw [dist_eq_norm,←cycleCoeff_sub S pr up π p q (h∘timePair w) (h∘timePair t) (cont w) (cont t) (comp w) (comp t)]
  refine (bd _ η epos.le (fun x=>?_) (fun x xn=>sub_eq_zero.mpr ((off w x xn).trans (off t x xn).symm))).trans_lt ?_
  · apply le_of_lt;rw [←dist_eq_norm];apply ud
    apply (dist_pi_lt_iff dp).mpr;intro i;refine Fin.cases wt (fun j=>?_) i;simpa using dp
  · have eq:η*(C+1)=ε:=div_mul_cancel₀ _ cp.ne';nlinarith
end EAC.ResultI.Weighted15
end

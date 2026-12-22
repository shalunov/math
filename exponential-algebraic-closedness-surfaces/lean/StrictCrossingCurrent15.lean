module
public import StrictFullCutoffIntegral15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Measure Matrix
namespace EAC.ResultI.StrictCone
variable {d n : ℕ}

/-- The logarithmic positive mass identity extends across every residue-free
normal crossing. Test support may meet the divisors, derivatives of the
test are ordinary real derivatives, and both sides are absolute integrals. -/
theorem crossing_weak_stokes (P : Matrix (Fin (d+1)) (Fin n) ℂ) (C : Rows n (d+1))
    (u : Fin n → Vec (d+1) → ℂ) (an : ∀ i, AnalyticAt ℂ (u i) 0) (nz : ∀ i, u i 0 ≠ 0)
    (zero : ∀ᶠ z in 𝓝 (0:Vec (d+1)), ∀ j, z j=0 →
      (∀ k, k ≠ j → z k ≠ 0) → normedVolume P C u z = 0) :
    ∃ U ∈ 𝓝 (0:Vec (d+1)), ∀ ψ : Vec (d+1) → ℂ,
    ContDiff ℝ 1 ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      Integrable (fun t => ψ t * ((‖invariantForm P (chartMonomial C u) t axis‖^2 : ℝ) : ℂ)) ∧
      Integrable (testedFlux ψ P (chartMonomial C u)) ∧
      (∫ t, ψ t * (‖invariantForm P (chartMonomial C u) t axis‖^2 : ℝ)) =
        - ∫ t, testedFlux ψ P (chartMonomial C u) t := by
  obtain ⟨V,hV,Vp,reg,l1⟩ := crossing_L1_neighborhood P C u an nz zero
  obtain ⟨S,hS,err⟩ := test_cut_flux_limit P C u an nz zero
  refine ⟨V ∩ S,inter_mem hV hS,?_⟩
  intro ψ smooth supp sub
  let g := chartMonomial C u
  let F (t : Vec (d+1)) : ℂ := (‖invariantForm P g t axis‖^2 : ℝ)
  let G (j : Fin (d+1)) := cofactorFlux P g axis j
  let a (j : Fin (d+1)) (t : Vec (d+1)) := dZ ψ t (axis j) * G j t
  have subV : tsupport ψ ⊆ V := fun _ hx => (sub hx).1
  have it := (l1 ψ smooth.continuous supp subV).1
  have cd (j : Fin (d+1)) := dZ_continuous smooth (axis j)
  have ds (j : Fin (d+1)) := tsupport_dZ_subset ψ (axis j)
  have dcs (j : Fin (d+1)) : HasCompactSupport (fun t => dZ ψ t (axis j)) :=
    supp.of_isClosed_subset (isClosed_tsupport _) (ds j)
  have ia (j) : Integrable (a j) :=
    (l1 _ (cd j) (dcs j) ((ds j).trans subV)).2 j
  have itest : Integrable (testedFlux ψ P g) := by
    have h := integrable_finsetSum (s:=Finset.univ) (fun j _ => (ia j).const_mul ((-1 : ℂ)^j.val))
    convert h using 1
    funext t; apply Finset.sum_congr rfl; intro j _
    exact mul_assoc .. 
  refine ⟨it,itest,?_⟩
  have testeq : ∫ t, testedFlux ψ P g t =
    ∑ j, (-1 : ℂ)^j.val * ∫ t, a j t := by
    have eq (t) : testedFlux ψ P g t = ∑ j, (-1 : ℂ)^j.val * a j t := by
      apply Finset.sum_congr rfl; intro j _
      exact mul_assoc ..
    simp_rw [eq,integral_finsetSum Finset.univ (fun j _ => (ia j).const_mul ((-1:ℂ)^j.val)),integral_const_mul]
  let lhs (e : ℝ) := ∫ t, wholeCut e t * (ψ t * F t)
  have L : Tendsto lhs (𝓝[>] 0) (𝓝 (∫ t, ψ t * F t)) := wholeCut_integral it
  let term (j : Fin (d+1)) (e : ℝ) := (∫ t, wholeCut e t * a j t) +
    (∫ t, (ψ t * dZ (wholeCut e) t (axis j)) * G j t)
  have LT (j) : Tendsto (term j) (𝓝[>] 0) (𝓝 (∫ t, a j t)) := by
    simpa [term] using (wholeCut_integral (ia j)).add (err ψ smooth.continuous supp (fun _ hx => (sub hx).2) j)
  have R : Tendsto (fun e => -∑ j, (-1 : ℂ)^j.val * term j e) (𝓝[>] 0)
      (𝓝 (-∑ j, (-1 : ℂ)^j.val * ∫ t, a j t)) :=
    (tendsto_finsetSum _ (fun j _ => (LT j).const_mul _)).neg
  have equal : lhs =ᶠ[𝓝[>] 0] (fun e => -∑ j, (-1 : ℂ)^j.val * term j e) := by
    filter_upwards [self_mem_nhdsWithin (s:=Ioi (0:ℝ))] with e ep
    let η (t : Vec (d+1)) := ψ t * wholeCut e t
    have ηsub : tsupport η ⊆ tsupport ψ := tsupport_mul_subset_left
    have ηtor : tsupport η ⊆ {t | Torus t} := tsupport_mul_subset_right.trans (tsupport_wholeCut_in_torus _ ep)
    have check := log_volume_weak_mass (μ:=volume) P g axis η (HasCompactSupport.mul_right supp)
      (smooth.mul (wholeCut_c1 e))
      (fun t ht i => (reg _ (subV (ηsub ht)) (ηtor ht) i).1)
      (fun t ht i => (reg _ (subV (ηsub ht)) (ηtor ht) i).2)
    have leq : lhs e = ∫ t, η t * F t := by
      apply integral_congr_ae; apply Eventually.of_forall; intro t; dsimp [η]; ring
    rw [leq,check]
    apply congrArg Neg.neg
    apply Finset.sum_congr rfl; intro j _
    apply congrArg (fun z : ℂ => (-1 : ℂ)^j.val * z)
    have h1 := (l1 (fun t => wholeCut e t * dZ ψ t (axis j))
      ((wholeCut_c1 e).continuous.mul (cd j)) (HasCompactSupport.mul_left (dcs j))
        (tsupport_mul_subset_right.trans ((ds j).trans subV))).2 j
    have i1 : Integrable (fun t => wholeCut e t * a j t) := by simpa [a,G,g,mul_assoc] using h1
    have i2 := (l1 (fun t => ψ t * dZ (wholeCut e) t (axis j))
      (smooth.continuous.mul (dZ_continuous (wholeCut_c1 e) _)) (HasCompactSupport.mul_right supp)
      (tsupport_mul_subset_left.trans subV)).2 j
    unfold term
    rw [← integral_add i1 i2]
    apply integral_congr_ae; apply Eventually.of_forall; intro t
    dsimp only
    rw [show dZ η t (axis j) = _ from dZ_mul _ (smooth.differentiable (by simp) t)
      ((wholeCut_c1 e).differentiable (by simp) t)]
    dsimp [a,G]; ring
  rw [testeq]
  exact tendsto_nhds_unique L (R.congr' equal.symm)

end EAC.ResultI.StrictCone
end

module
public import StrictFullDivisorMass16
@[expose] public section
noncomputable section
open Filter Metric Set Topology MeasureTheory MeromorphicOn Function
open scoped Classical ENNReal
namespace EAC.ResultI.Weighted15.Divisor16
open EACJensen16
theorem full_targets {g:ℕ}(F G:PhysPlane→ℂ)(γ:Fin g→ℂ→PhysPlane)(τ:Fin g→PhysPlane→ℂ)(r:Fin g→ℝ)(N:ℕ)
    (many:∀i,(N:ℤ)≤∑ᶠs,divisor (G∘γ i) (closedBall 0 (r i)) s)
    (test:∀i,AnalyticOnNhd ℂ (G∘γ i) (closedBall 0 (r i)))
    (qual:Fin g→PhysPlane→Prop)
    (chart:∀i s,s∈(divisor (G∘γ i) (closedBall 0 (r i))).support→
      let p:=γ i s;τ i p=s ∧qual i p ∧ F p=0 ∧AnalyticAt ℂ F p ∧
      AnalyticAt ℂ (τ i) p ∧AnalyticAt ℂ (γ i) s ∧∀ᶠu in 𝓝 p,F u=0→γ i (τ i u)=u):
    ∃l:ℕ,∃y:Fin l→PhysPlane,Function.Injective y ∧(∀j,∃i s,s∈(divisor (G∘γ i) (closedBall 0 (r i))).support ∧γ i s=y j) ∧
      ∃inc:Fin g→Fin l→Bool,(∀i,joint_count N (fullMass F G ∘ y) (inc i)) ∧∀i j,inc i j=true→qual i (y j):=by
  apply canonical_target_bank _ _ _ many γ τ _ qual
  intro i s hs;obtain ⟨free,ok,hit,fa,ta,ga,gr⟩:=chart i s hs
  have ga':AnalyticAt ℂ (γ i) (τ i (γ i s)):=by rw [free];exact ga
  have nz:=active_graph ga' ta gr
  have nrm:=full_point_normalization fa hit nz
  refine ⟨free,ok,?_⟩;rw [fullMass,dif_pos nrm]
  exact nrm.some.toPointNormalization.divisor_le_mass (γ i) (τ i) ta gr G s ((divisor (G∘γ i) _).supportWithinDomain hs) free (test i)

theorem full_finite_targets_le {l:ℕ}(F G:PhysPlane→ℂ)(U:Set PhysPlane)(y:Fin l→PhysPlane)
    (inj:Injective y)(inside:∀i,y i∈U):(∑j,(fullMass F G (y j):ℝ≥0∞))≤fullRegionMass F G U:=by
  classical
  let k(j):U:=⟨y j,inside j⟩
  have ki:Injective k:=fun a b eq=>inj (congrArg Subtype.val eq)
  let w(p:U):ℝ≥0∞:=fullMass F G p.val
  change ∑j,w (k j)≤∑'p:U,w p
  rw [←Finset.sum_image ki.injOn];exact ENNReal.sum_le_tsum _
theorem charge_to_full_total {g:ℕ}(F G:PhysPlane→ℂ)(γ:Fin g→ℂ→PhysPlane)(τ:Fin g→PhysPlane→ℂ)
    (r:Fin g→ℝ)(N B:ℕ)(m:Fin g→ℕ)(U:Set PhysPlane)
    (many:∀i,(N:ℤ)≤∑ᶠs,divisor (G∘γ i) (closedBall 0 (r i)) s)
    (test:∀i,AnalyticOnNhd ℂ (G∘γ i) (closedBall 0 (r i)))
    (qual:Fin g→PhysPlane→Prop)
    (chart:∀i s,s∈(divisor (G∘γ i) (closedBall 0 (r i))).support→
      let p:=γ i s;τ i p=s ∧ p∈U ∧qual i p ∧ F p=0 ∧AnalyticAt ℂ F p ∧
      AnalyticAt ℂ (τ i) p ∧AnalyticAt ℂ (γ i) s ∧∀ᶠu in 𝓝 p,F u=0→γ i (τ i u)=u)
    (cap:∀p∈U,∀a:Fin g→Bool,(∀i,a i=true→qual i p)→(∑i,if a i then m i else 0)≤B):
    (N:ℝ≥0∞)*(∑j,(m j:ℝ≥0∞))≤(B:ℝ≥0∞)*fullRegionMass F G U:=by
  classical
  obtain ⟨l,y,inj,atRoot,inc,many,good⟩:=full_targets F G γ τ r N many test (fun i p=>p∈U ∧qual i p) (fun i s h=>by simpa only [and_assoc] using chart i s h)
  have inside(j):y j∈U:=by obtain ⟨i,s,sh,e⟩:=atRoot j;rw [←e];exact (chart i s sh).2.1
  let w(j):=fullMass F G (y j)
  have bound:=charge_incidence (fun i j=>inc i j=true) m w N B many
    (fun j=>cap (y j) (inside j) (fun i=>inc i j) (fun i hit=>(good i j hit).2))
  calc (N:ℝ≥0∞)*∑j,(m j:ℝ≥0∞)≤(B:ℝ≥0∞)*∑j,(w j:ℝ≥0∞):=by exact_mod_cast bound
       _≤_:=mul_le_mul_right (full_finite_targets_le F G U y inj inside) _

theorem fullRegionMass_le_tested (F G:PhysPlane→ℂ)(S:Set PhysPlane)(χ:PhysPlane→ℝ≥0∞)
    (one:∀p∈S,1≤χ p):fullRegionMass F G S≤fullTestedMass F G χ:=by
  classical
  unfold fullRegionMass fullTestedMass
  calc
    _≤∑'p:S,χ p.val*(fullMass F G p.val:ℝ≥0∞):=by
      apply ENNReal.tsum_le_tsum;intro p
      exact le_mul_of_one_le_left zero_le (one p.val p.property)
    _≤_:=ENNReal.tsum_comp_le_tsum_of_injective (Subtype.val_injective (p:=fun x=>x∈S)) (fun x=>χ x*(fullMass F G x:ℝ≥0∞))
theorem full_integrated_cutoff {I:Type}[MeasurableSpace I](μ:Measure I)(F G:I→PhysPlane→ℂ)
    (S:I→Set PhysPlane)(χ:I→PhysPlane→ℝ≥0∞)(one:∀ᵐi ∂μ,∀p∈S i,1≤χ i p):
    (∫⁻ i,fullRegionMass (F i) (G i) (S i) ∂μ)≤∫⁻ i,fullTestedMass (F i) (G i) (χ i) ∂μ:=
  lintegral_mono_ae (one.mono fun i hi=>fullRegionMass_le_tested _ _ _ _ hi)

end EAC.ResultI.Weighted15.Divisor16
end

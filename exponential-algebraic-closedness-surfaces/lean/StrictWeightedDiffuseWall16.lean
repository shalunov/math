module
public import StrictWeightedGoodSupport16
public import OrdinaryIntegratedGram16
public import WeightedExactZeroWall15
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory CompactlySupportedContinuousMap MvPolynomial
open scoped Classical ENNReal CompactlySupported
namespace EAC.ResultI.Weighted15.Fan
open StrictCone.Newton16
variable {n:ℕ} {I J:Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem diffuse_surface_wall {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (P:Fin 2→Normal14.BP n) (dom:Dominant S (fun x i=>eval x (P i)))
    (A:I→Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ):
    ∃ν:Measure (Vec n),IsFiniteMeasureOnCompacts ν ∧
      (∀h:Vec n→ℂ,Smooth h→HasCompactSupport h→
        (16:ℂ)*wallCurrent S (fun x i=>eval x (P i)) emptyRows emptyRows h A B=∫x,h x ∂ν) ∧
      ∀f:Normal14.BP n,(∃x∈S,eval x f≠0)→ν {x|eval x f=0}=0:=by
  let π (x:Vec n) i:=eval x (P i)
  obtain ⟨⟨bank⟩,cl,_⟩:=cylinder_cycle_data pr up P dom
  let U:=Ultrafilter.of (atTop:Filter ℕ)
  have late:(U:Filter ℕ)≤atTop:=Ultrafilter.of_le ..
  let μ (k:ℕ):=bank.graphMeasure (chartMixed A B (width k) (width k))
  obtain ⟨ν,_,fin,vague,cut⟩:=mixed_diffuse_cluster pr up π bank A B U late width width_pos width_lim
  letI:=fin
  letI (t:ℕ):IsFiniteMeasureOnCompacts (μ t):=⟨fun {K} kc=>by
    obtain ⟨M,mf,bd⟩:=mixed_mass_finite S pr up A B K kc
    rw [show μ t=bank.graphMeasure _ from rfl,bank.graphMeasure_apply _ K kc.isClosed.measurableSet]
    exact (bd π bank _ _ (width_pos t) (width_pos t)).trans_lt mf.lt_top⟩
  refine ⟨ν,fin,?_,cut⟩;intro h hs hk
  let hr:C_c(Vec n,ℝ):=⟨⟨fun x=>(h x).re,Complex.continuous_re.comp hs.continuous⟩,hk.comp_left Complex.zero_re⟩
  let hi:C_c(Vec n,ℝ):=⟨⟨fun x=>(h x).im,Complex.continuous_im.comp hs.continuous⟩,hk.comp_left Complex.zero_im⟩
  have expand (η:Measure (Vec n)) [IsFiniteMeasureOnCompacts η]:
      Complex.ofReal (∫x,hr x ∂η)+Complex.ofReal (∫x,hi x ∂η)*Complex.I=∫x,h x ∂η:=by
    have i:=hs.continuous.integrable_of_hasCompactSupport (μ:=η) hk
    change Complex.ofReal (∫x,(h x).re ∂η)+Complex.ofReal (∫x,(h x).im ∂η)*Complex.I=_
    rw [show (∫x,(h x).re ∂η)=(∫x,h x ∂η).re from integral_re i,show (∫x,(h x).im ∂η)=(∫x,h x ∂η).im from integral_im i,Complex.re_add_im]
  have vr:=Complex.continuous_ofReal.continuousAt.tendsto.comp (vague hr)
  have vi:=Complex.continuous_ofReal.continuousAt.tendsto.comp (vague hi)
  have cv:Tendsto (fun k=>∫x,h x ∂μ k) U (𝓝 (∫x,h x ∂ν)):=by
    have e:=vr.add (vi.mul_const Complex.I)
    change Tendsto (fun k=>Complex.ofReal (∫x,hr x ∂μ k)+Complex.ofReal (∫x,hi x ∂μ k)*Complex.I) U _ at e
    simp_rw [expand] at e;exact e
  have term k:(16:ℂ)*leviAction S π emptyRows emptyRows h (wall A (width k)) (wall B (width k))=∫x,h x ∂μ k:=by
    rw [surface_trace S pr up π h hs.continuous hk A B (width_pos k) (width_pos k)]
    have g:=gram_frame_complex bank _ (chartMixed_local A B (width k) (width k))
      (fun Z=>chartMixed_bank_meas Z A B (width_pos k) (width_pos k)) (fun _ _=>ENNReal.ofReal_ne_top)
      h hs.continuous (hs.continuous.integrable_of_hasCompactSupport (μ:=μ k) hk)
    simpa only [weightedFrame,Algebra.algebraMap_eq_smul_one,Complex.real_smul, mul_one] using g.2
  apply tendsto_nhds_unique (((wall_current_limit S pr up π cl emptyRows emptyRows h hs hk A B width width width_pos width_pos width_lim width_lim).mono_left late).const_mul (16:ℂ))
  exact cv.congr (fun k=>(term k).symm)
end EAC.ResultI.Weighted15.Fan
end

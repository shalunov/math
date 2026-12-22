module
public import WeightedBinaryWidth15
public import WeightedFrozenWidth15
public import WeightedVagueCut15
public import Mathlib.MeasureTheory.Measure.Support
@[expose] public section
noncomputable section
open Set Filter Topology MeasureTheory MvPolynomial Measure
open scoped Classical ENNReal CompactlySupported
namespace EAC.ResultI.Weighted15.Fan
variable {n:ℕ} {J:Type*} [Fintype J] [Nonempty J]

theorem frozen_binary_tube {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    (L:Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ) {q:ℝ} (qp:0<q) (K:Set (Vec n)) (kc:IsCompact K):
    ∃C:ℝ≥0∞,C≠⊤ ∧ ∀(π:Vec n→Vec 2) (bank:TraceBank S π) (h δ:ℝ) (_:0<h) (_:0<δ),
       bank.graphMeasure (chartMixed (binary L) B q δ) (K∩{x | |(L x).im|≤h})≤C*ENNReal.ofReal h:=by
  obtain ⟨M,mf,bd⟩:=mixed_mass_finite S pr up (binary L) B K kc
  let a:=scoreFactor (Fin 2) q
  have an:0≤a:=(scoreFactor_pos _ qp).le
  refine ⟨ENNReal.ofReal a*M,ENNReal.mul_ne_top ENNReal.ofReal_ne_top mf,?_⟩
  intro π bank h δ hp dp
  let Z:=K∩{x | |(L x).im|≤h}
  have zm:MeasurableSet Z:=kc.measurableSet.inter (isClosed_le ((Complex.continuous_im.comp L.continuous).abs) continuous_const).measurableSet
  let c:=ENNReal.ofReal (a*h)
  have cfin:c≠⊤:=ENNReal.ofReal_ne_top
  rw [show bank.graphMeasure (chartMixed (binary L) B q δ) Z=_ from bank.graphMeasure_apply _ Z zm]
  calc
    _≤∑'k:bank.Index,c*∫⁻v in bank.piece K k,chartMixed (binary L) B h δ (bank.g k.1 k.2) v:=by
      apply ENNReal.tsum_le_tsum;intro k;rw [←lintegral_const_mul' c _ cfin]
      refine le_trans ?_ (lintegral_mono_set (f:=fun v=>c*chartMixed (binary L) B h δ (bank.g k.1 k.2) v)
        (show bank.piece Z k⊆bank.piece K k from fun _ hw=>⟨hw.1,hw.2.1⟩))
      apply setLIntegral_mono' (bank.piece_meas zm k);intro v hv
      exact chartMixed_compare qp hp dp (binary L) B _ v (binary_near L _ hp.le hv.2.2)
    _≤c*M:=by rw [ENNReal.tsum_mul_left];exact mul_le_mul_right (bd π bank h δ hp dp) _
    _=_:=by dsimp [c];rw [ENNReal.ofReal_mul an];ac_rfl

/-- A single actual frozen-width limit simultaneously retains positive old
mass and has a support point off the moving hyperplane. Only the nonzero
original two-wall test is assumed. -/
theorem frozen_off_wall_point {S:Set (Vec n)} (pr:ClosedPrime S) (up:¬AtLeast S id 3)
    {π:Vec n→Vec 2} (cl:CycleClosed S π) (bank:TraceBank S π) {f:Vec n→ℂ}
    (fs:Smooth f) (fk:HasCompactSupport f) (L:Vec n→L[ℂ]ℂ) (B:J→Vec n→L[ℂ]ℂ)
    (hn:wallCurrent S π emptyRows emptyRows f (binary L) B≠0) (U:Ultrafilter ℕ) (late:(U:Filter ℕ)≤atTop):
    ∃q:ℝ,0<q ∧ ∃ν:Measure (Vec n),ν.Regular ∧ IsFiniteMeasureOnCompacts ν ∧
      (∀g:C_c(Vec n,ℝ),Tendsto (fun i=>∫x,g x ∂bank.graphMeasure (chartMixed (binary L) B q (width i))) U (𝓝 (∫x,g x ∂ν))) ∧
      (0<∫x,‖f x‖ ∂ν) ∧ ν {x|(L x).im=0}=0 ∧ ∃x∈ν.support,(L x).im≠0:=by
  obtain ⟨q,qp,ν,reg,fin,lim,pos⟩:=frozen_measure pr up cl bank fs fk (binary L) B hn U late
  let μ:=fun i=>bank.graphMeasure (chartMixed (binary L) B q (width i))
  letI :IsFiniteMeasureOnCompacts ν:=fin
  letI (i:ℕ):IsFiniteMeasureOnCompacts (μ i):=⟨fun {K} kc=>by
    obtain ⟨M,mf,b⟩:=mixed_mass_finite S pr up (binary L) B K kc
    rw [show μ i K=_ from bank.graphMeasure_apply _ K kc.measurableSet]
    exact (b π bank _ _ qp (width_pos i)).trans_lt mf.lt_top⟩
  let Z:= {x:Vec n|(L x).im=0}
  have zc:IsClosed Z:=isClosed_eq (Complex.continuous_im.comp L.continuous) continuous_const
  have van:ν Z=0:=by
    let K:=fun j:ℕ=>Z∩Metric.closedBall 0 (j:ℝ)
    have cover:Z=⋃j,K j:=by
      ext x;constructor
      · intro xz;obtain ⟨j,hj⟩:=exists_nat_ge ‖x‖;exact mem_iUnion.mpr ⟨j,xz,by simpa using hj⟩
      · intro hx;obtain ⟨j,hj⟩:=mem_iUnion.mp hx;exact hj.1
    rw [cover];apply measure_iUnion_null;intro j
    apply vague_zero_compact U late μ ν lim (fun x=>|(L x).im|) (Complex.continuous_im.comp L.continuous).abs _ (K j) ((isCompact_closedBall _ _).inter_left zc)
    · intro x hx;simp [show (L x).im=0 from hx.1]
    · intro T tc m _
      obtain ⟨C,ct,b⟩:=frozen_binary_tube pr up L B qp T tc
      have zz:Tendsto (fun k:ℕ=>ENNReal.ofReal (width k)) atTop (𝓝 0):=by simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp width_lim
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun _:ℕ=>(0:ℝ≥0∞)) tendsto_const_nhds
        (by simpa [width] using ENNReal.Tendsto.const_mul (a:=C) zz (Or.inr ct)) (fun _=>bot_le) (fun k=>b π bank _ _ (width_pos k) (width_pos (m k)))
  refine ⟨q,qp,ν,reg,fin,lim,pos,van,?_⟩
  letI :NeZero ν:=⟨fun eq=>by simp [eq] at pos⟩
  have zm:∀ᵐx ∂ν,x∉Z:=by simpa [ae_iff] using van
  have sp:∀ᵐx ∂ν,x∈ν.support:=by rw [ae_iff];exact ν.measure_compl_support
  exact (sp.and zm).exists

end EAC.ResultI.Weighted15.Fan
end

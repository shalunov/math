module
public import SKClonePrimalMarkedGroupReturns
public import SKClonePrimalMarkedReflectedRadius
public import SKRPositive

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Micro WardSpectral
open scoped NNReal ENNReal Classical BigOperators RealInnerProductSpace
namespace SK

set_option maxHeartbeats 1900000

variable {Γ β : ℝ} {hg : 0≤Γ} {hb : 0<β} {K : Kern}
variable {N : ℕ→ℕ} {i : ∀ k,Fin (N k)} {ρ : ProbabilityMeasure CloneRetained}

theorem clone_primal_marked_support_closed
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    {S : Set CloneRetained} (hS : IsClosed S)
    (h : ∀ k (p : ℕ→History (N k)), cloneRetainedActual β (i k) p∈S)
    {x : CloneRetained} (hx : x∈(ρ : Measure CloneRetained).support) :
    x∈S := by
  have hm (k : ℕ) : (cloneRetainedLaw hg hb 0 K (i k) : Measure CloneRetained) S=1 := by
    change (((cloneOriginalInfiniteKernel hg hb 0 K) ∘ₘ disorder (N k)).map
      (cloneRetainedActual β (i k))) S=1
    have e : cloneRetainedActual β (i k) ⁻¹' S=Set.univ := Set.eq_univ_of_forall (h k)
    rw [Measure.map_apply (clone_retained_actual_meas β (i k)) hS.measurableSet,e,measure_univ]
  have he := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hρ hS
  simp_rw [hm] at he
  rw [limsup_const] at he
  have hv : (ρ : Measure CloneRetained) S=1 := le_antisymm prob_le_one he
  by_contra hn
  have z := (Measure.mem_support_iff_forall x).mp hx Sᶜ (hS.isOpen_compl.mem_nhds hn)
  rw [measure_compl hS.measurableSet (measure_ne_top _ _),measure_univ,hv,tsub_self] at z
  exact (lt_irrefl 0) z

theorem clone_primal_marked_support_rank_gram
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    {x : CloneRetained} (hx : x∈(ρ : Measure CloneRetained).support)
    (a b : ℕ) (u : ClockVector) :
    2*|inner ℝ (clockRank u u) (x.1 (a,b))|≤
      inner ℝ (clockRank u u) (x.1 (a,a))+inner ℝ (clockRank u u) (x.1 (b,b)) := by
  let V : ℕ×ℕ→CloneRetained→ℝ := fun j x=>inner ℝ (clockRank u u) (x.1 j)
  have vc (j : ℕ×ℕ) : Continuous (V j) :=
    continuous_const.inner ((continuous_apply _).comp continuous_fst)
  exact clone_primal_marked_support_closed hρ
    (isClosed_le (continuous_const.mul (vc (a,b)).abs) ((vc (a,a)).add (vc (b,b))))
    (fun _ p=>rank_gram β (p a) (p b) u) hx

theorem clone_primal_marked_support_diag_symmetric
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    {x : CloneRetained} (hx : x∈(ρ : Measure CloneRetained).support)
    (a : ℕ) (u v : ClockVector) :
    inner ℝ (clockRank u v) (x.1 (a,a))=inner ℝ (clockRank v u) (x.1 (a,a)) := by
  have c (s t : ClockVector) : Continuous (fun x : CloneRetained=>inner ℝ (clockRank s t) (x.1 (a,a))) :=
    continuous_const.inner ((continuous_apply _).comp continuous_fst)
  refine clone_primal_marked_support_closed hρ (isClosed_eq (c u v) (c v u)) ?_ hx
  intro k p
  change inner ℝ (clockRank u v) (Qblock β (p a))=inner ℝ (clockRank v u) (Qblock β (p a))
  rw [rank_block,rank_block]
  congr 1
  exact Finset.sum_congr rfl (fun _ _=>mul_comm _ _)

theorem clone_primal_marked_residual_of_group
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    {x : CloneRetained} (hx : x∈(ρ : Measure CloneRetained).support)
    (j : ℕ) {r : ℕ→(Fin 2 ↪ ℕ)}
    (hr : Tendsto (fun n=>panelRead (r n) x.1) atTop (𝓝 (physicalSplit hb x j 2))) :
    positiveClock (x.1 (j,j)-cloneActualDualRadius hb x j • probeMark hb 0) := by
  refine ⟨fun u v=>?_,fun u=>?_⟩
  · rw [inner_sub_right,inner_sub_right,clone_primal_marked_support_diag_symmetric hρ hx j u v]
    congr 1
    rw [real_inner_smul_right,real_inner_smul_right,static_projector,static_projector,mul_comm (∫ t,u t ∂clock)]
  · have c : Continuous (fun y : PinPanel 2 => inner ℝ (clockRank u u) (y (0,1))) :=
      continuous_const.inner (continuous_apply _)
    have c₀ : Continuous (fun y : PinPanel 2 => inner ℝ (clockRank u u) (y (0,0))) :=
      continuous_const.inner (continuous_apply _)
    have c₁ : Continuous (fun y : PinPanel 2 => inner ℝ (clockRank u u) (y (1,1))) :=
      continuous_const.inner (continuous_apply _)
    have e := le_of_tendsto_of_tendsto'
      ((continuous_const (y:=(2:ℝ)).mul c.abs).continuousAt.tendsto.comp hr)
      ((c₀.add c₁).continuousAt.tendsto.comp hr)
      (fun n=>clone_primal_marked_support_rank_gram hρ hx (r n 0) (r n 1) u)
    change 2*|inner ℝ (clockRank u u) (physicalSplit hb x j 2 (0,1))|≤
      inner ℝ (clockRank u u) (physicalSplit hb x j 2 (0,0))+
      inner ℝ (clockRank u u) (physicalSplit hb x j 2 (1,1)) at e
    simp only [physicalSplit,splitPanel,zero_ne_one,↓reduceIte] at e
    rw [inner_sub_right]
    linarith [le_abs_self (inner ℝ (clockRank u u) (cloneActualDualRadius hb x j • probeMark hb 0))]

theorem clone_primal_marked_dual_regular
    (hRP : R102MarkedFiniteHalfReflection Γ β 0 K) (hN : Tendsto N atTop atTop)
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    (H : CloneRetained→ℕ→ℝ→ℝ)
    (hClock : ∀ᵐ x ∂ρ.toMeasure,R102MarkedRetainedClock hb x (H x)) :
    ∀ᵐ x ∂ρ.toMeasure,∀ j,dualRegular hb x j := by
  filter_upwards [r102_actual_marked_retained_scalar_symmetry hg hb N i hρ,
    clone_primal_marked_reflected_dual_radius_lower hg hb hRP N hN i hρ H hClock] with x hs f
  intro j
  refine ⟨hs,H x j (β/2),fun y hy=>?_⟩
  obtain ⟨m,r,hr,v,rfl⟩ := hy
  have hU : β/4∈Icc (0:ℝ) (β/2) := ⟨by positivity,by linarith [hb.le]⟩
  have e := f j 1 m r hr (fun _=>β/4) (fun _=>1) v (fun _=>hU)
  simpa [reflectPanelQuad,show β/4+β/4=β/2 by ring] using e

theorem clone_primal_marked_hits_converge {x : CloneRetained}
    (hStatic : ∀ a b, a≠b → x.1 (a,b)=cloneStaticProjection hb (x.1 (a,b)))
    (j : ℕ) (h : dualRegular hb x j) (r : markedNeighbors hb x j) (d : ℕ) :
    Tendsto (fun n=>panelRead (hitScan hb j d n x.1) x.1) atTop (𝓝 (physicalSplit hb x j d)) := by
  apply tendsto_pi_nhds.mpr
  rintro ⟨a,b⟩
  change Tendsto _ _ (𝓝 (if a=b then x.1 (j,j) else _))
  split
  next k =>
    subst b
    exact pin_close fun n=>((hit_near h r d n).1 a).2.1
  next k =>
    let u := fun n=>hitScan hb j d n x.1
    have z : Tendsto (fun n=>cloneRetainedScalar hb x (u n a) (u n b)) atTop
        (𝓝 (cloneActualDualRadius hb x j)) :=
      pin_close fun n=>(hit_near h r d n).2 a b k
    apply (z.smul (tendsto_const_nhds (x:=probeMark hb 0))).congr
    exact fun n=>(hStatic _ _ ((u n).injective.ne k)).symm

/-- Genuine original fixed-mark recurrence supplies the approaching
groups and both residual bounds on the same marked retained sample;
the only model inputs are the existing actual folded clock and RP. -/
theorem clone_primal_marked_group_geometry
    (hRP : R102MarkedFiniteHalfReflection Γ β 0 K) (hN : Tendsto N atTop atTop)
    (hρ : Tendsto (fun k=>cloneRetainedLaw hg hb 0 K (i k)) atTop (𝓝 ρ))
    (H : CloneRetained→ℕ→ℝ→ℝ)
    (hClock : ∀ᵐ x ∂ρ.toMeasure,R102MarkedRetainedClock hb x (H x)) :
    ∀ᵐ x ∂ρ.toMeasure,∀ j,
      let s := cloneActualDualRadius hb x j
      s∈Icc (0:ℝ) 1 ∧ s≤H x j (β/2) ∧
      positiveClock (x.1 (j,j)-s • probeMark hb 0) ∧
      HankelPositive β (fun t=>H x j t-s) ∧
      ∀ d,Tendsto (fun n=>panelRead (hitScan hb j d n x.1) x.1) atTop (𝓝 (physicalSplit hb x j d)) := by
  have hR := clone_primal_marked_dual_regular hRP hN hρ H hClock
  filter_upwards [hR,clone_primal_marked_marked_neighbors hρ hR,Measure.support_mem_ae (μ:=ρ.toMeasure),
    clone_primal_marked_reflected_dual_radius_residual hg hb hRP N hN i hρ H hClock,hClock] with x reg n hx d c
  intro j s
  obtain ⟨hs,hm,hp⟩ := d j
  have t : ∀ d,Tendsto (fun n=>panelRead (hitScan hb j d n x.1) x.1) atTop
      (𝓝 (physicalSplit hb x j d)) := clone_primal_marked_hits_converge c.offdiagonal j (reg j) (n j)
  exact ⟨⟨hs,hm.trans (abs_le.mp (c.bound j (β/2) ⟨by positivity,by linarith [hb.le]⟩)).2⟩,hm,
    clone_primal_marked_residual_of_group hρ hx j (t 2),hp,t⟩

end SK
end
end
#print axioms SK.clone_primal_marked_support_rank_gram
#print axioms SK.clone_primal_marked_residual_of_group
#print axioms SK.clone_primal_marked_group_geometry

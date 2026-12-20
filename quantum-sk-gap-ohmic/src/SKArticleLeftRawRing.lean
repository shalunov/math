module
public import SKR102RingPeriodicEndpoint
public import SKCurrentMonotonicity
public import SKCurrentSpinReversal

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal
namespace SK
open RandomCurrent

/-- Raw pair monotonicity, not a connected comparison. For a positive
field add the actual ghost fields in an otherwise unchanged labeled
ferromagnetic graph. For a negative field, flip every spin; this
retains the raw pair observable. -/
theorem article_left_finite_raw_field_lower {V E : Type*}
    [Fintype V] [Fintype E] [DecidableEq V] [DecidableEq E]
    (s t : E→V) {J : E→ℝ} (hJ : ∀ e,0≤J e) (h : V→ℝ)
    (hh : (∀ i,0≤h i) ∨ (∀ i,h i≤0)) (x y : V) :
    weightedBiasAvg s t J 0 (fun σ=>sign (σ x)*sign (σ y)) ≤
      weightedBiasAvg s t J h (fun σ=>sign (σ x)*sign (σ y)) := by
  have hf (a : V→ℝ) (ha : ∀ i,0≤a i) :
      weightedBiasAvg s t J 0 (fun σ=>sign (σ x)*sign (σ y)) ≤
        weightedBiasAvg s t J a (fun σ=>sign (σ x)*sign (σ y)) := by
    rw [biased_bond_eq_ghost_current s t hJ (fun _=>by simp),
      biased_bond_eq_ghost_current s t hJ ha]
    apply currentMoment_mono (ghostL s) (ghostR t)
    · rintro (e|i)
      · exact hJ e
      · exact le_rfl
    · rintro (e|i)
      · exact le_rfl
      · exact ha i
  rcases hh with hp|hn
  · exact hf h hp
  · have ha (i : V) : 0≤(-h) i := neg_nonneg.mpr (hn i)
    have hr := hf (-h) ha
    rw [weightedBiasAvg_flip] at hr
    simpa only [flipSpins,Equiv.coe_fn_mk,RandomCurrent.sign_flip,neg_mul_neg] using hr

def r102ArticleRawMesh (Γ β h : ℝ) (K : Kern) (k : ℕ) (y : ℝ×ℝ) : ℝ :=
  expoE (freeLoops 1 Γ β) (r102MeshTilt β h K k) (fun p=>r102MeshDyad β k p y)

def r102ArticleRawRing (Γ β h : ℝ) (K : Kern) (y : ℝ×ℝ) : ℝ :=
  expoE (freeLoops 1 Γ β) (r102RingTilt β h K) (fun p=>crossQ β p p y)

theorem article_left_raw_zero (Γ β : ℝ) (K : Kern) (y : ℝ×ℝ) :
    r102ArticleRawRing Γ β 0 K y=r102RingCov Γ β K y := by
  have e : r102RingTilt β 0 K=localMark (n:=1) β K := by
    funext p
    simp [r102RingTilt,r102RingBias]
  simp only [r102ArticleRawRing,r102RingCov,e]

theorem article_left_raw_mesh_limit {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (h : ℝ) (K : Kern) {y : ℝ×ℝ}
    (h1 : y.1∈Icc (0:ℝ) 1) (h2 : y.2∈Icc (0:ℝ) 1) :
    Tendsto (fun k=>r102ArticleRawMesh Γ β h K k y) atTop (𝓝 (r102ArticleRawRing Γ β h K y)) := by
  have := free_prob hΓ hβ 1
  exact r102_normalized_expo_limit (μ:=freeLoops 1 Γ β)
    (r102_mesh_tilt_meas β h K)
    (fun k => Measurable.of_uncurry_right (f:=r102MeshDyad (n:=1) β k) (y:=y)
      (r102_mesh_dyad_joint β k))
    (r102_mesh_tilt_cap β h K)
    (fun k p => r102_mesh_dyad_cap β k p y)
    (r102_ring_tilt_tame β h K) (r102_mesh_tilt_limit hβ.le h K)
    (fun p => tendsto_const_nhds.congr' ((r102_mesh_dyad_eventually hβ.le p h1 h2).mono
      fun _ he => he.symm))

theorem article_left_actual_raw_mesh_lower {Γ β : ℝ} (hΓ : 0<Γ) (hβ : 0<β)
    (h : ℝ) {K : Kern} (hK : ∀ᵐ v ∂clock2,0≤K v)
    {x z : ℝ} (hx : x∈Ioc (0:ℝ) 1) (hz : z∈Ioc (0:ℝ) 1) (k : ℕ) :
    r102ArticleRawMesh Γ β 0 K k (x,z)≤r102ArticleRawMesh Γ β h K k (x,z) := by
  obtain ⟨i,hi⟩ := r102_grid_cell_exists k hx
  obtain ⟨j,hj⟩ := r102_grid_cell_exists k hz
  obtain ⟨u,l,hs⟩ := r102_sorted_grid_nonempty k
  have hu : u∈r102GridPinSet k := r102_sort_grid_mem k (by rw [hs]; exact List.mem_cons_self)
  have hl : ∀ v∈l,v∈r102GridPinSet k := fun b hm=>r102_sort_grid_mem k
    (by rw [hs]; exact List.mem_cons_of_mem u hm)
  have ho : (u::l).Pairwise (· < ·) := by rw [← hs]; exact r102_sorted_grid_strict k
  let E := r102BackboneEdges β k u u l
  have hE : ∀ e∈E,0<e.2 := r102_backbone_duration_pos hβ k hu hu hl ho
  have hn := r102_actual_ising_coupling_nonneg hΓ hK E hE
  let F := fun σ : R102GridStates k=>RandomCurrent.sign (σ i)*RandomCurrent.sign (σ j)
  have eq (a : ℝ) : r102ArticleRawMesh Γ β a K k (x,z) =
      weightedBiasAvg (r102IsingLeft E) (r102IsingRight E) (r102IsingCoupling Γ K E)
        (r102IsingBias β a k) F := by
    unfold r102ArticleRawMesh
    simp_rw [r102_mesh_dyad_on_cell β k _ hi hj]
    exact r102_actual_ising_normalized hΓ hβ a K k hs F
  rw [eq 0,eq h,show r102IsingBias β 0 k=0 by funext i; simp [r102IsingBias]]
  apply article_left_finite_raw_field_lower (r102IsingLeft E) (r102IsingRight E) hn
  rcases le_total 0 h with ha|ha
  · exact Or.inl (r102_actual_ising_bias_nonneg hβ.le ha k)
  · refine Or.inr fun a=>?_ 
    unfold r102IsingBias
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg ha hβ.le) (r102_grid_weight_nonneg k a)

private theorem article_left_raw_wrap_left {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (h : ℝ) (K : Kern) (z : ℝ) :
    r102ArticleRawRing Γ β h K (0,z)=r102ArticleRawRing Γ β h K (1,z) :=
  r102_expoE_ae_congr (r102_true_dyad_periodic_left_ae hΓ hβ z)

private theorem article_left_raw_wrap_right {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (h : ℝ) (K : Kern) (x : ℝ) :
    r102ArticleRawRing Γ β h K (x,0)=r102ArticleRawRing Γ β h K (x,1) :=
  r102_expoE_ae_congr (r102_true_dyad_periodic_right_ae hΓ hβ x)

/-- Actual raw two-spin inequality on the original continuum one-site
loop with an arbitrary common physical signed scalar bias. The mark
is unchanged, the same time pins occur on both sides, and both seam
endpoints are included under the genuine free closed loop law. -/
theorem article_left_actual_raw_ring_lower {Γ β : ℝ} (hΓ : 0<Γ) (hβ : 0<β)
    (h : ℝ) {K : Kern} (hK : ∀ᵐ w ∂clock2,0≤K w)
    {x z : ℝ} (hx : x∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1) :
    r102RingCov Γ β K (x,z) ≤ r102ArticleRawRing Γ β h K (x,z) := by
  have main {a b : ℝ} (ha : a∈Ioc (0:ℝ) 1) (hb : b∈Ioc (0:ℝ) 1) :
      r102ArticleRawRing Γ β 0 K (a,b)≤r102ArticleRawRing Γ β h K (a,b) :=
    le_of_tendsto_of_tendsto'
      (article_left_raw_mesh_limit hΓ.le hβ 0 K (Ioc_subset_Icc_self ha) (Ioc_subset_Icc_self hb))
      (article_left_raw_mesh_limit hΓ.le hβ h K (Ioc_subset_Icc_self ha) (Ioc_subset_Icc_self hb))
      (article_left_actual_raw_mesh_lower hΓ hβ h hK ha hb)
  rw [← article_left_raw_zero]
  have one : (1:ℝ)∈Ioc (0:ℝ) 1 := ⟨zero_lt_one,le_rfl⟩
  by_cases hx0 : x=0
  · subst x
    simp only [article_left_raw_wrap_left hΓ.le hβ]
    by_cases hz0 : z=0
    · subst z
      simp only [article_left_raw_wrap_right hΓ.le hβ]
      exact main one one
    · exact main one ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0),hz.2⟩
  · have hxx : x∈Ioc (0:ℝ) 1 := ⟨lt_of_le_of_ne hx.1 (Ne.symm hx0),hx.2⟩
    by_cases hz0 : z=0
    · subst z
      simp only [article_left_raw_wrap_right hΓ.le hβ]
      exact main hxx one
    · exact main hxx ⟨lt_of_le_of_ne hz.1 (Ne.symm hz0),hz.2⟩

theorem article_left_raw_bias_integrable {Γ β : ℝ} (hΓ : 0≤Γ) (hβ : 0<β)
    (K : Kern) (y : ℝ×ℝ) (η : Measure ℝ) [IsProbabilityMeasure η] :
    Integrable (fun h=>r102ArticleRawRing Γ β h K y) η := by
  have := free_prob hΓ hβ 1
  let A : ℝ×History 1→ℝ := fun hp=>r102RingTilt β hp.1 K hp.2
  let f : History 1→ℝ := fun p=>crossQ β p p y
  have Af : Measurable A :=
    ((local_tilt_tame β K 1).1.comp measurable_snd).add
      ((measurable_fst.mul measurable_const).mul
        (((r102_ring_spin_joint β).stronglyMeasurable.integral_prod_right.measurable).comp measurable_snd))
  have mf : Measurable f :=
    Measurable.of_uncurry_right (f:=fun p v=>crossQ β p p v) (y:=y) (cross_joint 1 β)
  have M : Measurable (fun h=>r102ArticleRawRing Γ β h K y) := by
    unfold r102ArticleRawRing expoE expoZ
    exact ((Af.exp.mul (mf.comp measurable_snd)).stronglyMeasurable.integral_prod_right.measurable).div
      Af.exp.stronglyMeasurable.integral_prod_right.measurable
  refine (integrable_const (1:ℝ)).mono' M.aestronglyMeasurable (.of_forall fun h=>?_ )
  rw [Real.norm_eq_abs]
  exact expo_bound (r102_ring_tilt_tame β h K) ⟨mf,1,fun p=>cross_cap β p p y⟩
    (fun p=>cross_cap β p p y)

/-- Once the same-phase raw diagonal is the mixture over its true scalar
terminal bias law, the original zero-bias bath update is bounded by the same
diagonal. The law may have any bias sign or mixture of both signs. -/
theorem article_left_actual_raw_mixture_lower {Γ β : ℝ} (hΓ : 0<Γ) (hβ : 0<β)
    {K : Kern} (hK : ∀ᵐ w ∂clock2,0≤K w) {x z : ℝ}
    (hx : x∈Icc (0:ℝ) 1) (hz : z∈Icc (0:ℝ) 1)
    (η : Measure ℝ) [IsProbabilityMeasure η] :
    r102RingCov Γ β K (x,z)≤∫ h,r102ArticleRawRing Γ β h K (x,z) ∂η := by
  have hi := integral_mono (integrable_const (r102RingCov Γ β K (x,z)))
    (article_left_raw_bias_integrable hΓ.le hβ K (x,z) η)
    (fun h=>article_left_actual_raw_ring_lower hΓ hβ h hK hx hz)
  simpa only [integral_const,probReal_univ,one_smul] using hi

end SK
end

#print axioms SK.article_left_finite_raw_field_lower
#print axioms SK.article_left_raw_mesh_limit
#print axioms SK.article_left_actual_raw_mesh_lower
#print axioms SK.article_left_actual_raw_ring_lower
#print axioms SK.article_left_raw_bias_integrable
#print axioms SK.article_left_actual_raw_mixture_lower

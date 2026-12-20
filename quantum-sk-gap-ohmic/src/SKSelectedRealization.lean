module
public import SKScalarValue

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK


variable {n m k l : ℕ} {Γ β γ : ℝ} {a : ℕ → ℝ} {X D : Kern}
variable {N : ℕ → ℕ} {v : ℕ → ℕ → ℝ} {ρ : ProbabilityMeasure ReplicaTape}

variable {A E : Set ReplicaTape} {i j e : ℕ} {B : Set ↥Band}
variable {x y : ReplicaTape} {q : ℝ}

variable {U V : Finset ℕ} {c d : ℝ}

variable {W : CovPanel m → ℝ} {μ : Measure (History n)} [IsProbabilityMeasure μ]
variable {ν : Measure (History 1)} [IsProbabilityMeasure ν] {ε t : ℝ}
theorem rare_test (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0) (e : 0 < ε)
    {F : ReplicaPanel m → ℝ} (c : Continuous F) {C : ℝ} (k : 0 ≤ C) (l : ∀ x, |F x| ≤ C) :
    let X := shiftedMark (β^2/4) 0 D
    ∃ r b : ℝ, 0 < r ∧ 0 < b ∧ ∀ᶠ n in atTop, ∀ a : ℕ → ℝ, (∀ j, a j ∈ Set.Icc (1:ℝ) 2) →
      (∀ p : Fin m → History n, goodFrame hb D ε p → F (overlapPanel β p) ≤ 0) →
      replicaAvg β Γ γ X n a F ≤
        m^2*Real.exp (-(n*r))*C + (Real.exp (-(n*b))+4*Real.exp (-(n:ℝ)))*C := by
  intro X
  obtain ⟨r,u,f⟩ := selected_original hg hb e
  obtain ⟨b,y,g⟩ := (f 0 (by simpa using u.le) D d).1
  refine ⟨r,b,u,y,?_⟩
  filter_upwards [eventually_gt_atTop 0,small_powers h u,g] with n hn v j a ha t
  let T := fun p : Fin m → History n => F (overlapPanel β p)
  have z : Tame T := pair_tame (r:=overlapPanel β) (compact_tame c) (overlap_panel_meas β m n)
  let S := badBath Γ β r 0 D n ×ˢ (Set.univ : Set (PowerDraw n)) ∪
    (Set.univ : Set (Sample n)) ×ˢ badPowers n
  have w : (combinedLaw n).real S ≤ Real.exp (-(n*b)) + 4*Real.exp (-(n:ℝ)) := by
    refine (measureReal_union_le _ _).trans ?_
    rw [combinedLaw,measureReal_prod_prod,measureReal_prod_prod,probReal_univ,probReal_univ,one_mul,mul_one]
    exact add_le_add j.1 (power_rate hn)
  refine (mean_exception (S:=S) (sample_test_int hg hb hn ha γ X z)
    (by positivity : 0 ≤ (m:ℝ)^2*Real.exp (-(n*r))*C) (C:=C) ?_ ?_).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right w k))
  · filter_upwards [live_ae hg hb hn γ ha X] with p q
    have := q.1
    exact (le_abs_self _).trans (abs_prob (fun _ => l _))
  intro p q
  have i : p.1 ∉ badBath Γ β r 0 D n := fun x => q (Or.inl ⟨x,trivial⟩)
  have o : p.2 ∉ badPowers n := fun x => q (Or.inr ⟨trivial,x⟩)
  have := cavity_prob hg hb X p.1
  have : IsProbabilityMeasure (livePaths Γ β γ X a p) := reweight_prob _ (draw_tame hn β γ ha o)
  obtain ⟨A,r₁,r₂⟩ := good_outside (μ:=livePaths Γ β γ X a p) hb e ((j.2 p.1 i).2.2 _
    (common_meas β γ a p.2) (fun y => (uniform_cost hn o β γ a ha y).2.trans (v _ o))) m
  exact (mean_exception (S:=A) (tame_int z) le_rfl
    (Eventually.of_forall fun _ => (le_abs_self _).trans (l _)) (fun _ b => t _ (r₂ _ b))).trans
    (by rw [zero_add];exact mul_le_mul_of_nonneg_right r₁ k)

theorem support_realization
    (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (m : ℕ) (e : 0 < ε) :
    ∀ᶠ i in atTop, ∃ p : Fin m → History (N i), goodFrame hb D ε p ∧
      dist (overlapPanel β p) (firstPanel m x) < ε := by
  let F := fun u : ReplicaPanel m => max 0 (ε - dist u (firstPanel m x))
  have c : Continuous F := by unfold F;fun_prop
  have l (u) : |F u| ≤ ε := by
    rw [abs_of_nonneg (show 0 ≤ F u from le_max_left ..)]
    exact max_le e.le (sub_le_self _ dist_nonneg)
  let L := ∫ y, F (firstPanel m y) ∂ρ.toMeasure
  have o := c.comp (first_panel_cont m)
  have b : 0 < L := by
    have j (y : ReplicaTape) : 0 ≤ F (firstPanel m y) := le_max_left ..
    refine lt_of_le_of_ne (integral_nonneg j) ?_
    intro z
    have a := (integral_eq_zero_iff_of_nonneg (f:=fun y => F (firstPanel m y))
      j (compact_int _ o)).mp z.symm
    have f : F (firstPanel m x) = 0 :=
      Measure.support_subset_of_isClosed (isClosed_eq o continuous_const) a hx
    simp [F] at f
    exact e.not_ge f
  obtain ⟨r,b',u,p,q⟩ := rare_test hg hb h d e c e.le l
  have f := ((volume_exp_zero u ((m:ℝ)^2)).mul_const ε).add
    (((volume_exp_zero p 1).add (volume_exp_zero one_pos 4)).mul_const ε)
  simp only [one_mul,mul_one,zero_mul,add_zero] at f
  have g := s.sample (m:=m) Fin.val Fin.val_injective F c
  filter_upwards [s.matched.1.1.eventually q,
    (f.comp s.matched.1.1).eventually (gt_mem_nhds (half_pos b)),
    g.eventually (lt_mem_nhds (show L/2 < L from half_lt_self b))] with i j a w
  by_contra! y
  refine w.not_ge ((j (v i) (s.matched.1.2.1 i).2.1 ?_).trans a.le)
  intro z h'
  exact max_le le_rfl (sub_nonpos.mpr (y z h'))

theorem support_lift
    (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ)
    (hx : x ∈ ρ.toMeasure.support) {F : ReplicaPanel m → ℝ} (u : Continuous F)
    {C b : ℝ} (l : ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ p : Fin m → History n,
      goodFrame hb D δ p → F (overlapPanel β p) ≤ b+C*δ) :
    F (firstPanel m x) ≤ b := by
  by_contra! a
  let c := (F (firstPanel m x) - b)/3
  have j : 0 < c := by unfold c;linarith
  obtain ⟨ε,e,y⟩ := Metric.continuousAt_iff.mp (u.continuousAt (x:=firstPanel m x)) c j
  have t : Continuous (fun z : ℝ => C*z) := by fun_prop
  obtain ⟨δ,p,q,r⟩ := (eventually_mem_nhdsWithin.and
    (((gt_mem_nhds e).filter_mono (nhdsWithin_le_nhds (s:=Set.Ioi 0))).and
    (t.continuousWithinAt.eventually (gt_mem_nhds (show C*0 < c by simpa using j))))).exists
  obtain ⟨i,⟨z,w,v⟩,f⟩ := ((support_realization hg hb h d s hx m p).and
    (s.matched.1.1.eventually (l δ p))).exists
  have g := y (v.trans q)
  rw [Real.dist_eq] at g
  unfold c at *
  linarith [(abs_lt.mp g).1,f z w]

theorem frame_diagonal (hb : 0 < β) {p : Fin m → History n} (g : goodFrame hb D ε p)
    (i : Fin m) : ‖D-Qblock β (p i)‖ ≤ ε := by
  have u := g i i
  rw [scalarBlock,if_pos rfl,norm_sub_rev] at u
  exact u

theorem frame_pair (hb : 0 < β) {p : Fin m → History n} (g : goodFrame hb D ε p)
    {i j : Fin m} (t : i ≠ j) : nonstaticSq β (p i,p j) ≤ ε^2 := by
  rw [← static_norm hb]
  have u := g i j
  rw [scalarBlock,if_neg t,observed_pair _ t] at u
  exact pow_le_pow_left₀ (norm_nonneg _) u 2

theorem selected_diagonal
    (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ)
    (hx : x ∈ ρ.toMeasure.support) (i : ℕ) :
    pairRead x i i = inner ℝ (probeMark hb 0) D := by
  let a : Fin (i+1) := ⟨i,Nat.lt_succ_self _⟩
  let F := fun p : ReplicaPanel (i+1) => |inner ℝ (probeMark hb 0) D - (p (a,a)).val|
  have u : Continuous F := by unfold F;fun_prop
  have j : F (firstPanel (i+1) x) ≤ 0 := by
    refine support_lift hg hb h d s hx u (C:=1) (fun δ e => Eventually.of_forall fun n p g => ?_)
    change |inner ℝ (probeMark hb 0) D - staticCoord β (p a,p a)| ≤ _
    rw [← static_project hb,← inner_sub_right,zero_add,one_mul]
    exact (abs_real_inner_le_norm ..).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (probe_cap hb 0)).trans (frame_diagonal hb g a))
  exact (sub_eq_zero.mp (abs_nonpos_iff.mp j)).symm

theorem selected_endpoint
    (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ)
    (hx : x ∈ ρ.toMeasure.support) :
    positiveClock (D-pairRead x 0 1 • probeMark hb 0) := by
  refine ⟨fun u v => ?_,fun u => ?_⟩
  · rw [inner_sub_right,inner_sub_right,(contact_positive hg hb d).1,real_inner_smul_right,
      real_inner_smul_right,static_projector,static_projector,mul_comm (∫ t, u t ∂clock)]
  rw [inner_sub_right,real_inner_smul_right,sub_nonneg]
  let F := fun p : ReplicaPanel 2 => |(p (0,1)).val| * inner ℝ (clockRank u u) (probeMark hb 0)
  have j : F (firstPanel 2 x) ≤ inner ℝ (clockRank u u) D := by
    refine support_lift hg hb h d s hx (F:=F) (by unfold F;fun_prop) (C:=2*‖clockRank u u‖)
      (fun δ e => Eventually.of_forall fun n p g => ?_)
    exact finite_endpoint hb (p 0,p 1) e
      (pow_le_pow_left₀ (norm_nonneg _) (frame_diagonal hb g 0) 2)
      (pow_le_pow_left₀ (norm_nonneg _) (frame_diagonal hb g 1) 2)
      (frame_pair hb g (show (0:Fin 2) ≠ 1 by decide)) u
  change |pairRead x 0 1| * _ ≤ _ at j
  rw [abs_of_nonneg (selected_nonnegative hg hb s hx (show (0:ℕ) ≠ 1 by decide))] at j
  exact j

theorem compact_marginal (ρ : ProbabilityMeasure ReplicaTape) {z : ↥Band}
    (a : z ∈ (overlapMarginal ρ).support) :
    ∃ x ∈ ρ.toMeasure.support, x (0,1) = z := by
  let f := fun x : ReplicaTape => x (0,1)
  have u : Continuous f := continuous_apply _
  have k := (Measure.isClosed_support (μ:=ρ.toMeasure)).isCompact.image u
  have c : (overlapMarginal ρ) (f '' ρ.toMeasure.support)ᶜ = 0 := by
    rw [overlapMarginal,Measure.map_apply u.measurable k.isClosed.measurableSet.compl]
    exact measure_mono_null (fun x h y => h ⟨x,y,rfl⟩) Measure.measure_compl_support
  exact Measure.support_subset_of_isClosed k.isClosed c a

def AdmissibleTop (hb : 0 < β) (D : Kern) (α : Measure ↥Band) (q : ↥Band) :=
  q ∈ α.support ∧ (∀ z ∈ α.support, 0 ≤ z.val ∧ z.val ≤ q.val) ∧
  positiveClock (D - q.val • probeMark hb 0)

theorem hierarchy_endpoint
    (hg : 0 ≤ Γ) (hb : 0 < β) (h : γ < 1/2)
    (d : D ∈ optimizerSet β (physicalF Γ β) 0)
    (s : SelectedArray Γ β γ (shiftedMark (β^2/4) 0 D) N v ρ) :
    ∃ q, AdmissibleTop hb D (overlapMarginal ρ) q := by
  have b : (overlapMarginal ρ).support.Nonempty := by
    obtain ⟨x,a⟩ := (show ∀ᵐ x ∂overlapMarginal ρ, x ∈ (overlapMarginal ρ).support
      from Measure.support_mem_ae).exists
    exact ⟨x,a⟩
  obtain ⟨q,l,w⟩ := Measure.isClosed_support.isCompact.exists_isMaxOn b
    (continuous_subtype_val.continuousOn (s:=(overlapMarginal ρ).support))
  obtain ⟨x,j,z⟩ := compact_marginal ρ l
  refine ⟨q,l,fun u t => ⟨?_,w t⟩,?_⟩
  · exact Measure.support_subset_of_isClosed
      (isClosed_le (continuous_const (y:=(0:ℝ))) continuous_subtype_val)
      (marginal_positive hg hb s) t
  rw [← z]
  exact selected_endpoint hg hb h d s j

-- REPORTS
end SK
end
end
#check SK.rare_test
#print axioms SK.rare_test
#check SK.support_realization
#print axioms SK.support_realization
#check SK.support_lift
#print axioms SK.support_lift
#check SK.frame_diagonal
#print axioms SK.frame_diagonal
#check SK.frame_pair
#print axioms SK.frame_pair
#check SK.selected_diagonal
#print axioms SK.selected_diagonal
#check SK.selected_endpoint
#print axioms SK.selected_endpoint
#check SK.compact_marginal
#print axioms SK.compact_marginal
#check SK.hierarchy_endpoint
#print axioms SK.hierarchy_endpoint

module
public import SKPhysicalIdentification

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n : ℕ} {β Γ : ℝ}

variable {m : ℕ} {r : ℝ}
abbrev Panel (m : ℕ) := Cell m × Cell m → ℝ
def panel (β : ℝ) (m : ℕ) (p : History n) : Panel m :=
  fun ij => Q p (lo β ij.1) (lo β ij.2)

def Trim (β : ℝ) (m : ℕ) (r : ℝ) (p : History n) :=
  0 < n ∧ valid β 0 p.count p.tape ∧ p ∉ excessive β m n r

theorem panel_error (hb : 0 < β) {p : History n} (h : Trim β m r p)
    {t v : ℝ} (ht : t ∈ Icc 0 β) (hv : v ∈ Icc 0 β) :
    |Q p t v - panel β m p (cellIndex β m t,cellIndex β m v)| ≤ 4*r := by
  let i := cellIndex β m t
  let j := cellIndex β m v
  have cap (k : Cell m) : (Jumps (Ioc (lo β k) (hi β k)) p:ℝ) ≤ n*r :=
    le_of_not_gt fun w => h.2.2 (Set.mem_iUnion.mpr ⟨k,w⟩)
  have a := cell_change h.1 p h.2.1 (index_spec m ht)
    (Set.left_mem_Icc.mpr (endpoints hb i).2.1.le) (cap i) v
  have b := cell_change h.1 p h.2.1 (index_spec m hv)
    (Set.left_mem_Icc.mpr (endpoints hb j).2.1.le) (cap j) (lo β i)
  rw [Q_symm _ v,Q_symm _ (lo β j)] at b
  change |Q p t v - Q p (lo β i) (lo β j)| ≤ _
  exact (abs_sub_le _ (Q p (lo β i) v) _).trans ((add_le_add a b).trans_eq (by ring))

theorem panel_metric (hb : 0 < β) {p : History n} (hp : Trim β m r p)
    {k : ℕ} {q : History k} (hq : Trim β m r q)
    (e : dist (panel β m p) (panel β m q) < r) :
    ‖Qblock β q-Qblock β p‖^2 ≤ (9*r)^2 := by
  let U := Qblock β q-Qblock β p
  have i := (Lp.memLp U).integrable_mul (Lp.memLp U)
  rw [← real_inner_self_eq_norm_sq,L2.inner_def]
  simp only [Real.inner_apply]
  refine (integral_mono_ae i (integrable_const ((9*r)^2)) ?_).trans_eq (by simp)
  filter_upwards [ae_clock,(cross_mem β p p).coeFn_toLp,(cross_mem β q q).coeFn_toLp,
    Lp.coeFn_sub (Qblock β q) (Qblock β p)] with y hy a b c
  change U y * U y ≤ _
  change U y = Qblock β q y-Qblock β p y at c
  rw [c,Qblock,Qblock,Rblock,Rblock,a,b,← sq]
  have ht := clock_duration hb hy.1
  have hv := clock_duration hb hy.2
  have x := panel_error hb hp ht hv
  have z := panel_error hb hq ht hv
  have d := (dist_le_pi_dist _ _ (cellIndex β m (β*y.1),cellIndex β m (β*y.2))).trans e.le
  rw [Real.dist_eq] at d
  rw [abs_le] at x z d
  apply sq_le_sq'
  · change _ ≤ Q q (β*y.1) (β*y.2) - Q p (β*y.1) (β*y.2)
    linarith
  · change Q q (β*y.1) (β*y.2) - Q p (β*y.1) (β*y.2) ≤ _
    linarith

theorem common_net (hb : 0 < β) (m : ℕ) (hr : 0 < r) :
    ∃ s : Finset Kern, ∀ n (p : History n), Trim β m r p →
      ∃ D ∈ s, ‖D-Qblock β p‖^2 ≤ (9*r)^2 := by
  let A : Set (Panel m) := {x | ∃ (n : ℕ) (p : History n), Trim β m r p ∧ panel β m p = x}
  have b : A ⊆ Icc (-1) 1 := by
    rintro _ ⟨n,p,_,rfl⟩
    exact ⟨fun _ => (abs_le.mp (Q_cap p _ _)).1,fun _ => (abs_le.mp (Q_cap p _ _)).2⟩
  obtain ⟨t,ht,hf,hc⟩ := Metric.finite_approx_of_totallyBounded
    (TotallyBounded.subset b isCompact_Icc.totallyBounded) r hr
  let := hf.fintype
  have rep (x : t) : ∃ (n : ℕ) (p : History n), Trim β m r p ∧ panel β m p = x := ht x.property
  choose k q hq eq using rep
  refine ⟨Finset.univ.image (fun x : t => Qblock β (q x)),fun n p hp => ?_⟩
  obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp (hc (show panel β m p ∈ A from ⟨n,p,hp,rfl⟩))
  let y : t := ⟨x,hx⟩
  refine ⟨Qblock β (q y),Finset.mem_image.mpr ⟨y,Finset.mem_univ _,rfl⟩,panel_metric hb hp (hq y) ?_⟩
  rw [eq y]
  exact h


def onNet (β r : ℝ) (s : Finset Kern) (n : ℕ) :=
  {p : History n | ∃ D ∈ s, ‖D-Qblock β p‖^2 ≤ (9*r)^2}

theorem net_meas (β r : ℝ) (s : Finset Kern) (n : ℕ) : MeasurableSet (onNet β r s n) := by
  have a : onNet β r s n = ⋃ D ∈ s, {p : History n | ‖D-Qblock β p‖^2 ≤ (9*r)^2} := by
    ext; simp [onNet]
  rw [a]
  apply MeasurableSet.biUnion (Finset.countable_toSet s)
  intro D _
  simp_rw [norm_sub_sq_real]
  exact measurableSet_le ((measurable_const.sub
    (measurable_const.mul (test_meas n β D))).add (quad_meas n β)) measurable_const

theorem strong_net (hg : 0 ≤ Γ) (hb : 0 < β) (hr : 0 < r) {B : ℝ} (hB : 0 < B) :
    ∃ (s : Finset Kern) (A : ℝ), 0 < A ∧ ∀ n : ℕ, 0 < n → ∀ d : Cube n → ℝ,
      (gibbsLoops d Γ β).real (onNet β r s n)ᶜ ≤ A * Real.exp (-(n*B)) := by
  let u := (B+1)/r
  have hu : 0 < u := by unfold u;positivity
  have q := ((widthD_limit β).const_mul Γ).mul_const (Real.exp u-1)
  rw [mul_zero,zero_mul] at q
  obtain ⟨m,hm⟩ := (q.eventually (gt_mem_nhds zero_lt_one)).exists
  obtain ⟨s,hs⟩ := common_net hb m hr
  refine ⟨s,2^m,by positivity,fun n hn d => ?_⟩
  have := gibbs_probability d hg hb.le
  let F (i : Cell m) := tooMany n (Ioc (lo β i) (hi β i)) r
  have b (i : Cell m) : (gibbsLoops d Γ β).real (F i) ≤ Real.exp (-(n*B)) := by
    have c := chernoff d hg hb (box_arc hb i) hu.le (r-Γ*widthD β m)
    rw [add_sub_cancel] at c
    refine c.trans (Real.exp_le_exp.mpr ?_)
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
    have e : u*r = B+1 := div_mul_cancel₀ _ hr.ne'
    change Γ*widthD β m*(Real.exp u-1)<1 at hm
    linarith
  have a : (onNet β r s n)ᶜ ≤ᵐ[gibbsLoops d Γ β] (⋃ i, F i) := by
    filter_upwards [closed_history d Γ β] with p hp
    intro e
    by_contra z
    exact e (hs n p ⟨hn,hp.1,z⟩)
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae a)).trans
    ((measureReal_iUnion_fintype_le F).trans
      ((sum_le_sum (s := Finset.univ) (fun i _ => b i)).trans_eq (by simp [Cell])))

-- REPORTS
end SK
end
end
#check SK.panel_error
#print axioms SK.panel_error
#check SK.panel_metric
#print axioms SK.panel_metric
#check SK.common_net
#print axioms SK.common_net
#check SK.net_meas
#print axioms SK.net_meas
#check SK.strong_net
#print axioms SK.strong_net

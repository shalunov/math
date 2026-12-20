module
public import ResolvedAverages


/-! Cancel -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H} [IsProbabilityMeasure ν]
  {μ : Measure ℝ} [IsFiniteMeasure μ] {Γ α B U : ℝ}
  {G : H → ℝ → ℝ} {N K : ℝ → ℝ}
  {σ τ γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (τ i)]
  [∀ i, IsFiniteMeasure (γ i)]
variable (d : Base6 μ ν G K N σ α U) (g : Conditional6 γ G)
    (l : Slow6 G K N μ α U σ τ)
variable {z : ℂ}

theorem algebraCancel6 {x S A u v F P Q D E : ℂ}
    (l : A*u = 1) (p : D = x + A*(x-S)*u - S - 2*(A*(x-S))*F - (A*(x-S))^2*P)
    (q : E = u + A*(x-S)*v - F - 2*(A*(x-S))*P - (A*(x-S))^2*Q) :
    D-2*(A*(x-S))*E = (x-S)^2 * A^2 * (3*P-2*v+2*(A*(x-S))*Q) := by
  linear_combination p-2*(A*(x-S))*q-(x-S)*l

include d g
theorem cancellation6 (crit : loading ν (susc G) α = 1) (h : 0 < z.im) :
    z * (mbAvg6 ν μ α G γ 0 z - 2*ht6 μ α z*mbAvg6 ν μ α G γ 1 z) =
    delta6 μ z ^ 2 * (α:ℂ)^2 * (3*fbAvg6 ν G γ 2 z-2*um6 ν G 3+2*ht6 μ α z*fbAvg6 ν G γ 3 z) := by
  have e : fbAvg6 ν G γ 0 z = Passive.response μ z := by
    simpa [fbAvg6,ave6] using (mean6 d g z h).2
  have u : um6 ν G 1 = chi6 μ := by simpa [chi6,um6] using d.st.mean.symm
  have n : z ≠ 0 := by intro a;rw [a] at h;simp at h
  have m : (α:ℂ)*um6 ν G 2 = 1 := by exact_mod_cast (show α*um6 ν G 2 = 1 from crit)
  have y (k) := (eq_div_iff n).mp (polyAve6 d g k h).2
  have p := y 0
  have q := y 1
  simp only [zero_add,u,e] at p
  rw [mul_sub,mul_comm z,mul_left_comm z,mul_comm z]
  exact algebraCancel6 m p q

end Marked
end
end

/-! Project -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {f : ℂ → ℂ} {c a r L l : ℝ} {z : ℂ}

def rect6 (t x : ℝ) : ℂ := ⟨t,x⟩
def disk6 (z : ℂ) := z/(z-Complex.I)
def proj6 (f : ℂ → ℂ) (c r : ℝ) (z : ℂ) := disk6 (f (ray6 z r)-c)

theorem rect6eq (a b : ℝ) : rect6 a b = a+b*Complex.I := (Complex.re_add_im _).symm
theorem rect6Q (h : 0 < a) (u : 0 < l) : quad6 (rect6 a l) := ⟨h,u⟩

theorem disk6ne (h : z.im ≤ 0) : z-Complex.I ≠ 0 := by
  rw [sub_ne_zero];intro e;rw [e,Complex.I_im] at h;exact one_pos.not_ge h

theorem disk6bound (h : z.im ≤ 0) :
    ‖disk6 z‖^2 ≤ (disk6 z).re ∧ ‖disk6 z‖ ≤ 1 := by
  have t : ‖disk6 z‖^2 ≤ (disk6 z).re := by
    rw [disk6,←Complex.normSq_eq_norm_sq,Complex.normSq_div,Complex.div_re,←add_div]
    apply div_le_div_of_nonneg_right _ (Complex.normSq_nonneg _)
    rw [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.I_re,Complex.I_im]
    linarith
  exact ⟨t,by nlinarith [Complex.re_le_norm (disk6 z)]⟩

theorem projB6 (h : Below6 f c) (u : quad6 z) (p : 0 < r) :
    ‖proj6 f c r z‖^2 ≤ (proj6 f c r z).re ∧ ‖proj6 f c r z‖ ≤ 1 :=
  disk6bound (by rw [Complex.sub_im,Complex.ofReal_im,sub_zero];exact h.sign _ (rayUp6 u p))

theorem projD6 (h : Below6 f c) (u : quad6 z) (p : 0 < r) :
    DifferentiableAt ℂ (proj6 f c r) z := by
  have d := h.diff ((r:ℂ)*z) ⟨rayPos6 u.1 p,by simp [mul_pos p u.2]⟩
  have a : DifferentiableAt ℂ (fun x => f (ray6 x r)-c) z :=
    (d.comp z (differentiableAt_id.const_mul (r:ℂ))).sub_const _
  exact a.div (a.sub_const _) (disk6ne (by
    rw [Complex.sub_im,Complex.ofReal_im,sub_zero];exact h.sign _ (rayUp6 u p)))

theorem projL6 (h : Below6 f c) (u : quad6 z) :
    Tendsto (fun r => proj6 f c r z) (𝓝[>] 0) (𝓝 0) := by
  have t := (h.lim z u).sub_const (c:ℂ)
  have v := t.div (t.sub_const Complex.I) (by simp)
  simp only [sub_self,zero_div] at v
  exact v

theorem fromProj6 {y : ℕ → ℂ} (h : Tendsto (fun n => disk6 (y n-c)) atTop (𝓝 0))
    (b : ∀ᶠ n in atTop, (y n).im ≤ 0) : Tendsto y atTop (𝓝 (c:ℂ)) := by
  have a := ((h.const_mul Complex.I).div (h.sub_const 1) (by norm_num)).add_const (c:ℂ)
  simp only [mul_zero,zero_div,zero_add] at a
  apply a.congr'
  filter_upwards [b] with n hn
  let z := y n-c
  have e := disk6ne (z:=z) (by simp [z,hn])
  have j : disk6 z-1 ≠ 0 := by
    rw [sub_ne_zero,disk6,Ne,div_eq_iff e,one_mul]
    intro o
    exact Complex.I_ne_zero (by linear_combination o)
  change Complex.I * disk6 z / (disk6 z-1)+c = y n
  rw [←eq_sub_iff_add_eq,div_eq_iff j]
  change Complex.I * disk6 z = z * (disk6 z-1)
  unfold disk6;field_simp;ring

end Marked
end
end

/-! Edges -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {f : ℂ → ℂ} {c a r L l : ℝ} {z : ℂ}
variable {ε η : ℕ → ℝ}

structure Approach6 (ε η : ℕ → ℝ) : Prop where
  ep : ∀ n, 0 < ε n
  ht : ∀ n, 0 < η n
  cap : ∀ n, η n ≤ 1
  small : Tendsto ε atTop (𝓝 0)
  flat : Tendsto η atTop (𝓝 0)

theorem vCont6 (h : Below6 f c) (p : 0 < r) (b : 0 < a) (u : 0 < l) :
    ContinuousOn (fun t => proj6 f c r (rect6 a t)) (Set.Icc l L) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply (projD6 h (rect6Q b (u.trans_le hx.1)) p).continuousAt.comp
    (f:=fun t => rect6 a t)
  simp_rw [rect6eq];fun_prop

theorem hCont6 (h : Below6 f c) (p : 0 < r) (u : 0 < l) :
    ContinuousOn (fun t => proj6 f c r (rect6 t l)) (Set.Ioc 0 1) := by
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply (projD6 h (rect6Q hx.1 u) p).continuousAt.comp (f:=fun t => rect6 t l)
  simp_rw [rect6eq];fun_prop

theorem hEdge6 (h : Below6 f c) (v : Approach6 ε η) (u : 0 < l) :
    Tendsto (fun n => ∫ t in η n..1, proj6 f c (ε n) (rect6 t l)) atTop (𝓝 0) := by
  let F (n : ℕ) := (Set.Ioc (η n) 1).indicator (fun t => proj6 f c (ε n) (rect6 t l))
  let m := volume.restrict (Set.Ioc (0:ℝ) 1)
  have y : Tendsto ε atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
    ⟨v.small,Eventually.of_forall v.ep⟩
  have a : Tendsto (fun n => ∫ t, F n t ∂m) atTop (𝓝 (∫ _t, (0:ℂ) ∂m)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => 1)
    · exact fun n => ((hCont6 h (v.ep n) u).aestronglyMeasurable measurableSet_Ioc).indicator measurableSet_Ioc
    · unfold m;exact integrable_const _
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      unfold F;rw [Set.indicator_apply]
      split
      · exact (projB6 h (rect6Q ht.1 u) (v.ep n)).2
      simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    apply ((projL6 h (rect6Q ht.1 u)).comp y).congr'
    filter_upwards [v.flat.eventually (gt_mem_nhds ht.1)] with n hn
    unfold F;rw [Set.indicator_of_mem (show t ∈ Set.Ioc (η n) 1 from ⟨hn,ht.2⟩)];rfl
  rw [integral_zero] at a
  apply a.congr
  intro n
  unfold F m;rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc (v.ht n).le le_rfl),
    intervalIntegral.integral_of_le (v.cap n)]

theorem rightEdge6 (h : Below6 f c) (v : Approach6 ε η) (u : 0 < l) (b : l ≤ L) :
    Tendsto (fun n => ∫ t in l..L, proj6 f c (ε n) (rect6 1 t)) atTop (𝓝 0) := by
  simp_rw [intervalIntegral.integral_of_le b]
  rw [← integral_zero ℝ ℂ (μ:=volume.restrict (Set.Ioc l L))]
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · exact fun n => ((vCont6 h (v.ep n) one_pos u).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  · exact integrable_const _
  · exact fun n => (ae_restrict_mem measurableSet_Ioc).mono fun _ r =>
      (projB6 h (rect6Q one_pos (u.trans r.1)) (v.ep n)).2
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (projL6 h (rect6Q one_pos (u.trans ht.1))).comp (tendsto_nhdsWithin_iff.mpr
    ⟨v.small,Eventually.of_forall v.ep⟩)

end Marked
end
end

/-! Rect -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {f : ℂ → ℂ} {c a r L l : ℝ} {z : ℂ}
variable {ε η : ℕ → ℝ}

def at6 (ε η : ℕ → ℝ) (n : ℕ) (x : ℝ) := ray6 (rect6 (η n) x) (ε n)
def arc6 (f : ℂ → ℂ) (c : ℝ) (ε η : ℕ → ℝ) (n : ℕ) (x : ℝ) :=
  proj6 f c (ε n) (rect6 (η n) x)

theorem rectCauchy6 (h : Below6 f c) (v : Approach6 ε η) (u : 0 < l) (b : l ≤ L) :
    Tendsto (fun n => ∫ t in Set.Ioc l L, arc6 f c ε η n t) atTop (𝓝 0) := by
  have t := (((hEdge6 h v u).sub (hEdge6 h v (u.trans_le b))).add
    ((rightEdge6 h v u b).const_mul Complex.I)).div_const Complex.I
  simp only [sub_zero,mul_zero,add_zero,zero_div] at t
  apply t.congr
  intro n
  have o := Complex.integral_boundary_rect_eq_zero_of_differentiableOn (proj6 f c (ε n))
    (rect6 (η n) l) (rect6 1 L) (by
      intro x hx
      change x.re ∈ Set.uIcc (η n) 1 ∧ x.im ∈ Set.uIcc l L at hx
      rw [Set.uIcc_of_le (v.cap n),Set.uIcc_of_le b] at hx
      exact (projD6 h ⟨(v.ht n).trans_le hx.1.1,u.trans_le hx.2.1⟩ (v.ep n)).differentiableWithinAt)
  simp only [rect6,smul_eq_mul,intervalIntegral.integral_of_le b] at o
  simp only [arc6,rect6eq,intervalIntegral.integral_of_le b]
  rw [div_eq_iff Complex.I_ne_zero,mul_comm (∫ t in Set.Ioc l L, proj6 f c (ε n) (↑(η n) + ↑t * Complex.I))]
  exact sub_eq_zero.mp o

theorem rectEnergy6 (h : Below6 f c) (v : Approach6 ε η) (u : 0 < l) (b : l ≤ L) :
    Tendsto (fun n => ∫ t in Set.Ioc l L, ‖arc6 f c ε η n t‖^2) atTop (𝓝 0) := by
  have y := Complex.continuous_re.continuousAt.tendsto.comp (rectCauchy6 h v u b)
  rw [Complex.zero_re] at y
  apply squeeze_zero (fun _ => integral_nonneg (fun _ => sq_nonneg _)) _ y
  intro n
  have m := vCont6 (L:=L) h (v.ep n) (v.ht n) u
  have i : IntegrableOn (arc6 f c ε η n) (Set.Ioc l L) :=
    m.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  simp only [Function.comp_apply]
  rw [←reInt6 i]
  apply integral_mono_ae (((m.norm.pow 2).integrableOn_Icc).mono_set Ioc_subset_Icc_self) i.re
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact (projB6 h (rect6Q (v.ht n) (u.trans ht.1)) (v.ep n)).1

end Marked
end
end

#print Marked.Approach6
#check Marked.algebraCancel6
#print axioms Marked.algebraCancel6
#check Marked.cancellation6
#print axioms Marked.cancellation6
#check Marked.rect6eq
#print axioms Marked.rect6eq
#check Marked.rect6Q
#print axioms Marked.rect6Q
#check Marked.disk6ne
#print axioms Marked.disk6ne
#check Marked.disk6bound
#print axioms Marked.disk6bound
#check Marked.projB6
#print axioms Marked.projB6
#check Marked.projD6
#print axioms Marked.projD6
#check Marked.projL6
#print axioms Marked.projL6
#check Marked.fromProj6
#print axioms Marked.fromProj6
#check Marked.vCont6
#print axioms Marked.vCont6
#check Marked.hCont6
#print axioms Marked.hCont6
#check Marked.hEdge6
#print axioms Marked.hEdge6
#check Marked.rightEdge6
#print axioms Marked.rightEdge6
#check Marked.rectCauchy6
#print axioms Marked.rectCauchy6
#check Marked.rectEnergy6
#print axioms Marked.rectEnergy6

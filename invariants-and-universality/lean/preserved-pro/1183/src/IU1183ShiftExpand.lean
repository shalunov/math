module
public import IU1183ShiftResolvent
@[expose] public section
open Function Set Topology Filter
open scoped Cardinal lp ENNReal
noncomputable section
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
universe u v
set_option maxHeartbeats 1300000

namespace Shift.Splitting
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (L : Splitting H)

/-- Split the Hilbert coordinate at every positive depth and keep the
old coordinate with zero auxiliary coordinate on the rim. -/
def expand (s : Depth) (x : H) : H × H :=
  if h : 0 < s.val then L.dst s ((L.src_bij h).2 x).choose else (x,0)

theorem expand_zero {s : Depth} (hs : s.val = 0) (x : H) : L.expand s x = (x,0) :=
  dite_eq_right (not_lt.mpr hs.le)

theorem expand_src (s : Depth) (q : H) : L.expand s (L.src s q) = L.dst s q := by
  rcases s.property.eq_or_lt with h | h
  · rw [L.expand_zero h.symm,src,dst,a_zero s h.symm,b_zero s h.symm,one_smul,one_smul,zero_smul]
  · unfold expand
    rw [dite_eq_left h]
    exact congrArg (L.dst s) ((L.src_bij h).1 (((L.src_bij h).2 _).choose_spec))

theorem expand_surj {s : Depth} (hs : 0 < s.val) : Surjective (L.expand s) := by
  intro p
  obtain ⟨q,rfl⟩ := L.dst_surj hs p
  exact ⟨_,L.expand_src s q⟩

theorem expand_metric (s : Depth) (x y : H) : dist x y ^ 2 =
    dist (L.expand s x).1 (L.expand s y).1 ^ 2 +
    dist (L.expand s x).2 (L.expand s y).2 ^ 2 := by
  rcases s.property.eq_or_lt with h | h
  · simp [L.expand_zero h.symm]
  · obtain ⟨q,rfl⟩ := (L.src_bij h).2 x
    obtain ⟨r,rfl⟩ := (L.src_bij h).2 y
    rw [L.expand_src,L.expand_src]
    exact L.metric s q r

theorem expand_bounds (s : Depth) (x y : H) :
    dist (L.expand s x) (L.expand s y) ≤ dist x y ∧
    dist x y ≤ 2 * dist (L.expand s x) (L.expand s y) := by
  have h := L.expand_metric s x y
  let u := dist (L.expand s x).1 (L.expand s y).1
  let v := dist (L.expand s x).2 (L.expand s y).2
  have hu : 0 ≤ u := dist_nonneg
  have hv : 0 ≤ v := dist_nonneg
  change dist x y ^ 2 = u^2 + v^2 at h
  change max u v ≤ dist x y ∧ dist x y ≤ 2 * max u v
  constructor
  · exact max_le (by nlinarith [sq_nonneg v,dist_nonneg (x:=x) (y:=y)])
      (by nlinarith [sq_nonneg u,dist_nonneg (x:=x) (y:=y)])
  · rcases le_total u v with he|he
    · rw [max_eq_right he]
      nlinarith
    · rw [max_eq_left he]
      nlinarith

private theorem dense_src (s : Depth) : DenseRange (L.src s) := by
  rcases s.property.eq_or_lt with h | h
  · unfold src
    simpa only [a_zero s h.symm,one_smul] using L.dense
  · exact (L.src_bij h).2.denseRange

/-- For fixed q the input and output vary continuously in depth, even
at zero. Approximation by these pairs and the isometry bound suffice. -/
theorem continuous_expand : Continuous fun p : Depth × H => L.expand p.1 p.2 := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨_,⟨q,rfl⟩,hq⟩ := Metric.mem_closure_iff.mp (L.dense_src p.1 p.2) (ε/3)
    (by linarith)
  have hsrc : Continuous (fun z : Depth × H => dist z.2 (L.src z.1 q)) :=
    continuous_snd.dist (continuous_const.sub ((a_cont.comp continuous_fst).smul continuous_const))
  have hdst : Continuous (fun z : Depth × H => L.dst z.1 q) :=
    (((a_cont.comp continuous_fst).smul continuous_const).sub continuous_const).prodMk
      ((b_cont.comp continuous_fst).smul continuous_const)
  have h₁ : ∀ᶠ z : Depth × H in 𝓝 p, dist z.2 (L.src z.1 q) < ε/3 :=
    (isOpen_lt hsrc continuous_const).mem_nhds hq
  have h₂ : ∀ᶠ z : Depth × H in 𝓝 p, dist (L.dst z.1 q) (L.dst p.1 q) < ε/3 :=
    Metric.tendsto_nhds.mp (hdst.tendsto p) (ε/3) (by linarith)
  filter_upwards [h₁,h₂] with z hz hz'
  have h₃ := (L.expand_bounds z.1 z.2 (L.src z.1 q)).1
  have h₄ := (L.expand_bounds p.1 p.2 (L.src p.1 q)).1
  rw [L.expand_src] at h₃ h₄
  have h₅ := dist_triangle (L.expand z.1 z.2) (L.dst z.1 q) (L.dst p.1 q)
  have h₆ := dist_triangle (L.expand z.1 z.2) (L.dst p.1 q) (L.expand p.1 p.2)
  rw [dist_comm (L.dst p.1 q) (L.expand p.1 p.2)] at h₆
  change dist (L.expand z.1 z.2) (L.expand p.1 p.2) < ε
  linarith

#print axioms expand_metric
#print axioms continuous_expand
end Shift.Splitting
end InvariantsAndUniversality.MeasureGeometry.Atomless1183
end


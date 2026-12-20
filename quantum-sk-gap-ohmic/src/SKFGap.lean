module
public import SKFKernelLimit

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set ProbabilityTheory
open scoped ENNReal NNReal Matrix.Norms.Operator Classical
namespace SK

variable {n m k l b : ℕ} {Γ β γ p d a s t u v B C : ℝ} {X D : Kern}
variable {α : Measure ↥Band} {w r : ℕ → ℝ} {c : LeafCode m}
variable {I J P : Type} [Fintype I] [Fintype J] [MeasurableSpace P]
variable {μ : Measure P} [IsProbabilityMeasure μ] {f g : P → ℝ}
variable {F G : ℝ → ℝ}
variable {q : ℝ} {z : ↥Band} {hb : 0 < β}


open ScalarCascade

theorem transport_bound (h : controlledLog C F) (b : ∀ z, |G z| ≤ 1) (d s x : ℝ) :
    |transportCell F d s G x| ≤ 1 := by
  have := heat_draw_prob h d s x
  rw [transportCell,←Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (C:=1)
    (Eventually.of_forall fun _ => (Real.norm_eq_abs _).trans_le (b _))).trans_eq (by simp)

theorem terminal_any (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (q : ℝ) :
    controlledLog |terminalLog Γ β X q 0| (terminalLog Γ β X q) := by
  rw [printed_terminal_eq]
  refine ⟨(continuous_iff_continuousAt.mpr
    fun x => (scalar_terminal_actual_mean hg hb X q x).continuousAt).measurable,fun y => ?_⟩
  rw [add_comm]
  exact terminal_linear hg hb X q y

theorem gap_transport (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (p : t ≤ q)
    (g : Measurable G) (d x : ℝ) :
    transportCell (terminalLog Γ β X q) d (cutSigma β t q) G x =
      ∫ y, G y ∂gapKernel Γ β X t q d x := by
  have h := terminal_any hg hb X q
  have b := (measurable_const (a:=d) |>.mul h.1).exp
  rw [transport_ratio h,gapKernel,terminalHeat_integral,tiltedStat,←printed_terminal_eq]
  exact congrArg₂ (fun a b : ℝ => a / b) (sampled_integral (gap_step_law β x p) (b.mul g))
    (sampled_integral (gap_step_law β x p) b)

variable [IsProbabilityMeasure α] {hg : 0 ≤ Γ} {η : ℝ → ProbabilityMeasure ℝ}

theorem forward_at (a : actualForward hg hb X α η) (u : t ∈ Set.Icc (0:ℝ) 1) :
    Tendsto (fun k => forwardGrid hg hb X α k (clockIndex k t)) atTop (𝓝 (η t)) := by
  apply a
  rw [clamp_own u]
  exact tracks_floor (r:=fun _ => t) (fun _ => u) tendsto_const_nhds

theorem forward_gap (a : actualForward hg hb X α η) (p : AdmissibleTop hb D α z)
    (u : t ∈ Set.Ico 0 z.val) (o : ∀ y ∈ Set.Ioo t z.val, y ∉ lawSupport α)
    (g : Continuous G) (b : ∀ z, |G z| ≤ 1) :
    (∫ y, G y ∂(η z.val).toMeasure) =
      ∫ x, ∫ y, G y ∂gapKernel Γ β X t z.val (lawMass α t) x ∂(η t).toMeasure := by
  have h : t ∈ Set.Icc (0:ℝ) 1 := ⟨u.1,u.2.le.trans z.property.2⟩
  have v : z.val ∈ Set.Icc (0:ℝ) 1 := ⟨u.1.trans u.2.le,z.property.2⟩
  let σ := fun k => cutSigma β (snap k t) (snap k z.val)
  have s : Tendsto σ atTop (𝓝 (cutSigma β t z.val)) :=
    (((snap_limit v).sub (snap_limit h)).const_mul _).sqrt
  let U := fun k => trailing Γ β X α k (clockIndex k z.val)
  have y : localLimit U (terminalLog Γ β X z.val) := by
    rw [←backward_tail (α:=α) hg hb p X z.val ⟨le_rfl,z.property.2⟩]
    exact trailing_local hg hb X (tracks_floor (r:=fun _ => z.val) (fun _ => v) tendsto_const_nhds)
  have j (k) : ∃ C, controlledLog C (U k) := trailing_control hg hb X _ _
  have l (k) : unitSlope (U k) :=
    square_unit (heat_square (trailing_spatial hg hb X _ _).smooth)
  have d := law_mass_unit (α:=α) t
  have f := terminal_any hg hb X z.val
  have m : localLimit (fun k => transportCell (U k) (lawMass α t) (σ k) G)
      (transportCell (terminalLog Γ β X z.val) (lawMass α t) (cutSigma β t z.val) G) := by
    intro k q x w e
    exact transport_limit (U:=U ∘ k) (fun _ => j _) f (fun _ => l _)
      (fun r => y k q _ _ (e.add ((s.comp q).mul_const r))) e (s.comp q) d g b
  choose A w using j
  have r := weak_moving (forward_at a h) m
    (transport_continuous f (terminal_smooth hg hb X _) d g b _)
    (fun n => heat_test_meas (w n) g.measurable d.1 _)
    (fun n => transport_bound (w n) b _ _) (transport_bound f b _ _)
  have c : Tame G := ⟨g.measurable,1,b⟩
  simp_rw [←gap_transport hg hb X u.2.le g.measurable]
  exact tendsto_nhds_unique (weak_test (forward_at a v) g c)
    (r.congr' (Eventually.of_forall (fun k => (snapped_gap hg hb X c u o k).symm)))
-- REPORTS
end SK
end
end
#check SK.transport_bound
#print axioms SK.transport_bound
#check SK.terminal_any
#print axioms SK.terminal_any
#check SK.gap_transport
#print axioms SK.gap_transport
#check SK.forward_at
#print axioms SK.forward_at
#check SK.forward_gap
#print axioms SK.forward_gap

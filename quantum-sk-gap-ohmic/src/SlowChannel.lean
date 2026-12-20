module
public import SlowAverage


/-! Identity -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {σ τ μ : Measure ℝ} {r s t ε : ℝ} {z : ℂ}
open scoped ComplexConjugate
variable {u c : ℂ}

theorem cont6 {f g : ℂ → ℂ} (a : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ f z)
    (b : ∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ g z)
    (q : ∀ s : ℝ, f s = g s) (h : 0 < z.re) : f z = g z := by
  have o : IsOpen {c : ℂ | 0 < c.re} := isOpen_lt continuous_const Complex.continuous_re
  have j : Tendsto Complex.ofReal (𝓝[>] (1:ℝ)) (𝓝[≠] (1:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨by simpa using (Complex.continuous_ofReal.continuousWithinAt (x:=(1:ℝ)) (s:=Ioi 1)).tendsto,?_⟩
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact show (y:ℂ) ≠ 1 by exact_mod_cast (show 1 < y from hy).ne'
  have m : DifferentiableOn ℂ f {c : ℂ | 0 < c.re} := fun y v => (a y v).differentiableWithinAt
  have n : DifferentiableOn ℂ g {c : ℂ | 0 < c.re} := fun y v => (b y v).differentiableWithinAt
  exact (m.analyticOnNhd o).eqOn_of_preconnected_of_frequently_eq (n.analyticOnNhd o)
    (convex_halfSpace_re_gt 0).isPreconnected (show (1:ℂ).re > 0 by simp)
    (j.frequently (Eventually.of_forall q).frequently) h

theorem root6 (h : 0 < z.im) : ∃ s : ℂ, 0 < s.re ∧ 0 < s.im ∧ s^2 = z := by
  have a0 : z ≠ 0 := by intro q;simp [q] at h
  have e : ∃ s : ℂ, s^2 = z := ⟨Complex.exp (Complex.log z / 2),by
    rw [sq,←Complex.exp_add,add_halves,Complex.exp_log a0]⟩
  obtain ⟨s,rfl⟩ := e
  simp only [sq,Complex.mul_im] at h
  rcases lt_trichotomy 0 s.re with a|a|a
  · exact ⟨s,a,by by_contra! r;nlinarith [mul_nonpos_of_nonneg_of_nonpos a.le r],rfl⟩
  · simp [←a] at h
  · exact ⟨-s,by simp [a],by simp;by_contra! r; nlinarith [mul_nonpos_of_nonpos_of_nonneg a.le r],neg_sq _⟩

theorem csSign6 [IsFiniteMeasure σ] (h : 0 < z.im) : (cs σ z).im ≤ 0 := by
  obtain ⟨x,hx,_,rfl⟩ := root6 h
  change (∫ w, rk6 (x^2) w ∂σ).im ≤ 0
  rw [←imInt6 (ri6 hx)]
  apply integral_nonpos
  intro w
  change (rk6 (x^2) w).im ≤ 0
  unfold rk6
  rw [Complex.div_im,←Complex.ofReal_pow,Complex.ofReal_im,Complex.ofReal_re,zero_mul,zero_div,
    Complex.add_im,Complex.ofReal_im,zero_add]
  exact sub_nonpos.mpr (div_nonneg (mul_nonneg (sq_nonneg _) h.le) (Complex.normSq_nonneg _))

theorem remove6 {α : ℝ} (eq : u*(1-α*z*c) = c) (s : c.im ≤ 0) : Removes α z u := by
  by_cases h : u = 0
  · exact Or.inl h
  have e : c ≠ 0 := by intro v;rw [v] at eq;simp [h] at eq
  right
  refine ⟨c,e,s,?_⟩
  field_simp
  linear_combination eq

end Marked
end
end

/-! Channel -/
@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set Passive Transfer
open scoped ENNReal
namespace Marked
open Finset
variable {H : Type} [MeasurableSpace H] {ν : Measure H}
  {μ : Measure ℝ} [IsFiniteMeasure μ] {Γ α B U : ℝ}
  {G : H → ℝ → ℝ} {N K : ℝ → ℝ}
  {σ τ γ : H → Measure ℝ} [∀ i, IsFiniteMeasure (τ i)]
  [∀ i, IsFiniteMeasure (γ i)]

variable (d : Base6 μ ν G K N σ α U) (g : Conditional6 γ G)
    (l : Removal G (fb6 μ α) τ)
include d g l
theorem dyson6 (i : H) (z : ℂ) (h : 0 < z.re) :
    cond6 γ (z^2) i * (1-α*Passive.response μ (z^2)*cs (τ i) (z^2)) = cs (τ i) (z^2) := by
  have := (stat6axis d.a.positive d.st.time).1
  rw [←stat6complex d.a.positive]
  apply cont6 (f:=fun x => cs (γ i) (x^2)*(1-α*cs (stat6 μ) (x^2)*cs (τ i) (x^2)))
    (g:=fun x => cs (τ i) (x^2)) _ (fun _ v => csDiff6 v) _ h
  · exact fun _ v => (csDiff6 v).mul ((differentiableAt_const _).sub
      (((differentiableAt_const _).mul (csDiff6 v)).mul (csDiff6 v)))
  intro s
  simp only [csAxis,g.axis,(l i).2,(stat6axis d.a.positive d.st.time).2.2]
  have p : mc (dm (fb6 μ α)) s = α*mc (dm (line μ)) s := by
    rw [mc,mc,dm_int (spectral_basic (fbSpec6 d)).1 (spectral_basic (fbSpec6 d)).2,
        dm_int (spectral_basic ⟨μ,by infer_instance,d.a.positive,rfl⟩).1 (line_nn _),←integral_const_mul]
    simp only [fb6,mul_left_comm α]
  rw [←Complex.ofReal_mul,←Complex.ofReal_mul,←Complex.ofReal_one,←Complex.ofReal_sub,
    ←Complex.ofReal_mul,Complex.ofReal_inj]
  have a := mcNonneg6 (fbSpec6 d) (fbInt6 d) s
  have b := mcNonneg6 (d.gs i) (d.stat.gi i) s
  rw [←p]
  field_simp
  ring

theorem complexDyson6 (i : H) (z : ℂ) (h : 0 < z.im) :
    cond6 γ z i * (1-α*Passive.response μ z*cs (τ i) z) = cs (τ i) z := by
  obtain ⟨x,hx,_,rfl⟩ := root6 h
  exact dyson6 d g l i x hx

theorem physicalChannel6 [IsProbabilityMeasure ν] : Channel μ α ν (cond6 γ) :=
  ⟨d.a,fun z h => (mean6 d g z h).1,fun z h => (mean6 d g z h).2,
    fun z h => ae_of_all _ fun i => remove6 (complexDyson6 d g l i z h) (csSign6 h)⟩

end Marked
end
end


#check Marked.cont6
#print axioms Marked.cont6
#check Marked.root6
#print axioms Marked.root6
#check Marked.csSign6
#print axioms Marked.csSign6
#check Marked.remove6
#print axioms Marked.remove6
#check Marked.dyson6
#print axioms Marked.dyson6
#check Marked.complexDyson6
#print axioms Marked.complexDyson6
#check Marked.physicalChannel6
#print axioms Marked.physicalChannel6

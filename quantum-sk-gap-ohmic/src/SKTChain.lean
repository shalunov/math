module
public import SKTVaryChild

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


variable {U : ℝ → ℝ → ℝ} {H : ℝ → ℝ} {m : ℝ → ℝ}

def cellRead (F H : ℝ → ℝ) (d b s x : ℝ) :=
  (b-d)*massResponse (gaussianReal 0 1) (fun z => F (x+s*z)) d +
    ∫ z, H (x+s*z) ∂heatDraw F d s x

structure movingHeat (U : ℝ → ℝ → ℝ) (H : ℝ → ℝ) (B : ℝ) : Prop where
  finite : ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ C, controlledLog C (U t)
  slope : unitSlope (U 0)
  uniform : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ x, |U t x-U 0 x| ≤ B*t
  tangent : ∀ x, HasDerivWithinAt (fun t => U t x) (H x) (Set.Icc (0:ℝ) 1) 0

theorem cell_chain (a : movingHeat U H B)
    (e : ∀ t ∈ Set.Icc (0:ℝ) 1, m t = (1-t)*m 0 + t*m 1)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, m t ∈ Set.Icc (0:ℝ) 1) (s x : ℝ) :
    HasDerivWithinAt (fun t => massStep (m t) s (U t) x)
      (cellRead (U 0) H (m 0) (m 1) s x) (Set.Icc (0:ℝ) 1) 0 := by
  obtain ⟨_,b⟩ := a.finite 0 ⟨le_rfl,zero_le_one⟩
  have z : Tendsto m (𝓝[>] 0) (𝓝 (m 0)) := by
    have j : Continuous (fun t : ℝ => (1-t)*m 0+t*m 1) := by fun_prop
    have v := (j.tendsto 0).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
    simp only [sub_zero,one_mul,zero_mul,add_zero] at v
    exact v.congr' (positive_small.mono fun t ht => (e t ⟨ht.1.le,ht.2⟩).symm)
  have j := vary_child (B:=B) (U:=fun t y => U t (x+s*y)-U 0 (x+s*y))
    (g:=fun y => H (x+s*y)) (heat_light_one b s x) z
    (fun t ht => h t ⟨ht.1.le,ht.2⟩) (fun t ht => by
      obtain ⟨_,u⟩ := a.finite t ⟨ht.1.le,ht.2⟩
      exact (heat_light_one u _ _).1.sub (heat_light_one b _ _).1)
    (fun t ht y => a.uniform t ⟨ht.1.le,ht.2⟩ _) (fun y => segment_slope_iff.mp (a.tangent _))
  have k := segment_slope_iff.mp
    ((cell_segment_variation b (m 0) (m 1) s x).hasDerivWithinAt)
  simp only [sub_zero,one_mul,zero_mul,add_zero] at k
  apply segment_slope_iff.mpr
  apply (k.add j).congr'
  filter_upwards [positive_small] with t ht
  have ht' : t ∈ Set.Icc (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  obtain ⟨_,v⟩ := a.finite t ht'
  have u := tilt_difference (heat_light_one v s x) (heat_light_one b s x) (m t)
  rw [draw_heat v.1,draw_heat b.1] at u
  rw [← e t ht',← u,← add_div]
  ring

theorem moving_step (a : movingHeat U H B)
    (e : ∀ t ∈ Set.Icc (0:ℝ) 1, m t = (1-t)*m 0 + t*m 1)
    (h : ∀ t ∈ Set.Icc (0:ℝ) 1, m t ∈ Set.Icc (0:ℝ) 1) (s : ℝ) :
    movingHeat (fun t => massStep (m t) s (U t))
      (cellRead (U 0) H (m 0) (m 1) s) (B+cellBudget s) := by
  obtain ⟨_,b⟩ := a.finite 0 ⟨le_rfl,zero_le_one⟩
  have v := h 0 ⟨le_rfl,zero_le_one⟩
  have u := h 1 ⟨zero_le_one,le_rfl⟩
  refine ⟨fun t ht => ?_,heat_unit b a.slope v.1 _,fun t ht x => ?_,cell_chain a e h s⟩
  · obtain ⟨_,g⟩ := a.finite t ht
    exact ⟨_,heat_step_bound g s (h t ht).1⟩
  obtain ⟨_,g⟩ := a.finite t ht
  have j := h t ht
  have f (y) := abs_le.mp (a.uniform t ht y)
  have f₁ := step_shift_order (x:=x) (y:=x) (s:=s) (E:=B*t)
    g b j.1 le_rfl (fun z => by linarith [f (x+s*z)])
  have f₂ := step_shift_order (x:=x) (y:=x) (s:=s) (E:=B*t)
    b g j.1 le_rfl (fun z => by linarith [f (x+s*z)])
  have c : |m t-m 0| ≤ t := by
    rw [e t ht]
    rw [abs_le];constructor <;> nlinarith [ht.1,v.1,v.2,u.1,u.2]
  have p := (cell_budget b a.slope v j s x).trans
    (mul_le_mul_of_nonneg_left c (cell_budget_nonneg s))
  rw [abs_le] at p ⊢
  constructor <;> linarith

-- REPORTS
end SK
end
end
#check SK.cell_chain
#print axioms SK.cell_chain
#check SK.moving_step
#print axioms SK.moving_step

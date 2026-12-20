module
public import SKTTangentCell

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


variable {σ ε R K L Y J : ℝ}

variable {W : massPath}

theorem mean_bound (h : Tame g) (v : ∀ x, 0 ≤ f x) (j : ∀ x, f x ≤ 1 + a*g x + B) :
    (∫ x, f x ∂μ) ≤ 1 + a*(∫ x, g x ∂μ) + B := by
  have i := (tame_int (μ:=μ) h).const_mul a
  refine (integral_mono_of_nonneg (Eventually.of_forall v)
    (((integrable_const (1:ℝ)).add i).add (integrable_const B)) (Eventually.of_forall j)).trans_eq ?_
  rw [integral_add' ((integrable_const (1:ℝ)).add i) (integrable_const B),
    integral_add' (integrable_const _) i]
  simp [integral_const_mul]

theorem signed_tower (o : shortStep s t ε B) (q : σ = 1 ∨ σ = -1)
    (h : controlledLog C F) (j : unitSlope F) (a : heatSmooth F) (b : affineMass W)
    (l : ℕ) (c : (l:ℝ)*cellBudget s ≤ B) (x : ℝ) :
    Real.exp (2*σ*(heatTower (W t) (fun _ => s) l F x-heatTower (W 0) (fun _ => s) l F x)) ≤
      1+2*σ*t*clockTower F s l W x + (l:ℝ)*(flowLoss B*ε*t*s^2) := by
  induction l generalizing W x with
  | zero => simp [heatTower,clockTower]
  | succ l ih =>
    have t0 := o.start
    have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨t0,by linarith [o.half]⟩
    let G := heatTower (shiftSeq (W 0)) (fun _ => s) l F
    let H := heatTower (shiftSeq (W t)) (fun _ => s) l F
    obtain ⟨_,e,i,v⟩ := downstream h j a b s l
    have m := affine_down b
    have w := moving_tower h j s (shiftMassPath W) m.1 m.2 l
    obtain ⟨_,y⟩ := w.finite t ht
    have f := (moving_tower h j s W b.1 b.2 (l+1)).uniform t ht x
    rw [heat_from_left,heat_from_left] at f ⊢
    have c' : (l:ℝ)*cellBudget s ≤ B := by push_cast at c; linarith [cell_budget_nonneg s]
    have p := signed_step (G:=H) o q (b.2 0 0 ⟨le_rfl,zero_le_one⟩)
      (b.2 0 1 ⟨zero_le_one,le_rfl⟩) (b.1 0 t ht) e i v y
      (fun z => (w.uniform t ht z).trans (mul_le_mul_of_nonneg_right c' t0)) x
      (f.trans (mul_le_mul_of_nonneg_right c t0))
    have := heat_draw_prob e (W 0 0) s x
    obtain ⟨z,r⟩ := clock_tame h j a m s l
    have u := mean_bound (μ:=heatDraw G (W 0 0) s x)
      (g:=fun y => clockTower F s l (shiftMassPath W) (x+s*y))
      (f:=fun y => Real.exp (2*σ*(H (x+s*y)-G (x+s*y))))
      (a:=2*σ*t) (B:=(l:ℝ)*(flowLoss B*ε*t*s^2))
      ⟨z.comp (measurable_const.add (measurable_const.mul measurable_id)),_,fun _ => r _⟩
      (fun _ => (Real.exp_pos _).le) (fun y => ih m c' (x+s*y))
    refine p.trans ((add_le_add_left u _).trans_eq ?_)
    change _ = 1+2*σ*t*(clockCell G s (W 0 0) (W 1 0) x +
      ∫ y, clockTower F s l (shiftMassPath W) (x+s*y) ∂heatDraw G (W 0 0) s x) + _
    unfold G
    push_cast
    ring

-- REPORTS
end SK
end
end
#check SK.mean_bound
#print axioms SK.mean_bound
#check SK.signed_tower
#print axioms SK.signed_tower

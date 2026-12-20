module
public import SKFTight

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


variable [IsProbabilityMeasure α] {i j φ : ℕ → ℕ} {L : ℝ}

def prefixInsert (Γ β : ℝ) (X : Kern) (α : Measure ↥Band) (k i : ℕ) (G : ℝ → ℝ) :=
  prefixPrice β α k i (fun x => trailing Γ β X α k i x + G x) - numeratorSteps Γ β X α k

theorem prefixInsert_bounds (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) {k i : ℕ}
    (a : i ≤ k+1) (b : Tame F) (v : d ≠ 0) :
    d * (∫ y, F y ∂(forwardGrid hg hb X α k i).toMeasure) ≤
      prefixInsert Γ β X α k i (fun x => d * F x) ∧
    prefixInsert Γ β X α k i (fun x => d * F x) ≤
      d * freeMoment (forwardGrid hg hb X α k i).toMeasure F d := by
  obtain ⟨_,h⟩ := trailing_control (α:=α) hg hb X k i
  have e := march_insert h (tame_mul (tame_const d) b) (slab_unit (α:=α) k) (width β k) i
  dsimp only at e
  have q : heatTower (slabMass α k) (fun _ => width β k) i (trailing Γ β X α k i) 0 =
      numeratorSteps Γ β X α k := congrFun (suffix_full _ _ _ a) 0
  rw [q,integral_const_mul] at e
  refine ⟨e.1,Real.exp_le_exp.mp ?_⟩
  rw [freeMoment,logDraw,if_neg v,mul_div_cancel₀ _ v,
    Real.exp_log (integral_exp_pos ((tame_light _ b).2 _))]
  exact e.2

theorem prefixInsert_cross (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (g : Tame G)
    (b : bend G L) (u : tracks i t) (v : tracks j t) (p : Tendsto φ atTop atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, prefixInsert Γ β X α k (i k) G <
      prefixInsert Γ β X α (φ k) (j (φ k)) G + ε := by
  have z := u.2.sub (v.2.comp p)
  rw [sub_self] at z
  have l := (((z.mul_const (β^2)).abs).sqrt).const_mul (1+L)
  rw [zero_mul,abs_zero,Real.sqrt_zero,mul_zero] at l
  have y := modulus_null l
  have a := modulus_null (show Tendsto (fun k => (1+L)*width β k) atTop (𝓝 0) by
    simpa only [mul_zero,width] using (cell_vanish β).const_mul (1+L))
  have x := numerator_continuum hg hb X α
  have m := (x.comp p).sub x
  rw [sub_self] at m
  have r : 0 < ε/8 := by positivity
  filter_upwards [y.eventually_lt_const r,a.eventually_lt_const r,m.eventually_lt_const r,
    trailing_uniform (α:=α) hg hb X u r,p.eventually (trailing_uniform (α:=α) hg hb X v r)]
    with k h₁ h₂ h₃ h₄ h₅
  obtain ⟨_,q⟩ := trailing_control (α:=α) hg hb X k (i k)
  obtain ⟨_,q'⟩ := trailing_control (α:=α) hg hb X (φ k) (j (φ k))
  obtain ⟨_,f⟩ := perturb_control q g
  obtain ⟨_,f'⟩ := perturb_control q' g
  have o := square_unit (heat_square (trailing_spatial (α:=α) hg hb X k (i k)).smooth)
  have w : bend (fun x => trailing Γ β X α k (i k) x + G x) (1+L) := by
    intro x y
    linarith [o x y,b x y]
  have c := prefix_cross (α:=α) f w β k (i k) (φ k) (j (φ k))
  have d := tower_le (w:=slabMass α (φ k)) f f' (fun _ => measureReal_nonneg)
    (fun _ => le_rfl) (fun _ => width β (φ k)) (j (φ k)) (E:=ε/4)
    (fun x => by linarith [(abs_lt.mp (h₄ x)).2,(abs_lt.mp (h₅ x)).1]) 0
  unfold prefixInsert prefixPrice
  unfold prefixPrice at c
  simp only [Function.comp_apply] at h₁ h₃
  linarith only [c,d,h₁,h₂,h₃,hε]
-- REPORTS
end SK
end
end
#check SK.prefixInsert_bounds
#print axioms SK.prefixInsert_bounds
#check SK.prefixInsert_cross
#print axioms SK.prefixInsert_cross

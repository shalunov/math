module
public import SKFEntropy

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


theorem outside_cost (h : controlledLog C F) (j : unitSlope F) (p : inMass w)
    (s : ℝ) (i : ℕ) {t : ℝ} (e : t^2 = (i:ℝ)*s^2) (R : ℝ) :
    R * (march w s i F).real (Set.Icc (-R) R)ᶜ ≤ heatModulus (2*t)+heatModulus t := by
  let S := (Set.Icc (-R) R)ᶜ
  let H : ℝ → ℝ := S.indicator (fun _ => R)
  have m : MeasurableSet S := measurableSet_Icc.compl
  have a : Tame H := by
    refine ⟨measurable_const.indicator m,|R|,fun x => ?_⟩
    by_cases u : x ∈ S <;> simp [H,u]
  have b (x) : H x ≤ |x| := by
    by_cases u : x ∈ S
    · rw [show H x = R from Set.indicator_of_mem u _]
      exact le_of_not_ge (fun y => u (abs_le.mp y))
    simp [H,u]
  obtain ⟨_,l⟩ := perturb_control h a
  have v := (march_insert h a p s i).1
  have r : (∫ x, H x ∂march w s i F) = R*(march w s i F).real S := by
    rw [integral_indicator m,setIntegral_const,smul_eq_mul,mul_comm]
  rw [r] at v
  have q := tower_le (w:=w) (v:=fun _ => 1) l l (fun _ => (p _).1) (fun _ => (p _).2)
    (fun _ => s) i (E:=0) (fun _ => le_add_of_nonneg_right le_rfl) 0
  rw [block_whole l zero_le_one _ (fun _ _ => rfl) e,add_zero] at q
  have u : massStep 1 t (fun y => F y + H y) 0 ≤ F 0 + heatModulus (2*t) := by
    unfold heatModulus
    rw [←Real.exp_le_exp,Real.exp_add]
    have f := step_mgf l t 0 (d:=1) one_ne_zero
    have g := step_mgf abs_control (2*t) 0 (d:=1) one_ne_zero
    rw [one_mul] at f g
    rw [f,g,←integral_const_mul]
    apply integral_mono ((heat_light_one l t 0).2 1)
      (((heat_light_one abs_control (2*t) 0).2 1).const_mul _)
    intro y
    dsimp only
    rw [←Real.exp_add,Real.exp_le_exp,one_mul,one_mul,zero_add,zero_add,mul_assoc,abs_mul (2:ℝ),
      abs_of_pos (by norm_num : (0:ℝ)<2)]
    have o := j (t*y) 0
    rw [sub_zero] at o
    linarith [b (t*y)]
  have y := bend_steps h (one_bend j) p i e 0
  rw [one_mul] at y
  exact v.trans (by linarith only [u,q,(abs_le.mp y).1])

variable [IsProbabilityMeasure α]
def forwardGrid (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) (α : Measure ↥Band) (k i : ℕ) :
    ProbabilityMeasure ℝ :=
  ⟨march (slabMass α k) (width β k) i (trailing Γ β X α k i),by
    obtain ⟨_,h⟩ := trailing_control (α:=α) hg hb X k i
    exact march_prob h (fun _ => measureReal_nonneg) _ _⟩

theorem width_variance (β : ℝ) (k i : ℕ) :
    (Real.sqrt (level k i * β^2))^2 = (i:ℝ)*(width β k)^2 := by
  unfold width level
  rw [Real.sq_sqrt (by positivity),div_pow,Real.sq_sqrt (by positivity)]
  ring

theorem grid_tail (hg : 0 ≤ Γ) (hb : 0 < β) (X : Kern) {i k : ℕ} (u : i ≤ k+1) (R : ℝ) :
    R * (forwardGrid hg hb X α k i).toMeasure.real (Set.Icc (-R) R)ᶜ ≤
      heatModulus (2*β)+heatModulus β := by
  obtain ⟨_,h⟩ := trailing_control (α:=α) hg hb X k i
  have v := square_unit (heat_square (trailing_spatial (α:=α) hg hb X k i).smooth)
  have g : |Real.sqrt (level k i * β^2)| ≤ |β| := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _),←Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (mul_le_of_le_one_left (sq_nonneg _)
      ((level_mono k u).trans_eq (level_top _)))
  exact (outside_cost h v (slab_unit (α:=α) k) _ _ (width_variance β k i) R).trans
    (add_le_add (modulus_le (by rw [abs_mul,abs_mul];gcongr)) (modulus_le g))

-- REPORTS
end SK
end
end
#check SK.outside_cost
#print axioms SK.outside_cost
#check SK.width_variance
#print axioms SK.width_variance
#check SK.grid_tail
#print axioms SK.grid_tail

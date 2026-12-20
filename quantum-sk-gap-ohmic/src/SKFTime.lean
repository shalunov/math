module
public import SKFScale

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


variable [IsProbabilityMeasure α]
def movingValue (β : ℝ) (α : Measure ↥Band) (F : ℝ → ℝ) (t : ℝ) :=
  continuumHeat (flowScale β t) (rescaledLaw t α) F

theorem time_one_side (h : controlledLog C F) (j : unitSlope F)
    (β : ℝ) (k : ℕ) (p : t < 1) (q : s < 1)
    (e : |t-s| < (1-s)/((k:ℝ)+1)) (x : ℝ) :
    movingValue β α F t x ≤ movingValue β α F s x +
      2*heatModulus (width (flowScale β s) k) +
      (↑(k+1:ℕ):ℝ)*heatModulus (Real.sqrt
        |(width (flowScale β t) k)^2-(width (flowScale β s) k)^2|) +
      2*heatModulus (width (flowScale β t) k) := by
  let w := slabMass (rescaledLaw t α) k
  let v := slabMass (rescaledLaw s α) k
  let r := width (flowScale β t) k
  let u := width (flowScale β s) k
  have a (i) : 0 ≤ w i := measureReal_nonneg
  refine (continuum_bounds h j _ _ x k).1.trans ?_
  apply (delay_price h j a (fun _ => measureReal_le_one) (k+1) r x).trans
  apply add_le_add_left
  have b := tower_le h h (delay_nn a) (nearby_delay (α:=α) k p q e)
    (fun _ => r) (k+1) (E:=0) (fun _ => le_add_of_nonneg_right le_rfl) x
  rw [add_zero] at b
  exact b.trans ((tower_scales h j (w:=v) (slab_unit k) r u x _).trans
    (add_le_add_left (continuum_bounds h j _ _ x k).2 _))

theorem moving_end (h : controlledLog C F) (j : unitSlope F) (β t x : ℝ) :
    |movingValue β α F t x - F x| ≤ heatModulus (flowScale β t) := by
  apply le_of_tendsto (((continuum_limit h j (flowScale β t) (rescaledLaw t α) x).sub_const _).abs)
  filter_upwards with k
  have e : (flowScale β t)^2 = (↑(k+1:ℕ):ℝ)*(width (flowScale β t) k)^2 := by
    unfold width
    rw [div_pow,Real.sq_sqrt (by positivity)];push_cast;field_simp
  have v := bend_steps (w:=slabMass (rescaledLaw t α) k) h (one_bend j) (slab_unit _) (k+1) e x
  rw [one_mul] at v
  exact v

theorem moving_close (h : controlledLog C F) (j : unitSlope F) (β : ℝ)
    {r : ℕ → ℝ} (e : Tendsto r atTop (𝓝 t)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x, |movingValue β α F (r n) x - movingValue β α F t x| < ε := by
  have z : Tendsto (fun n => flowScale β (r n)) atTop (𝓝 (flowScale β t)) :=
    ((e.const_sub 1).const_mul _).sqrt
  by_cases p : t < 1
  · obtain ⟨B,b⟩ := z.abs.bddAbove_range
    obtain ⟨k,u⟩ := ((modulus_vanish B).eventually (gt_mem_nhds (by positivity : 0 < ε/3))).exists
    have a (n) : |flowScale β (r n)| ≤ B := b ⟨n,rfl⟩
    have c {y} (v : |flowScale β y| ≤ B) : 2*heatModulus (width (flowScale β y) k) < ε/3 := by
      apply lt_of_le_of_lt _ u
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply modulus_le
      rw [width,abs_div,abs_div]
      exact div_le_div_of_nonneg_right (v.trans (le_abs_self _)) (abs_nonneg _)
    have l := (z.div_const (Real.sqrt ((k:ℝ)+1))).pow 2
    have v := ((l.sub_const ((width (flowScale β t) k)^2)).abs).sqrt
    change Tendsto (fun n => Real.sqrt |width (flowScale β (r n)) k ^ 2 -
      width (flowScale β t) k ^ 2|) atTop
      (𝓝 (Real.sqrt |width (flowScale β t) k ^ 2 - width (flowScale β t) k ^ 2|)) at v
    rw [sub_self,abs_zero,Real.sqrt_zero] at v
    have m := (modulus_null v).const_mul (↑(k+1:ℕ):ℝ)
    rw [mul_zero] at m
    have o := (e.sub_const t).abs
    rw [sub_self,abs_zero] at o
    have y : (0:ℝ) < (1-t)/((k:ℝ)+1) := div_pos (by linarith) (by positivity)
    have e' := ((e.const_sub 1).div_const ((k:ℝ)+1)).sub o
    rw [sub_zero] at e'
    filter_upwards [e.eventually (gt_mem_nhds p),o.eventually (gt_mem_nhds y),
      e'.eventually (lt_mem_nhds y),
      m.eventually (gt_mem_nhds (by positivity : 0 < ε/3))] with n hn hn' hn'' hm x
    have g := time_one_side (α:=α) h j β k hn p hn' x
    have f := time_one_side (α:=α) h j β k p hn (by rw [abs_sub_comm];exact sub_pos.mp hn'') x
    rw [abs_sub_comm (width _ _ ^ 2)] at f
    rw [abs_lt]
    constructor <;> linarith only [c (a n),c (le_of_tendsto z.abs (Eventually.of_forall a)),hm,g,f]
  have u : flowScale β t = 0 := Real.sqrt_eq_zero_of_nonpos
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith))
  rw [u] at z
  filter_upwards [(modulus_null z).eventually (gt_mem_nhds he)] with n hn x
  have m := moving_end (α:=α) h j β t x
  rw [u,heatModulus,step_zero,abs_zero,abs_nonpos_iff,sub_eq_zero] at m
  rw [m]
  exact (moving_end h j β _ _).trans_lt hn
-- REPORTS
end SK
end
end
#check SK.time_one_side
#print axioms SK.time_one_side
#check SK.moving_end
#print axioms SK.moving_end
#check SK.moving_close
#print axioms SK.moving_close

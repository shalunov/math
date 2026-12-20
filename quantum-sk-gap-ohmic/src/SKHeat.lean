module
public import SKThermalStrip

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Micro WardSpectral Finset Set
open scoped ENNReal NNReal Matrix.Norms.Operator
namespace SK

variable {n : ℕ}
open Complex Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι] {A : Mat ι} (F : Frame A)

include F in
theorem merge_heat {a b : ℂ} {U : Mat ι} {R : ℝ} (B : Mat ι) (ha : a.re ≤ 0)
    (hb : b.re ≤ 0) (hu : star U * U = 1)
    (h : ∀ X Y : Mat ι, star X * X = 1 → star Y * Y = 1 →
      ‖trace (energyExp A (a+b) * X * B * Y)‖ ≤ R) :
    ‖trace (energyExp A a * U * energyExp A b * B)‖ ≤ R := by
  have e := strip_pair F U B (a+b) a (R := R)
    (by rw [add_re];linarith) ha
  rw [show a+b-a = b by ring] at e
  apply e
  · intro z hz
    have q := h (energyExp A (z-(a+b)) * U * energyExp A (a+b-z)) 1
      (iso_mul (iso_mul (phase_iso F (by simp [hz])) hu)
        (phase_iso F (by simp [hz]))) (by simp)
    rw [mul_one,← Matrix.mul_assoc,← Matrix.mul_assoc,energy_join,
      show a+b+(z-(a+b))=z by ring] at q
    exact q
  · intro z hz
    have q := h (energyExp A (-z)) (energyExp A z * U)
      (phase_iso F (by simp [hz])) (iso_mul (phase_iso F hz) hu)
    rw [energy_join,← sub_eq_add_neg,trace_mul_comm (energyExp A (a+b-z) * _)] at q
    simpa only [Matrix.mul_assoc] using q

noncomputable def wordM (A : Mat ι) : List (ℂ × Mat ι) → Mat ι
  | [] => 1
  | (z,U)::m => energyExp A z * U * wordM A m

noncomputable def heat : List (ℂ × Mat ι) → ℝ
  | [] => 0
  | (z,_)::m => z.re + heat m

noncomputable def legalHeat : List (ℂ × Mat ι) → Prop
  | [] => True
  | (z,U)::m => z.re ≤ 0 ∧ star U * U = 1 ∧ legalHeat m

include F in
theorem thermal_word {β : ℝ} (m : List (ℂ × Mat ι)) {z : ℂ} {U V : Mat ι}
    (hz : z.re ≤ 0) (hu : star U * U = 1) (hv : star V * V = 1)
    (hm : legalHeat m) (he : z.re + heat m = -β) :
    ‖trace (energyExp A z * U * wordM A m * V)‖ ≤ partition F β := by
  induction m generalizing z U V with
  | nil =>
    rw [wordM,mul_one,Matrix.mul_assoc]
    exact one_hot F (by simpa [heat] using he) (iso_mul hu hv)
  | cons a m ih =>
    obtain ⟨w,W⟩ := a
    rw [legalHeat] at hm
    rw [heat] at he
    rw [wordM,show energyExp A z * U * (energyExp A w * W * wordM A m) * V =
      energyExp A z * U * energyExp A w * (W * wordM A m * V) by simp only [Matrix.mul_assoc]]
    apply merge_heat F _ hz hm.1 hu
    intro X Y hX hY
    have q := ih (z := z+w) (U := X*W) (V := V*Y)
      (by rw [add_re]; exact add_nonpos hz hm.1)
      (iso_mul hX hm.2.1) (iso_mul hv hY) hm.2.2 (by rw [add_re,add_assoc];exact he)
    simpa only [Matrix.mul_assoc] using q

theorem Z_iso (i : Fin n) : star (Z i) * Z i = 1 := by rw [Z_star,Z_sq]

theorem four_strip (d : Cube n → ℝ) (Γ : ℝ) (i j l r : Fin n)
    {u v w β : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w)
    {z : ℂ} (hz : 0 ≤ z.im) (hs : z.im*(u+v+w) ≤ β) :
    ‖four d Γ β i j l r u v w z‖ ≤ 1 := by
  have ee (a : ℝ) : (I*z*a).re = -(z.im*a) := by simp
  have e0 : (-(β + I*z*(u+v+w))).re = -(β - z.im*(u+v+w)) := by
    simp [sub_eq_add_neg]
  have h := thermal_word (basis d Γ) (β := β)
    [(I*z*u,Z j),(I*z*v,Z l),(I*z*w,Z r)] (z := -(β+I*z*(u+v+w))) (V := 1)
    (by rw [e0];linarith) (Z_iso i) (by simp)
    (by simp only [legalHeat,ee,Z_iso,and_true,true_and]; exact
      ⟨neg_nonpos.mpr (mul_nonneg hz hu),neg_nonpos.mpr (mul_nonneg hz hv),
        neg_nonpos.mpr (mul_nonneg hz hw)⟩)
    (by simp only [heat,e0,ee]; ring)
  rw [four,norm_div,Complex.norm_real,Real.norm_of_nonneg (partition_pos _ _).le]
  apply (div_le_one (partition_pos _ _)).mpr
  simpa only [wordM,mul_one,Matrix.mul_assoc] using h

theorem placement_strip (d : Cube n → ℝ) (Γ : ℝ) (i j : Fin n)
    {h a β : ℝ} (hh : 0 ≤ h) (ha : 0 ≤ a) {z : ℂ} (hz : 0 ≤ z.im)
    (hs : z.im*(h+a) ≤ β) :
    ‖placed d Γ β h a i j z‖ ≤ 1 := by
  unfold placed
  split
  · apply four_strip d Γ _ _ _ _ hh (by linarith) hh hz
    rwa [show h+(a-h)+h=h+a by ring]
  · apply four_strip d Γ _ _ _ _ ha (by linarith) ha hz
    rwa [show a+(h-a)+a=h+a by ring]

-- REPORTS
end SK
end
end
#check SK.merge_heat
#print axioms SK.merge_heat
#check SK.thermal_word
#print axioms SK.thermal_word
#check SK.Z_iso
#print axioms SK.Z_iso
#check SK.four_strip
#print axioms SK.four_strip
#check SK.placement_strip
#print axioms SK.placement_strip

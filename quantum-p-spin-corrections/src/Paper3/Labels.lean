module

public import Paper3.Flat
@[expose] public section

noncomputable section
open MeasureTheory Finset
namespace Paper3
namespace Labels
variable {n : ℕ} {ι : Type} [Fintype ι]
def multiplicity (c : ι → Fin n) : Profile n :=
  fun i => ∑ a, if c a = i then 1 else 0
def parity (y : Spin n) (d : Profile n) : Spin n :=
  fun i => xor (y i) (decide (d i % 2 = 1))
def finalSpin (c : ι → Fin n) (y : Spin n) := parity y (multiplicity c)
def atTime (c : ι → Fin n) (y : Spin n) (u : ι → ℝ) (t : ℝ) : Spin n :=
  parity y fun i => ∑ a, if c a = i ∧ u a ≤ t then 1 else 0
theorem at_end (c : ι → Fin n) (y : Spin n) (u : ι → ℝ) (t : ℝ) (ht : ∀ a, u a ≤ t) :
    atTime c y u t = finalSpin c y := by simp only [atTime,ht,and_true]; rfl

theorem at_meas (c : ι → Fin n) (y : Spin n) :
    Measurable (fun z : (ι → ℝ) × ℝ => atTime c y z.1 z.2) := by
  apply measurable_pi_iff.mpr
  intro i
  apply (measurable_of_countable (fun k : ℕ => xor (y i) (decide (k % 2 = 1)))).comp
    (f:=fun z : (ι → ℝ) × ℝ => ∑ a, if c a = i ∧ z.1 a ≤ z.2 then 1 else 0)
  apply Finset.measurable_sum
  intro a _
  by_cases h : c a = i
  · simp only [h,true_and]
    exact Measurable.ite (measurableSet_le measurable_fst.eval measurable_snd)
      measurable_const measurable_const
  · simp [h]

def work (V : Spin n → ℝ) (c : ι → Fin n) (y : Spin n) (L : ℝ) (u : ι → ℝ) :=
  ∫ t in Set.Icc (0:ℝ) L, V (atTime c y u t)
theorem work_meas (V : Spin n → ℝ) (c : ι → Fin n) (y : Spin n) (L : ℝ) :
    Measurable (work V c y L) :=
  (((measurable_of_countable V).comp (at_meas c y)).stronglyMeasurable.integral_prod_right'
    (ν:=volume.restrict (Set.Icc (0:ℝ) L))).measurable
theorem work_exp_int (V : Spin n → ℝ) (c : ι → Fin n) (y : Spin n) {L : ℝ} (hL : 0 ≤ L) :
    Integrable (fun u => Real.exp (work V c y L u)) (Latest.rect ι L) := by
  have : IsFiniteMeasure (Latest.rect ι L) := by unfold Latest.rect; infer_instance
  apply Integrable.of_bound (work_meas V c y L).exp.aestronglyMeasurable (Real.exp (‖V‖*L))
  apply ae_of_all
  intro u
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp]
  have h := norm_integral_le_of_norm_le_const
    (μ:=volume.restrict (Set.Icc (0:ℝ) L)) (f:=fun t => V (atTime c y u t))
    (Filter.Eventually.of_forall fun t => norm_le_pi_norm V (atTime c y u t))
  apply (le_abs_self _).trans
  simpa [work,Measure.real,Real.volume_Icc,hL] using h

variable [LinearOrder ι]
abbrev LeftOver (a : ι) := {j : ι // j ≠ a}
def omitOne (a : ι) (u : ι → ℝ) (j : LeftOver a) := u j
def fewer (a : ι) (c : ι → Fin n) (j : LeftOver a) := c j
theorem erase_mem (a : ι) (j : ι) : j ∈ univ.erase a ↔ j ≠ a := by simp

theorem multiplicity_remove (c : ι → Fin n) (a : ι) (i : Fin n) :
    multiplicity c i = multiplicity (fewer a c) i + if c a = i then 1 else 0 := by
  unfold multiplicity
  rw [← sum_erase_add univ _ (mem_univ a),sum_subtype _ (erase_mem a)]
  rfl

theorem final_remove (c : ι → Fin n) (y : Spin n) (a : ι) :
    finalSpin c y = flip (c a) (finalSpin (fewer a c) y) := by
  funext i
  unfold finalSpin parity flip
  rw [multiplicity_remove c a]
  by_cases hi : c a = i
  · subst i
    dsimp only
    generalize multiplicity (fewer a c) (c a) = m
    rcases Nat.even_or_odd m with h|h
    · have he := Nat.even_iff.mp h
      have ho : (m+1)%2 = 1 := by omega
      simp [ho,he]
    · have ho := Nat.odd_iff.mp h
      have he : (m+1)%2 = 0 := by omega
      simp [ho,he]
  · simp [hi,Ne.symm hi]

theorem before_last (c : ι → Fin n) (y : Spin n) (a : ι) (u : ι → ℝ) {s t : ℝ}
    (ht : t < s) :
    atTime c y (Function.update u a s) t = atTime (fewer a c) y (omitOne a u) t := by
  unfold atTime
  congr 1
  funext i
  rw [← sum_erase_add univ _ (mem_univ a),sum_subtype _ (erase_mem a)]
  simp only [Function.update_self,not_le.mpr ht,and_false,if_false,add_zero]
  apply sum_congr rfl
  intro j _
  rw [Function.update_of_ne j.property]
  rfl

omit [Fintype ι] [LinearOrder ι] in
theorem omit_meas (a : ι) : Measurable (omitOne a) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

theorem omit_law (a : ι) (s : ℝ) :
    (Latest.rest s a).map (omitOne a) = Latest.rect (LeftOver a) s := by
  symm
  apply Measure.pi_eq
  intro B hB
  rw [Measure.map_apply (omit_meas a) (MeasurableSet.univ_pi hB)]
  let D : ι → Set ℝ := fun j => if h : j ≠ a then B ⟨j,h⟩ else Set.univ
  have hp : omitOne a ⁻¹' Set.univ.pi B = Set.univ.pi D := by
    ext u; simp only [Set.mem_preimage,Set.mem_univ_pi,omitOne,D]
    constructor
    · intro h j; split
      next hn => exact h ⟨j,hn⟩
      next => trivial
    · intro h j; simpa [j.property] using h j.val
  rw [hp,Latest.rest,Measure.pi_pi,← prod_erase_mul univ _ (mem_univ a),
    prod_subtype _ (erase_mem a)]
  have h : Latest.hole s a a (D a) = 1 := by simp [Latest.hole,D]
  rw [h,mul_one]
  apply prod_congr rfl
  intro j _
  simp [Latest.hole,D,j.property]
end Labels
end Paper3

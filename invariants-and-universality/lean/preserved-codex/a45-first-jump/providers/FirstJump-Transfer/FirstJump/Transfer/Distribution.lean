import FirstJump.Transfer.Windows
import JPCube
import Mathlib.MeasureTheory.Measure.Real

namespace FirstJump.Transfer
open Set MeasureTheory Filter
open InvariantsUniversality.JPCube
open scoped ENNReal Topology
noncomputable section

/-- The cylinder code and the scalar it represents. These hypotheses will be
instantiated by the monograph's binary expansion in the tape module. -/
structure PrefixData (v : Cantor → ℝ) (num : Cantor → ℕ → ℕ) : Prop where
  range : ∀ y, v y ∈ Icc 0 1
  meas : Measurable v
  bounds : ∀ y n, (num y n : ℝ) ≤ v y * 2^n ∧ v y * 2^n ≤ (num y n : ℝ) + 1
  z : ∀ y, num y 0 = 0
  next : ∀ y n, num y (n+1) = 2 * num y n + (y n).toNat
  mass : ∀ y n, fairHaar.real (PiNat.cylinder y n) = ((2:ℝ)^n)⁻¹

variable {v : Cantor → ℝ} {num : Cantor → ℕ → ℕ}

namespace PrefixData
variable (D : PrefixData v num)

include D
theorem eq_iff {y z : Cantor} {n : ℕ} :
    num y n = num z n ↔ y ∈ PiNat.cylinder z n := by
  rw [PiNat.mem_cylinder_iff]
  induction n with
  | zero => simp [D.z]
  | succ n ih =>
    rw [D.next,D.next]
    have b : (y n).toNat < 2 := by cases y n <;> decide
    have d : (z n).toNat < 2 := by cases z n <;> decide
    constructor
    · intro e i hi
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h|rfl
      · exact ih.mp (by omega) i h
      have a : (y i).toNat = (z i).toNat := by omega
      cases h1 : y i <;> cases h2 : z i <;> simp_all
    · intro e
      rw [ih.mpr (fun i hi => e i (by omega)),e n n.lt_succ_self]

theorem realize (n k : ℕ) (hk : k < 2^n) : ∃ y, num y n = k := by
  induction n generalizing k with
  | zero => exact ⟨fun _ => false,by rw [D.z]; simp at hk; omega⟩
  | succ n ih =>
    rw [pow_succ] at hk
    obtain ⟨y,hy⟩ := ih (k/2) (by omega)
    let z : Cantor := Function.update y n (decide (k % 2 = 1))
    have eq : num z n = num y n := D.eq_iff.mpr (PiNat.mem_cylinder_iff.mpr fun i hi =>
      Function.update_of_ne hi.ne _ _)
    refine ⟨z,?_⟩
    rw [D.next,eq,hy]
    simp only [z,Function.update_self]
    by_cases h : k % 2 = 1 <;> simp [h] <;> omega

theorem cell_count (n k : ℕ) (hk : k ≤ 2^n) :
    fairHaar.real {y | num y n < k} = (k:ℝ) / 2^n := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨y,hy⟩ := D.realize n k hk
    have eq : {z | num z n < k+1} = {z | num z n < k} ∪ PiNat.cylinder y n := by
      ext z
      simp only [mem_ofPred_eq,mem_union,← D.eq_iff,hy]
      omega
    have dj : Disjoint {z | num z n < k} (PiNat.cylinder y n) := by
      apply disjoint_left.mpr
      intro z hz hu
      exact (show num z n < k from hz).ne ((D.eq_iff.mpr hu).trans hy)
    rw [eq,measureReal_union (μ:=fairHaar) dj (PiNat.isOpen_cylinder (fun _ : ℕ => Bool) y n).measurableSet,
      ih (by omega),D.mass]
    push_cast
    ring

theorem cdf {t : ℝ} (ht : 0 ≤ t) (h1 : t < 1) :
    fairHaar.real (v ⁻¹' Iic t) = t := by
  have h (n : ℕ) :
      |fairHaar.real (v ⁻¹' Iic t) - t| ≤ ((2:ℝ)^n)⁻¹ := by
    let k := ⌊t*2^n⌋₊
    have pp : 0 < (2:ℝ)^n := by positivity
    have low : (k:ℝ) ≤ t * 2^n := Nat.floor_le (mul_nonneg ht pp.le)
    have high : t * 2^n < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have bound : k < 2^n := by
      have e : (k:ℝ) < 2^n := low.trans_lt (by simpa using mul_lt_mul_of_pos_right h1 pp)
      exact_mod_cast e
    have a : {y | num y n < k} ⊆ v ⁻¹' Iic t := by
      intro y hy
      have e : (num y n : ℝ)+1 ≤ k := by exact_mod_cast (show num y n + 1 ≤ k from hy)
      exact (mul_le_mul_iff_left₀ pp).mp (((D.bounds y n).2.trans e).trans low)
    have b : v ⁻¹' Iic t ⊆ {y | num y n < k+1} := by
      intro y hy
      have e : (num y n : ℝ) < (k:ℝ)+1 := (D.bounds y n).1.trans_lt
        ((mul_le_mul_of_nonneg_right (show v y ≤ t from hy) pp.le).trans_lt high)
      exact_mod_cast e
    have ha := measureReal_mono (μ:=fairHaar) a
    have hb := measureReal_mono (μ:=fairHaar) b
    rw [D.cell_count n k bound.le,div_le_iff₀ pp] at ha
    rw [D.cell_count n (k+1) bound,le_div_iff₀ pp] at hb
    push_cast at hb
    rw [abs_le,← one_div,← neg_div,div_le_iff₀ pp,le_div_iff₀ pp]
    constructor <;> linarith
  by_contra ne
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (abs_pos.mpr (sub_ne_zero.mpr ne))
    (by norm_num : (2:ℝ)⁻¹ < 1)
  rw [inv_pow] at hn
  exact hn.not_ge (h n)

theorem law : fairHaar.map v = volume.restrict (Icc 0 1) := by
  apply Measure.ext_of_Iic
  intro t
  rw [Measure.map_apply D.meas measurableSet_Iic,Measure.restrict_apply measurableSet_Iic]
  rcases lt_or_ge t 0 with lt|ht
  · have e : v ⁻¹' Iic t = ∅ := eq_empty_of_forall_notMem fun y h =>
      lt.not_ge ((D.range y).1.trans h)
    have a : Iic t ∩ Icc (0:ℝ) 1 = ∅ := eq_empty_of_forall_notMem fun _ h =>
      lt.not_ge (h.2.1.trans h.1)
    simp [e,a]
  rcases lt_or_ge t 1 with hu|hu
  · have a : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 t := by
      ext y
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans hu.le⟩⟩
    rw [a,Real.volume_Icc,sub_zero]
    conv_rhs => rw [← D.cdf ht hu]
    rw [measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  · have e : v ⁻¹' Iic t = univ := eq_univ_of_forall fun y => (D.range y).2.trans hu
    have a : Iic t ∩ Icc (0:ℝ) 1 = Icc 0 1 := inter_eq_self_of_subset_right
      fun _ h => h.2.trans hu
    simp [e,a,Real.volume_Icc]

theorem source_mass {s : Set ℝ} (h : MeasurableSet s) :
    fairHaar (v ⁻¹' s) = volume (s ∩ Icc 0 1) := by
  rw [← Measure.map_apply D.meas h,D.law,Measure.restrict_apply h]

theorem source_le {s : Set ℝ} (h : MeasurableSet s) :
    fairHaar (v ⁻¹' s) ≤ volume s :=
  (D.source_mass h).trans_le (measure_mono inter_subset_left)

theorem source_interval (q t : ℝ) (hq : 0 ≤ q) (ht : t ≤ 1) :
    fairHaar (v ⁻¹' Ioo q t) = ENNReal.ofReal (t-q) := by
  rw [D.source_mass measurableSet_Ioo,inter_eq_self_of_subset_left
    (show Ioo q t ⊆ Icc (0:ℝ) 1 from fun _ h =>
      ⟨hq.trans h.1.le,h.2.le.trans ht⟩),Real.volume_Ioo]

end PrefixData
end
end FirstJump.Transfer

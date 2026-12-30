import FirstJump.Scalar.Volume
import RR.Binary
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.Real.Irrational

open Set MeasureTheory Filter
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat)
open InvariantsUniversality.Chapter8.ClassHitTests (bitCylinder bitCylinder_isClopen originalFairPrefix844)
open InvariantsUniversality.Chapter8.UltrafilterRepresentation
open InvariantsUniversality.JPCube (fairHaar)
open RR.Binary (num num_eq number bounds)
open scoped ENNReal Classical Topology

namespace FirstJump.Scalar
noncomputable section

def val (w : Tape) : ℝ := (number w).val

theorem val_mem (w : Tape) : val w ∈ Icc (0:ℝ) 1 := (number w).property
@[fun_prop] theorem continuous_val : Continuous val :=
  Real.continuous_ofDigits.comp (continuous_pi fun j =>
    (continuous_of_discreteTopology (f:=RR.Binary.bit)).comp (continuous_apply j))

/-- Borel choice of a binary expansion. At one, use the constant true tape. -/
def expand (b : ℝ) : Tape := if b = 1 then fun _ => true
  else fun i => decide ((Real.digits b 2 i).val = 1)

@[fun_prop] theorem measurable_expand : Measurable expand := by
  apply Measurable.ite (measurableSet_singleton (1:ℝ)) measurable_const
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_of_countable (fun n : ℕ => decide ((Fin.ofNat 2 n).val = 1))).comp
    (measurable_id.mul_const ((2:ℝ)^(i+1))).nat_floor

theorem val_expand {b : ℝ} (hb : b ∈ Icc (0:ℝ) 1) : val (expand b) = b := by
  unfold expand
  split
  · subst b
    exact Real.ofDigits_const_last_eq_one 1
  · rename_i h
    have e : RR.Binary.digits (fun i => decide ((Real.digits b 2 i).val = 1)) =
        Real.digits b 2 := by
      funext i
      change RR.Binary.bit (decide ((Real.digits b 2 i).val = 1)) = Real.digits b 2 i
      generalize Real.digits b 2 i = k
      fin_cases k <;> rfl
    exact (congrArg Real.ofDigits e).trans
      (Real.ofDigits_digits (by decide : 1 < 2) ⟨hb.1,lt_of_le_of_ne hb.2 h⟩)

theorem num_lt_pow (w : Tape) (n : ℕ) : num w n < 2^n := by
  induction n with
  | zero => simp [num]
  | succ n ih =>
    rw [num,pow_succ,tapeNat]
    cases w n <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> omega

theorem prefix_of_num_eq {w z : Tape} {n : ℕ} (h : num w n = num z n) :
    ∀ i < n, w i = z i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [num,num,tapeNat,tapeNat] at h
    have he : num w n = num z n ∧ w n = z n := by
      cases a : w n <;> cases b : z n <;> simp [a,b] at h ⊢ <;> omega
    intro i hi
    rcases Nat.lt_succ_iff.mp hi |>.eq_or_lt with rfl|hlt
    · exact he.2
    · exact ih he.1 i hlt

def lo (w : Tape) (n : ℕ) : ℝ := num w n / (2:ℝ)^n
def hi (w : Tape) (n : ℕ) : ℝ := (num w n + 1) / (2:ℝ)^n

theorem enclosed (w : Tape) (n : ℕ) : val w ∈ Icc (lo w n) (hi w n) :=
  ⟨(div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr (bounds w n).1,
    (le_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr (bounds w n).2⟩

theorem prefix_inside {w z : Tape} {n : ℕ} (h : val w ∈ Ioo (lo z n) (hi z n)) :
    ∀ i < n, w i = z i := by
  apply prefix_of_num_eq
  have u := (div_lt_iff₀ (by positivity : (0:ℝ) < 2^n)).mp h.1
  have v := (lt_div_iff₀ (by positivity : (0:ℝ) < 2^n)).mp h.2
  have a : (num z n:ℝ) < num w n + 1 := u.trans_le (bounds w n).2
  have b : (num w n:ℝ) < num z n + 1 := lt_of_le_of_lt (bounds w n).1 v
  norm_cast at a b
  omega

theorem expansion_unique {w z : Tape} (hir : Irrational (val z)) (e : val w = val z) :
    w = z := by
  funext i
  apply prefix_inside (n:=i+1) _ i (Nat.lt_succ_self _)
  rw [e]
  have a : val z ≠ lo z (i+1) := fun h =>
    hir ⟨(num z (i+1):ℚ) / 2^(i+1), by push_cast; exact h.symm⟩
  have b : val z ≠ hi z (i+1) := fun h =>
    hir ⟨((num z (i+1):ℚ)+1) / 2^(i+1), by push_cast; exact h.symm⟩
  exact ⟨lt_of_le_of_ne (enclosed _ _).1 a.symm,lt_of_le_of_ne (enclosed _ _).2 b⟩

theorem lo_hi_mem (w : Tape) (n : ℕ) :
    0 ≤ lo w n ∧ hi w n ≤ 1 := by
  refine ⟨by unfold lo; positivity, (div_le_iff₀ (by positivity : (0:ℝ) < 2^n)).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast Nat.succ_le_of_lt (num_lt_pow w n)

theorem width (w : Tape) (n : ℕ) : hi w n - lo w n = ((2:ℝ)^n)⁻¹ := by
  rw [hi,lo,← sub_div,add_sub_cancel_left,one_div]

theorem lower_limit (w : Tape) : Tendsto (lo w) atTop (𝓝 (val w)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num : (2:ℝ)⁻¹ < 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (show Tendsto (fun n : ℕ => val w - (2:ℝ)⁻¹ ^ n) _ _ from
      by simpa using (tendsto_const_nhds (x:=val w)).sub h)
    tendsto_const_nhds (fun n => ?_) (fun n => (enclosed w n).1)
  rw [inv_pow,← width w n]
  linarith [(enclosed w n).2]

theorem upper_limit (w : Tape) : Tendsto (hi w) atTop (𝓝 (val w)) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹)
    (by norm_num : (2:ℝ)⁻¹ < 1)
  have e : hi w = fun n => lo w n + (2:ℝ)⁻¹ ^ n := by
    funext n
    rw [inv_pow,← width w n]
    ring
  rw [e]
  simpa using (lower_limit w).add h

theorem expand_preserving : MeasurePreserving expand uniform01 fairHaar := by
  refine ⟨measurable_expand,?_⟩
  apply MeasureTheory.ext_of_generate_finite rawCylinderBank
    ((BorelSpace.measurable_eq : (inferInstance : MeasurableSpace Tape) = borel _).trans
      rawCylinderBank_basis.borel_eq_generateFrom) rawCylinderBank_pi
  · rintro _ ⟨n,a,rfl⟩
    let w := wordExtension a
    have hw (i : Fin n) : w i = a i := by simp [w,wordExtension,i.isLt]
    have hlow : Ioo (lo w n) (hi w n) ⊆ (expand ⁻¹' bitCylinder a) ∩ Icc 0 1 := by
      intro x hx
      have hx' : x ∈ Icc (0:ℝ) 1 :=
        ⟨(lo_hi_mem w n).1.trans hx.1.le,hx.2.le.trans (lo_hi_mem w n).2⟩
      exact ⟨fun i => (prefix_inside (w:=expand x) (z:=w) (n:=n)
        (by rwa [val_expand hx']) i i.isLt).trans (hw i),hx'⟩
    have hupp : (expand ⁻¹' bitCylinder a) ∩ Icc (0:ℝ) 1 ⊆ Icc (lo w n) (hi w n) := by
      rintro x ⟨hx,hx'⟩
      have he : num (expand x) n = num w n :=
        num_eq (fun i hi => (hx ⟨i,hi⟩).trans (hw ⟨i,hi⟩).symm)
      have h := enclosed (expand x) n
      rwa [val_expand hx',lo,hi,he] at h
    rw [Measure.map_apply measurable_expand (bitCylinder_isClopen a).1.measurableSet,
      uniform01,Measure.restrict_apply' measurableSet_Icc,bitCylinder,originalFairPrefix844]
    apply le_antisymm
    · refine (measure_mono hupp).trans_eq ?_
      rw [Real.volume_Icc,width,ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
    · refine le_trans (le_of_eq ?_) (measure_mono hlow)
      rw [Real.volume_Ioo,width,ENNReal.ofReal_inv_of_pos (by positivity),
        ENNReal.ofReal_pow (by norm_num),ENNReal.ofReal_ofNat]
  · rw [Measure.map_apply measurable_expand MeasurableSet.univ,preimage_univ,measure_univ,
      measure_univ]

theorem val_preserving : MeasurePreserving val fairHaar uniform01 := by
  refine ⟨continuous_val.measurable,?_⟩
  rw [← expand_preserving.map_eq,Measure.map_map continuous_val.measurable measurable_expand]
  refine (Measure.map_congr (f:=val ∘ expand) (g:=id) ?_).trans Measure.map_id
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=1))] with x hx
  exact val_expand hx

theorem ae_irrational : ∀ᵐ w ∂fairHaar, Irrational (val w) := by
  rw [ae_iff]
  simp only [Irrational,not_not]
  change fairHaar (val ⁻¹' Set.range ((↑) : ℚ → ℝ)) = 0
  refine le_zero_iff.mp ((val_preserving.measure_preimage_le _).trans ?_)
  exact (Measure.restrict_le_self _).trans_eq ((Set.countable_range _).measure_zero volume)

end
end FirstJump.Scalar

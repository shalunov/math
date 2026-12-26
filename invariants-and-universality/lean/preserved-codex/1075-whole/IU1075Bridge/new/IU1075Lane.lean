import IU1075From1077
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.MetricSpace.PiNat

/-! Binary coordinates of the original unit-interval sample. Right half at
a tie, all ones for 1. The inverse is total and exact on encoded points. -/
namespace IU1075.Lane
open IU1077 MeasureTheory Measure Set Filter Function MeasurableSpace
open scoped unitInterval Classical ENNReal
noncomputable section

def bit (x : I) := if (x : ℝ) < 1/2 then false else true

def rest (x : I) : I :=
  ⟨if (x : ℝ) < 1/2 then 2*x.val else 2*x.val - 1, by
    obtain ⟨h,k⟩ := x.property
    split <;> constructor <;> linarith⟩

def digits (x : I) : ℕ → Bool
  | 0 => bit x
  | n+1 => digits (rest x) n

theorem meas : Measurable digits := by
  have t : MeasurableSet {x : I | (x : ℝ) < 1/2} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  have mr : Measurable rest :=
    (Measurable.ite t (measurable_const.mul measurable_subtype_coe)
      ((measurable_const.mul measurable_subtype_coe).sub measurable_const)).subtype_mk
  apply measurable_pi_iff.mpr
  intro n
  induction n with
  | zero => exact Measurable.ite t measurable_const measurable_const
  | succ n ih => exact ih.comp mr

theorem inj : Injective digits := by
  have bound (n : ℕ) (x y : I) (e : digits x = digits y) :
      |x.val-y.val| ≤ (1/2 : ℝ)^n := by
    induction n generalizing x y with
    | zero =>
      rw [pow_zero,abs_le]
      constructor <;> linarith [x.property.1,x.property.2,y.property.1,y.property.2]
    | succ n ih =>
      have h := ih (rest x) (rest y) (funext fun j => congrFun e (j+1))
      have he : bit x = bit y := congrFun e 0
      have eq : (rest x).val - (rest y).val = 2*(x.val-y.val) := by
        unfold bit at he
        simp only [rest]
        by_cases hx : x.val < 1/2 <;> by_cases hy : y.val < 1/2 <;>
          simp only [hx,hy,ite_true,ite_false,Bool.true_eq_false,Bool.false_eq_true] at he ⊢ <;> ring
      rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at h
      rw [pow_succ]
      linarith
  intro x y e
  have h := ge_of_tendsto
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    (Eventually.of_forall fun n => bound n x y e)
  exact Subtype.ext (sub_eq_zero.mp (abs_nonpos_iff.mp h))

theorem emb : MeasurableEmbedding digits := meas.measurableEmbedding inj

theorem step (x : I) (a : ℕ → Bool) (n : ℕ) :
    digits x ∈ PiNat.cylinder a (n+1) ↔
      bit x = a 0 ∧ digits (rest x) ∈ PiNat.cylinder (fun i => a (i+1)) n := by
  simp only [PiNat.mem_cylinder_iff]
  constructor
  · intro h
    exact ⟨h 0 (Nat.zero_lt_succ n),fun i hi => h (i+1) (Nat.succ_lt_succ hi)⟩
  rintro ⟨h,k⟩ (_|i) hi
  · exact h
  exact k i (Nat.lt_of_succ_lt_succ hi)

theorem cell (n : ℕ) (a : ℕ → Bool) :
    ∃ l u : I, u.val - l.val = (1/2 : ℝ)^n ∧
      ∀ x : I, x.val < 1 → (digits x ∈ PiNat.cylinder a n ↔ x ∈ Ico l u) := by
  induction n generalizing a with
  | zero =>
    refine ⟨0,1,by norm_num,fun x hx => ?_⟩
    exact iff_of_true (PiNat.mem_cylinder_iff.mpr fun i hi => (Nat.not_lt_zero i hi).elim)
      ⟨x.property.1,hx⟩
  | succ n ih =>
    obtain ⟨l,u,hu,h⟩ := ih (fun i => a (i+1))
    have l₀ := l.property.1
    have l₁ := l.property.2
    have u₀ := u.property.1
    have u₁ := u.property.2
    have eq (x : I) (hx : x.val < 1) :
        digits x ∈ PiNat.cylinder a (n+1) ↔
        bit x = a 0 ∧ l.val ≤ (rest x).val ∧ (rest x).val < u.val := by
      have hr : (rest x).val < 1 := by simp only [rest]; split <;> linarith
      rw [step,h (rest x) hr]
      rfl
    cases ha : a 0
    · refine ⟨⟨l.val/2,by constructor <;> linarith⟩,⟨u.val/2,by constructor <;> linarith⟩,
        by rw [pow_succ,←hu]; ring,fun x hx => ?_⟩
      rw [eq x hx,ha]
      change _ ↔ l.val/2 ≤ x.val ∧ x.val < u.val/2
      by_cases hlt : x.val < 1/2
      · simp only [bit,rest,ite_eq_left hlt,true_and]
        constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
      simp only [bit,rest,ite_eq_right hlt,Bool.true_eq_false,false_and,false_iff]
      rintro ⟨_,_⟩
      linarith
    refine ⟨⟨(l.val+1)/2,by constructor <;> linarith⟩,
      ⟨(u.val+1)/2,by constructor <;> linarith⟩,
      by rw [pow_succ,←hu]; ring,fun x hx => ?_⟩
    rw [eq x hx,ha]
    change _ ↔ (l.val+1)/2 ≤ x.val ∧ x.val < (u.val+1)/2
    by_cases hlt : x.val < 1/2
    · simp only [bit,rest,ite_eq_left hlt,Bool.false_eq_true,false_and,false_iff]
      rintro ⟨_,_⟩
      linarith
    simp only [bit,rest,ite_eq_right hlt,true_and]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith

theorem cyl_prob (a : ℕ → Bool) (n : ℕ) :
    (volume.map digits) (PiNat.cylinder a n) = fair ℕ (PiNat.cylinder a n) := by
  obtain ⟨l,u,h,hc⟩ := cell n a
  have noTop : ∀ᵐ x : I ∂volume, x.val < 1 := by
    rw [ae_iff]
    refine measure_mono_null ?_ (measure_singleton (1 : I))
    intro x hx
    exact Subtype.ext (le_antisymm x.property.2 (le_of_not_gt hx))
  have he : digits ⁻¹' PiNat.cylinder a n =ᵐ[volume] Ico l u := by
    filter_upwards [noTop] with x hx
    exact propext (hc x hx)
  rw [Measure.map_apply meas (PiNat.isOpen_cylinder (fun _ => Bool) a n).measurableSet,
    measure_congr he,unitInterval.volume_Ico,h,ENNReal.ofReal_pow (by norm_num)]
  have hcyl : PiNat.cylinder a n =
      (↑(Finset.range n) : Set ℕ).pi (fun i => {a i}) := by
    ext y
    simp [PiNat.mem_cylinder_iff,Set.mem_pi]
  rw [hcyl,fair,infinitePi_pi _ (fun i _ => measurableSet_singleton _)]
  simp only [equal_coin,Finset.prod_const,Finset.card_range]
  rw [← ENNReal.ofReal_coe_nnreal,unitInterval.coe_toNNReal]
  rfl

theorem digits_mp : MeasurePreserving digits volume (fair ℕ) := by
  let C : Set (Set (ℕ → Bool)) := {s | ∃ x n, s = PiNat.cylinder x n}
  have gen : (inferInstance : MeasurableSpace (ℕ → Bool)) = generateFrom C :=
    BorelSpace.measurable_eq.trans
      (PiNat.isTopologicalBasis_cylinders (fun _ => Bool)).borel_eq_generateFrom
  have pc : IsPiSystem C := by
    rintro _ ⟨a,n,rfl⟩ _ ⟨b,m,rfl⟩ ⟨p,hp,hq⟩
    refine ⟨p,max n m,?_⟩
    rw [←PiNat.mem_cylinder_iff_eq.mp hp,←PiNat.mem_cylinder_iff_eq.mp hq]
    rcases le_total n m with hh|hh
    · rw [max_eq_right hh,inter_eq_right.mpr (PiNat.cylinder_anti p hh)]
    rw [max_eq_left hh,inter_eq_left.mpr (PiNat.cylinder_anti p hh)]
  refine ⟨meas,ext_of_generate_finite C gen pc ?_ ?_⟩
  · rintro s ⟨a,n,rfl⟩
    exact cyl_prob a n
  rw [Measure.map_apply meas MeasurableSet.univ,preimage_univ,measure_univ,measure_univ]

end
end IU1075.Lane

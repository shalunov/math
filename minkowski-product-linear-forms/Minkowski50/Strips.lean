module

public import Minkowski50.SplitMean
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Integral.Prod
public import Minkowski50.RoundLink
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Minkowski50.HFinal
public import Minkowski50.Distortion

@[expose] public section

open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus


def circleHom (n : ℕ) : Vec n →+ Tor n := AddMonoidHom.mk' circle circle_add

lemma circle_zsmul (j : ℤ) (x : Vec n) : circle ((j:ℝ) • x) = j • circle x := by
  rw [Int.cast_smul_eq_zsmul]
  exact map_zsmul (circleHom n) j x

def tilt (B : Mat r) (W : Matrix (Fin r) (Fin 1) ℝ) : Vec r :=
  skew B W *ᵥ (fun _ => 1)

lemma tilt_shift (B : Mat r) (W : Matrix (Fin r) (Fin 1) ℝ) (t : ℝ) :
    t • tilt B W = skew B W *ᵥ (fun _ => t) := by
  rw [tilt,←Matrix.mulVec_smul]
  congr 1
  ext i; simp

abbrev line1 (t : ℝ) : Vec 1 := fun _ => t

def Link.twist (h : Link A B C W) (x : Tor r) (t : ℝ) :=
  h.coord (x - circle (t • tilt B W), circle (line1 t))

lemma Link.cont_twist (h : Link A B C W) :
    Continuous (fun y : Tor r × ℝ => h.twist y.1 y.2) :=
  h.coord_cont.comp ((continuous_fst.sub (quotient_circle.continuous.comp
    (continuous_snd.smul continuous_const))).prodMk
      (quotient_circle.continuous.comp (continuous_pi fun _ => continuous_snd)))

lemma Link.twist_move (h : Link A B C W) (x : Tor r) (t : ℝ) (j : ℤ) :
    h.twist (x - j • circle (tilt B W)) (t-j) = h.twist x t := by
  have hz : ZVec (line1 j) := fun _ => ⟨j,rfl⟩
  unfold Link.twist
  rw [show line1 (t-j) = line1 t - line1 j from rfl, circle_sub,hz.circle_zero,sub_zero,
    sub_smul,circle_sub,circle_zsmul,sub_sub_sub_cancel_right]

lemma Link.twist_high (h : Link A B C W) (x : Tor r) (t : ℝ) :
    h.twist (x - circle (tilt B W)) (t-1) = h.twist x t := by
  simpa using h.twist_move x t 1

lemma Link.twist_low (h : Link A B C W) (x : Tor r) (t : ℝ) :
    h.twist (x + circle (tilt B W)) (t+1) = h.twist x t := by
  simpa using h.twist_move x t (-1)

lemma Link.twist_le (h : Link A B C W) (ha : A.det ≠ 0) (x : Tor r) (t : ℝ) :
    Q A (h.twist x t) ≤ Q B x + C.det^2 * t^2 := by
  unfold Link.twist
  have hu := h.lift_bound ha (x - circle (t • tilt B W)) (line1 t)
  rw [tilt_shift,sub_add_cancel,one_len] at hu
  rw [tilt_shift]
  exact hu

def Link.weight (h : Link A B C W) (x : Tor r) : ℝ :=
  ⨆ t : ℝ, Q A (h.twist x t) - C.det^2 * t^2

lemma Link.weight_le (h : Link A B C W) (ha : A.det ≠ 0) (x : Tor r) :
    h.weight x ≤ Q B x :=
  ciSup_le (fun t => sub_le_iff_le_add.mpr (h.twist_le ha x t))

lemma Link.weight_sup (h : Link A B C W) (x : Tor r) (t : ℝ) :
    Q A (h.twist x t) - C.det^2 * t^2 ≤ h.weight x :=
  le_ciSup (f:=fun t => Q A (h.twist x t) - C.det^2 * t^2)
    ⟨3*M A,by rintro _ ⟨s,rfl⟩;exact (sub_le_self _ (by positivity)).trans (Q_le_three_M _ _)⟩ t

lemma Link.weight_nonneg (h : Link A B C W) (x : Tor r) : 0 ≤ h.weight x :=
  (Q_nonnegative A (h.twist x 0)).trans (by simpa using h.weight_sup x 0)

lemma Link.weight_cont (h : Link A B C W) (ha : A.det ≠ 0) :
    Continuous h.weight := by
  let f (x : Tor r) (t : ℝ) := Q A (h.twist x t) - C.det^2 * t^2
  have hf : Continuous (Function.uncurry f) := ((cont_Q A).comp h.cont_twist).sub
    (continuous_const.mul (continuous_snd.pow 2))
  have hc := sq_pos_of_ne_zero (h.invert ha).2
  let R := Real.sqrt (3*M A/C.det^2)
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have he : h.weight = fun x => sSup (f x '' Set.Icc (-R) R) := by
    funext x
    refine le_antisymm (ciSup_le (f:=f x) fun t => ?_) ?_
    · have hb : BddAbove (f x '' Set.Icc (-R) R) :=
        (isCompact_Icc.image (show Continuous (f x) from
          hf.comp (f := fun t : ℝ => (x,t)) (continuous_const.prodMk continuous_id))).bddAbove
      by_cases ht : t ∈ Set.Icc (-R) R
      · exact le_csSup hb (Set.mem_image_of_mem _ ht)
      have hz := le_csSup hb (Set.mem_image_of_mem (f x) (show (0:ℝ) ∈ Set.Icc (-R) R
        from ⟨neg_nonpos.mpr hr,hr⟩))
      have hlt : 3*M A/C.det^2 < t^2 := by
        have hr' : R < |t| := lt_of_not_ge (fun e => ht (abs_le.mp e))
        have hn : 0 ≤ 3 * M A := (Q_nonnegative A 0).trans (Q_le_three_M _ _)
        have hh : R^2 = 3*M A/C.det^2 := Real.sq_sqrt (div_nonneg hn hc.le)
        nlinarith [sq_abs t]
      have hlt' := (div_lt_iff₀ hc).mp hlt
      apply le_trans _ hz
      simp only [f]
      linarith [Q_nonnegative A (h.twist x 0),Q_le_three_M A (h.twist x t)]
    · refine csSup_le ⟨_, Set.mem_image_of_mem _ (show (0:ℝ) ∈ Set.Icc (-R) R from
        ⟨neg_nonpos.mpr hr,hr⟩)⟩ ?_
      rintro _ ⟨t,_,rfl⟩
      exact h.weight_sup x t
  rw [he]
  exact isCompact_Icc.continuous_sSup (f:=f) hf

end Inhomogeneous.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus



def Link.boundaryHi (h : Link A B C W) (x : Tor r) :=
  1/2 + (h.weight (x - circle (tilt B W)) - h.weight x) / (2*C.det^2)

def Link.boundaryLo (h : Link A B C W) (x : Tor r) :=
  h.boundaryHi (x + circle (tilt B W)) - 1

lemma Link.low_formula (h : Link A B C W) (x : Tor r) :
    h.boundaryLo x = 1/2 + (h.weight x - h.weight (x + circle (tilt B W))) /
      (2*C.det^2) - 1 := by rw [Link.boundaryLo,Link.boundaryHi,add_sub_cancel_right]

lemma Link.boundaryHi_cont (h : Link A B C W) (ha : A.det ≠ 0) : Continuous h.boundaryHi :=
  continuous_const.add (((h.weight_cont ha).comp (continuous_id.sub continuous_const)
    |>.sub (h.weight_cont ha)).div_const _)

lemma Link.boundaryLo_cont (h : Link A B C W) (ha : A.det ≠ 0) : Continuous h.boundaryLo :=
  ((h.boundaryHi_cont ha).comp (continuous_id.add continuous_const)).sub continuous_const

lemma Link.boundaries (h : Link A B C W) (ha : A.det ≠ 0) (x : Tor r) :
    h.boundaryLo x ≤ h.boundaryHi x := by
  have hn := (h.invert ha).2
  have hc := sq_pos_of_ne_zero hn
  have hmid : h.weight x ≤
      (h.weight (x-circle (tilt B W)) + h.weight (x+circle (tilt B W)))/2+C.det^2 := by
    apply ciSup_le
    intro t
    have h₁ := h.weight_sup (x-circle (tilt B W)) (t-1)
    have h₂ := h.weight_sup (x+circle (tilt B W)) (t+1)
    rw [h.twist_high] at h₁
    rw [h.twist_low] at h₂
    linarith
  rw [h.low_formula,Link.boundaryHi]
  field_simp [hn]
  rw [div_le_div_iff_of_pos_right hc]
  linarith

lemma Link.at_boundary (h : Link A B C W) (ha : A.det ≠ 0) (x : Tor r) (t : ℝ)
    (he : Q A (h.twist x t) = Q B x + C.det^2 * t^2) :
    h.weight x = Q B x ∧ t ∈ Set.Icc (h.boundaryLo x) (h.boundaryHi x) := by
  have hn := (h.invert ha).2
  have hc := sq_pos_of_ne_zero hn
  have hw : h.weight x = Q B x := le_antisymm (h.weight_le ha x) (by
    have hh := h.weight_sup x t
    rw [he,add_sub_cancel_right] at hh
    exact hh)
  refine ⟨hw,?_,?_⟩
  · have h₂ := h.weight_sup (x+circle (tilt B W)) (t+1)
    rw [h.twist_low,he] at h₂
    rw [h.low_formula,hw]
    field_simp [hn]
    rw [div_le_iff₀ hc]
    linarith
  · have h₁ := h.weight_sup (x-circle (tilt B W)) (t-1)
    rw [h.twist_high,he] at h₁
    rw [Link.boundaryHi,hw]
    field_simp [hn]
    rw [le_div_iff₀ hc]
    linarith

def Link.primitive (h : Link A B C W) (x : Tor r) (t : ℝ) :=
  h.weight x * t + 2*C.det^2 * t^3 / 3

lemma Link.primitive_cont (h : Link A B C W) (ha : A.det ≠ 0) {f : Tor r → ℝ}
    (hf : Continuous f) : Continuous (fun x => h.primitive x (f x)) :=
  ((h.weight_cont ha).mul hf).add ((continuous_const.mul (hf.pow 3)).div_const _)

lemma Link.endpoint_pair (h : Link A B C W) (ha : A.det ≠ 0) (x : Tor r) :
    h.primitive x (h.boundaryHi x) -
      h.primitive (x-circle (tilt B W)) (h.boundaryLo (x-circle (tilt B W))) =
      (h.weight x + h.weight (x-circle (tilt B W)))/2 + C.det^2/6 := by
  have hc := (h.invert ha).2
  rw [Link.boundaryLo, sub_add_cancel]
  unfold Link.primitive Link.boundaryHi
  field_simp
  ring

end Inhomogeneous.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus


open scoped ENNReal

def constCircle : UnitAddCircle →+ Tor 1 :=
  AddMonoidHom.mk' (fun z _ => z) (fun _ _ => rfl)

lemma const_preserves : MeasurePreserving constCircle volume (μ 1) := by
  refine AddMonoidHom.measurePreserving (continuous_pi fun _ => continuous_id) ?_ (by simp)
  intro x
  refine ⟨x 0, ?_⟩
  ext i
  exact congrArg x (Subsingleton.elim 0 i)

lemma line_preserves :
    MeasurePreserving (fun t : ℝ => circle (fun _ : Fin 1 => t))
      (volume.restrict (Set.Ioc 0 (0+1))) (μ 1) :=
  const_preserves.comp (UnitAddCircle.measurePreserving_mk 0)

lemma tile_line (f : ℝ → ℝ≥0∞) :
    (∫⁻ t, f t) = ∑' j : ℤ, ∫⁻ t in Set.Ioc (0:ℝ) (0+1), f (t-j) := by
  let e : ℤ ≃ AddSubgroup.zmultiples (1:ℝ) :=
    Equiv.ofInjective _ (zsmul_left_strictMono (show (0:ℝ)<1 by exact one_pos)).injective
  refine ((isAddFundamentalDomain_Ioc (show (0:ℝ)<1 by exact one_pos) 0 volume).lintegral_eq_tsum' f).trans ?_
  rw [← e.tsum_eq]
  apply tsum_congr; intro j
  apply lintegral_congr; intro t
  change f (-(j • (1:ℝ)) + t) = _
  simp [sub_eq_add_neg,add_comm]

lemma Link.avg_twist (h : Link A B C W) {f : Tor n → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ z, f z ∂μ n) =
      ∫⁻ t in Set.Ioc 0 (0+1), ∫⁻ x, f (h.coord (x -
        circle (t • (skew B W *ᵥ fun _ => 1)), circle (fun _ => t))) ∂μ r := by
  have hm : Measurable (fun y => ∫⁻ x, f (h.coord (x,y)) ∂μ r) :=
    (hf.comp h.preserves.measurable).lintegral_prod_left'
  rw [← h.preserves.lintegral_comp hf,
    lintegral_prod_symm' (fun y => f (h.coord y)) (hf.comp h.preserves.measurable)]
  refine Eq.trans ?_ (Eq.refl _)
  rw [← line_preserves.lintegral_comp hm]
  apply lintegral_congr; intro t
  exact (lintegral_sub_right_eq_self (μ:=μ r)
    (fun x => f (h.coord (x,circle (fun _ => t)))) _).symm

lemma tile_torus {D : Tor r → ℝ → ℝ≥0∞} (hd : Measurable (Function.uncurry D))
    (v : Tor r) :
    (∫⁻ x, ∫⁻ t, D x t ∂volume ∂μ r) =
      ∫⁻ t in Set.Ioc 0 (0+1), ∫⁻ x, ∑' j : ℤ, D (x-j • v) (t-j) ∂μ r := by
  rw [lintegral_lintegral_swap hd.aemeasurable, tile_line]
  have hm : Measurable (fun t => ∫⁻ x, D x t ∂μ r) := hd.lintegral_prod_left'
  rw [← lintegral_tsum (f:=fun j : ℤ => fun t : ℝ => ∫⁻ x, D x (t-j) ∂μ r)
    (fun _ => (hm.comp (measurable_id.sub measurable_const)).aemeasurable)]
  apply lintegral_congr; intro t
  have hmeas (j : ℤ) : Measurable (fun x => D (x-j • v) (t-j)) :=
    hd.comp ((measurable_id.sub measurable_const).prodMk measurable_const)
  rw [lintegral_tsum (fun j => (hmeas j).aemeasurable)]
  apply tsum_congr; intro j
  exact (lintegral_sub_right_eq_self (μ:=μ r) (fun x => D x (t-j)) _).symm

end Inhomogeneous.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus


open scoped ENNReal


structure Selector (A : Mat n) where
  v : Tor n → Vec n
  meas : Measurable v
  repr : ∀ x, circle (v x) = x
  dist : ∀ x, Q A x = squared (A *ᵥ v x)

lemma selector_exists (ha : A.det ≠ 0) : Nonempty (Selector A) := by
  let e := UnitAddTorus.measurableEquivPiIoc (0 : Vec n)
  let a : Tor n → Vec n := fun x => (e x).1
  have hm : Measurable a := measurable_subtype_coe.comp e.measurable
  have he (x : Tor n) : circle (a x) = x := e.symm_apply_apply x
  obtain ⟨b,hb⟩ := exists_surjective_nat (Fin n → ℤ)
  let d : ℕ → Vec n := fun j i => b j i
  let f : ℕ → Tor n → Vec n := fun j x => a x + d j
  have hf (j) : Measurable (f j) := hm.add measurable_const
  have hr (j) (x) : circle (f j x) = x := by
    have hz : ZVec (d j) := fun i => ⟨b j i,rfl⟩
    rw [show f j x = a x + d j from rfl,circle_add,he,hz.circle_zero,add_zero]
  let p : ℕ → Tor n → Prop := fun j x => Q A x = squared (A *ᵥ f j x)
  have hp (x : Tor n) : ∃ j, p j x := by
    obtain ⟨u,hu,hv⟩ := nearest ha x
    choose m hm using circle_ker (hu.trans (he x).symm)
    obtain ⟨j,rfl⟩ := hb m
    have hj : f j x = u := by
      have hd : u - a x = d j := funext hm
      unfold f
      rw [← hd,add_sub_cancel]
    exact ⟨j, by unfold p; rw [hj,hv]⟩
  have hp' (j : ℕ) : MeasurableSet {x | p j x} := by
    have hc : Continuous (fun y : Vec n => squared (A *ᵥ y)) := by unfold squared; fun_prop
    exact measurableSet_eq_fun (cont_Q A).measurable (hc.measurable.comp (hf j))
  exact ⟨⟨fun x => f (Nat.find (hp x)) x,Measurable.find hf hp' hp, fun x => hr _ x,
    fun x => Nat.find_spec (hp x)⟩⟩

def Selector.physical (s : Selector A) (x : Tor n) := A *ᵥ s.v x

lemma Selector.meas_phys (s : Selector A) : Measurable s.physical :=
  (continuous_const.matrix_mulVec continuous_id).measurable.comp s.meas

lemma Selector.bounded (s : Selector A) (x : Tor n) (i : Fin n) :
    |s.physical x i| ≤ Real.sqrt (3 * M A) := by
  refine (sq_coord _ _).trans (Real.sqrt_le_sqrt ?_)
  rw [Selector.physical,←s.dist]
  exact Q_le_three_M _ _

lemma Selector.pair (s : Selector A) (i j : Fin n) :
    Integrable (fun x => s.physical x i * s.physical x j) (μ n) := by
  have h := (measurable_pi_apply i).comp s.meas_phys
  have g := (measurable_pi_apply j).comp s.meas_phys
  refine Integrable.mono' (integrable_const (Real.sqrt (3*M A) * Real.sqrt (3*M A)))
    (h.mul g).aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs,abs_mul]
  exact mul_le_mul (s.bounded x i) (s.bounded x j) (abs_nonneg _) (Real.sqrt_nonneg _)

end Inhomogeneous.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus


open scoped ENNReal


def Link.ribbon (h : Link A B C W) (x : Tor r) : ℝ → ℝ≥0∞ :=
  (Set.Icc (h.boundaryLo x) (h.boundaryHi x)).indicator
    (fun t => ENNReal.ofReal (h.weight x + 2*C.det^2 * t^2))

lemma Link.ribbon_meas (h : Link A B C W) (ha : A.det ≠ 0) :
    Measurable (Function.uncurry h.ribbon) := by
  let S : Set (Tor r × ℝ) := {z | h.boundaryLo z.1 ≤ z.2} ∩ {z | z.2 ≤ h.boundaryHi z.1}
  have hS : MeasurableSet S := (measurableSet_le ((h.boundaryLo_cont ha).measurable.comp
    measurable_fst) measurable_snd).inter
      (measurableSet_le measurable_snd ((h.boundaryHi_cont ha).measurable.comp measurable_fst))
  have he : Function.uncurry h.ribbon = S.indicator
      (fun z => ENNReal.ofReal (h.weight z.1 + 2*C.det^2 * z.2^2)) := by
    funext z
    by_cases hz : z.2 ∈ Set.Icc (h.boundaryLo z.1) (h.boundaryHi z.1)
    · unfold Function.uncurry Link.ribbon
      rw [Set.indicator_of_mem hz,Set.indicator_of_mem (show z ∈ S from hz)]
    · unfold Function.uncurry Link.ribbon
      rw [Set.indicator_of_notMem hz,Set.indicator_of_notMem (show z ∉ S from hz)]
  rw [he]
  refine Measurable.indicator ?_ hS
  have := h.weight_cont ha
  fun_prop

def Link.stripArea (h : Link A B C W) (x : Tor r) :=
  h.primitive x (h.boundaryHi x) - h.primitive x (h.boundaryLo x)

lemma Link.stripArea_cont (h : Link A B C W) (ha : A.det ≠ 0) : Continuous h.stripArea :=
  (h.primitive_cont ha (h.boundaryHi_cont ha)).sub (h.primitive_cont ha (h.boundaryLo_cont ha))

lemma Link.stripArea_eq (h : Link A B C W) (ha : A.det ≠ 0) (x : Tor r) :
    h.stripArea x = ∫ t in Set.Icc (h.boundaryLo x) (h.boundaryHi x),
      h.weight x + 2*C.det^2 * t^2 := by
  have h₁ : Continuous (fun _ : ℝ => h.weight x) := continuous_const
  have h₂ : Continuous (fun t : ℝ => 2*C.det^2 * t^2) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (h.boundaries ha x),
    intervalIntegral.integral_add (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul,intervalIntegral.integral_const_mul,
    integral_pow]
  unfold Link.stripArea Link.primitive
  norm_num
  ring

lemma Link.stripArea_nonneg (h : Link A B C W) (ha : A.det ≠ 0) (x : Tor r) :
    0 ≤ h.stripArea x := by
  rw [h.stripArea_eq ha]
  exact integral_nonneg fun _ => add_nonneg (h.weight_nonneg _) (by positivity)

lemma Link.ribbon_area (h : Link A B C W) (ha : A.det ≠ 0) (x : Tor r) :
    (∫⁻ t, h.ribbon x t) = ENNReal.ofReal (h.stripArea x) := by
  have hc : Continuous (fun t : ℝ => h.weight x + 2*C.det^2 * t^2) := by fun_prop
  rw [Link.ribbon,lintegral_indicator measurableSet_Icc,h.stripArea_eq ha,
    ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc)
      (ae_of_all _ (fun t => add_nonneg (h.weight_nonneg x) (by positivity)))]

lemma Link.total_area (h : Link A B C W) (ha : A.det ≠ 0) :
    (∫ x, h.stripArea x ∂μ r) = (∫ x, h.weight x ∂μ r) + C.det^2/6 := by
  let v := circle (tilt B W)
  let f := fun x => h.primitive x (h.boundaryHi x)
  let g := fun x => h.primitive x (h.boundaryLo x)
  have hf : Integrable f (μ r) := tor_integrable (h.primitive_cont ha (h.boundaryHi_cont ha))
  have hg : Integrable g (μ r) := tor_integrable (h.primitive_cont ha (h.boundaryLo_cont ha))
  have hg' : Integrable (fun x => g (x - v)) (μ r) := tor_integrable
    ((h.primitive_cont ha (h.boundaryLo_cont ha)).comp (continuous_id.sub continuous_const))
  have hw := tor_integrable (h.weight_cont ha)
  have hw' : Integrable (fun x => h.weight (x-v)) (μ r) :=
    tor_integrable ((h.weight_cont ha).comp (continuous_id.sub continuous_const))
  have he := integral_congr_ae (ae_of_all (μ r) (fun x => h.endpoint_pair ha x))
  change (∫ x, f x - g (x-v) ∂μ r) =
    ∫ x, (h.weight x + h.weight (x-v))/2 + C.det^2/6 ∂μ r at he
  have hi : Integrable (fun x => (h.weight x + h.weight (x-v))/2) (μ r) := (hw.add hw').div_const 2
  rw [integral_sub hf hg',integral_sub_right_eq_self,integral_add hi
    (integrable_const _),integral_div,integral_add hw hw',integral_sub_right_eq_self,
    integral_const,probReal_univ,one_smul] at he
  change (∫ x, f x - g x ∂μ r) = _
  rw [integral_sub hf hg,he]
  ring

lemma Link.ribbon_bound (h : Link A B C W) (ha : A.det ≠ 0) :
    (∫⁻ x, ∫⁻ t, h.ribbon x t ∂volume ∂μ r) ≤ ENNReal.ofReal (M B + C.det^2/6) := by
  simp_rw [h.ribbon_area ha]
  rw [← ofReal_integral_eq_lintegral_ofReal (tor_integrable (h.stripArea_cont ha))
    (ae_of_all _ (h.stripArea_nonneg ha)), h.total_area ha]
  exact ENNReal.ofReal_le_ofReal (add_le_add_left
    (integral_mono (tor_integrable (h.weight_cont ha)) (Q_integrable B) (h.weight_le ha)) _)

end Inhomogeneous.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus


open scoped ENNReal


def Link.Aligned (h : Link A B C W) (z : Vec n) : Prop :=
  ∀ (u : Vec r) (y : Vec 1), (z ⬝ᵥ (h.U *ᵥ Sum.elim u y))^2 = y 0^2

lemma Link.coord_inj (h : Link A B C W) : Function.Injective h.coord := by
  rintro ⟨x,y⟩ ⟨a,b⟩ he
  obtain ⟨u,rfl⟩ := quotient_circle.surjective x
  obtain ⟨v,rfl⟩ := quotient_circle.surjective y
  obtain ⟨c,rfl⟩ := quotient_circle.surjective a
  obtain ⟨d,rfl⟩ := quotient_circle.surjective b
  rw [h.coord_lift,h.coord_lift] at he
  have hz := circle_ker he
  have hz' : ∀ i, ∃ m : ℤ, ((Sum.elim u v - Sum.elim c d) i) = m := by
    have hq : Sum.elim u v - Sum.elim c d =
        back h.U *ᵥ (h.U *ᵥ Sum.elim u v - h.U *ᵥ Sum.elim c d) := by
      rw [← Matrix.mulVec_sub,Matrix.mulVec_mulVec,h.uni.l,Matrix.one_mulVec]
    rw [hq]
    intro i
    choose a ha using h.uni.backwards.z i
    choose b hb using hz
    exact ⟨∑ j, a j*b j,by simp [Matrix.mulVec,dotProduct,ha,hb]⟩
  have hx : ZVec (u-c) := fun i => hz' (Sum.inl i)
  have hy : ZVec (v-d) := fun i => hz' (Sum.inr i)
  have hx' := hx.circle_zero
  have hy' := hy.circle_zero
  rw [circle_sub] at hx' hy'
  exact Prod.ext (sub_eq_zero.mp hx') (sub_eq_zero.mp hy')

lemma Link.twist_represent (h : Link A B C W) (x : Tor r) (t : ℝ) {v : Vec n}
    (hv : circle v = h.twist x t) :
    ∃ (u : Vec r) (j : ℤ), v = h.U *ᵥ Sum.elim u (line1 (t-j)) ∧
      circle (u + (t-j) • tilt B W) = x - j • circle (tilt B W) := by
  let f := back h.U *ᵥ v
  let u := f ∘ Sum.inl
  let y := f ∘ Sum.inr
  have he : v = h.U *ᵥ Sum.elim u y := by
    rw [show Sum.elim u y = f by ext i; cases i <;> rfl]
    unfold f
    rw [Matrix.mulVec_mulVec,h.uni.rightInv,Matrix.one_mulVec]
  rw [he,←h.coord_lift,Link.twist] at hv
  have hh := h.coord_inj hv
  have hy : circle y = circle (line1 t) := congrArg Prod.snd hh
  obtain ⟨j,hj⟩ := circle_ker hy.symm 0
  have he' : y = line1 (t-j) := by
    ext i; fin_cases i
    change t - y 0 = j at hj
    change y 0 = t-j
    linarith
  rw [he'] at he
  refine ⟨u,j,he,?_⟩
  have hu : circle u = x - circle (t • tilt B W) := congrArg Prod.fst hh
  rw [circle_add,hu,sub_smul,circle_sub,circle_zsmul]
  abel

lemma Link.vertical (h : Link A B C W) (ha : A.det ≠ 0) {z : Vec n}
    (hz : h.Aligned z) (x : Tor r) (t : ℝ) {v : Vec n}
    (hv : circle v = h.twist x t) (he : Q A (h.twist x t) = squared (A *ᵥ v)) :
    ∃ j : ℤ, h.ribbon (x-j • circle (tilt B W)) (t-j) =
      ENNReal.ofReal (Q A (h.twist x t) + C.det^2 * (z ⬝ᵥ v)^2) := by
  obtain ⟨u,j,rfl,hu⟩ := h.twist_represent x t hv
  let y := x-j • circle (tilt B W)
  have hl := Q_le_sq B (u + (t-j) • tilt B W)
  rw [hu,tilt_shift,Matrix.mulVec_add,Matrix.mulVec_mulVec _ B,skew,←Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ (IsUnit.mk0 _ (h.invert ha).1),Matrix.one_mul] at hl
  rw [h.sq,one_len] at he
  have hh : Q A (h.twist y (t-j)) = Q B y + C.det^2 * (t-j)^2 := by
    refine le_antisymm (h.twist_le ha _ _) ?_
    unfold y
    rw [h.twist_move,he]
    exact add_le_add_left hl _
  obtain ⟨hw,ht⟩ := h.at_boundary ha y (t-j) hh
  have hq : Q A (h.twist x t) = Q B y + C.det^2 * (t-j)^2 := by
    rw [← hh];exact congrArg (Q A) (h.twist_move x t j).symm
  refine ⟨j,?_⟩
  rw [Link.ribbon,Set.indicator_of_mem ht,hw,hq,hz]
  simp only [line1]
  congr 1; ring

end Inhomogeneous.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus


open scoped ENNReal


def Selector.projected (s : Selector A) (z : Vec n) (x : Tor n) := (z ⬝ᵥ s.v x)^2

lemma Selector.proj_meas (s : Selector A) (z : Vec n) : Measurable (s.projected z) := by
  have hf : Continuous (fun u : Vec n => (z ⬝ᵥ u)^2) := by unfold dotProduct; fun_prop
  exact hf.measurable.comp s.meas

lemma exact_dual (ha : A.det ≠ 0) (z v : Vec n) :
    (dual A *ᵥ z) ⬝ᵥ (A *ᵥ v) = z ⬝ᵥ v := by
  rw [dual,dotProduct_comm,Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (IsUnit.mk0 _ ha),Matrix.one_mulVec]

lemma Selector.proj_int (s : Selector A) (ha : A.det ≠ 0) (z : Vec n) :
    Integrable (s.projected z) (μ n) := by
  let y := dual A *ᵥ z
  have hi : Integrable (fun x => ∑ i, ∑ j,
      (y i*y j)*(s.physical x i*s.physical x j)) (μ n) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      (s.pair i j).const_mul _))
  convert hi using 1
  funext x
  unfold Selector.projected
  rw [←exact_dual ha, _root_.sq]
  change (y ⬝ᵥ s.physical x) * (y ⬝ᵥ s.physical x) = _
  rw [dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _
  ring

lemma Link.layer_bound (h : Link A B C W) (ha : A.det ≠ 0) {z : Vec n}
    (hz : h.Aligned z) (s : Selector A) :
    M A + C.det^2 * (∫ x, s.projected z x ∂μ n) ≤ M B + C.det^2/6 := by
  let f := fun x => Q A x + C.det^2 * s.projected z x
  have hm : Measurable f := (cont_Q A).measurable.add
    (measurable_const.mul (s.proj_meas z))
  have hi : Integrable f (μ n) := (Q_integrable A).add ((s.proj_int ha z).const_mul _)
  have hn : ∀ x, 0 ≤ f x := fun x => add_nonneg (Q_nonnegative A x)
    (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have he : M A + C.det^2 * (∫ x, s.projected z x ∂μ n) = ∫ x, f x ∂μ n := by
    unfold f M
    rw [integral_add (Q_integrable _) ((s.proj_int ha z).const_mul _),integral_const_mul]
  have hp : 0 ≤ M B + C.det^2/6 := add_nonneg (integral_nonneg (Q_nonnegative B)) (by positivity)
  rw [he,← ENNReal.ofReal_le_ofReal_iff hp, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  refine le_trans ?_ (h.ribbon_bound ha)
  rw [h.avg_twist hm.ennreal_ofReal, tile_torus (D:=h.ribbon) (h.ribbon_meas ha)
    (circle (tilt B W))]
  apply lintegral_mono; intro t
  apply lintegral_mono; intro x
  obtain ⟨j,hj⟩ := h.vertical ha hz x t (s.repr _) (s.dist _)
  exact le_trans hj.ge (ENNReal.le_tsum (f:=fun i : ℤ =>
    h.ribbon (x-i • circle (tilt B W)) (t-i)) j)

end Inhomogeneous.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus


open scoped ENNReal


lemma Link.flip_pair {D : Mat 1} {V : Matrix (Fin 1) (Fin r) ℝ}
    (h : Link A D B V) (ha : A.det ≠ 0) (x : Vec r) (y : Vec 1) :
    (h.U *ᵥ Sum.elim (line1 1) 0) ⬝ᵥ ((h.flip ha).U *ᵥ Sum.elim x y) = y 0 := by
  let e := Equiv.sumComm (Fin r) (Fin 1)
  change _ ⬝ᵥ ((back h.U)ᵀ.submatrix id e *ᵥ Sum.elim x y) = _
  rw [Matrix.submatrix_mulVec_equiv,Function.comp_id,
    show Sum.elim x y ∘ e.symm = Sum.elim y x by ext i; cases i <;> rfl,
    Matrix.dotProduct_transpose_mulVec,Matrix.mulVec_mulVec,h.uni.l,Matrix.one_mulVec]
  simp [dotProduct,Fintype.sum_sum_type,line1]

lemma Link.flip_aligned {D : Mat 1} {V : Matrix (Fin 1) (Fin r) ℝ}
    (h : Link A D B V) (ha : A.det ≠ 0) {z : Vec n}
    (h₀ : Over (vecCol z) (h.U.submatrix id Sum.inl))
    (he : D.det^2 = squared (A *ᵥ z)) : (h.flip ha).Aligned z := by
  obtain ⟨P,hP⟩ := h₀
  have hp : h.U *ᵥ Sum.elim (line1 1) (0 : Vec r) = (P 0 0) • z := by
    ext i
    have ht := congrArg (fun Q => Q i 0) hP
    simp only [Matrix.submatrix_apply,id,Matrix.mul_apply,Fintype.sum_unique,vecCol, Matrix.of_apply]
      at ht
    simp [Matrix.mulVec,dotProduct,Fintype.sum_sum_type,line1,ht,mul_comm]
  have hd := (h.invert ha).1
  have hlen := h.sq (line1 1) 0
  rw [hp,Matrix.mulVec_smul,Matrix.mulVec_zero,Matrix.mulVec_zero,add_zero,one_len,
    show squared ((P 0 0) • (A *ᵥ z)) = (P 0 0)^2 * squared (A *ᵥ z) by
      simp [squared,Finset.mul_sum,mul_pow],
    ←he] at hlen
  have hs : (P 0 0)^2 = 1 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd)
    simpa [line1,show squared (0:Vec r) = 0 by simp [squared]] using hlen
  intro x y
  have hdot := h.flip_pair ha x y
  rw [hp,smul_dotProduct,smul_eq_mul] at hdot
  have hsq := congrArg (fun a : ℝ => a^2) hdot
  simpa only [mul_pow,hs,one_mul] using hsq

lemma best_link (hn : 1<n) (ha : A.det ≠ 0) {z : Vec n}
    (hz : ZVec z) (hz' : z ≠ 0) (he : short (dual A) = squared (dual A *ᵥ z)) :
    ∃ (r : ℕ) (B : Mat r) (D : Mat 1) (W : Matrix (Fin r) (Fin 1) ℝ) (h : Link A B D W),
      (dual D).det^2 = short (dual A) ∧ h.Aligned z := by
  obtain ⟨D,B,V,h,ho,hl⟩ := split_pack (dual_ne ha) (Y:=vecCol z) (fun i _ => hz i)
    (col_full hz') hn (show 1 + (n-1) = n by omega)
  rw [col_mul,col_vol,← he] at hl
  have hd : D.det^2 = short (dual A) := le_antisymm hl
    (by have hf := h.min_le (by decide); rwa [one_eq] at hf)
  have hf := h.flip_aligned (dual_ne ha) ho (hd.trans he)
  suffices ht : ∃ (g : Link (dual (dual A)) (dual B) (dual D) (-(D⁻¹*V*B⁻¹))ᵀ),
      g.Aligned z by
    rw [dual_dual ha] at ht
    obtain ⟨g,hg⟩ := ht
    exact ⟨_,_,_,_,g,by rwa [dual_dual (h.invert (dual_ne ha)).1],hg⟩
  exact ⟨_,hf⟩

def ProjectionInput : Prop := ∀ n, 1 < n → n ≤ 50 → ∀ (A : Mat n), Stable A → Inside A →
    ∀ a, a ≤ short (dual A) → Cert.Optimal stableCases n a (n-12*M A) →
    ∀ s : Selector A, ∃ z, ZVec z ∧ z ≠ 0 ∧ short (dual A) = squared (dual A *ᵥ z) ∧
      short (dual A) * (M A/n) ≤ ∫ x, s.projected z x ∂μ n

theorem fiber_of_projection (hp : ProjectionInput) : FiberInput := by
  intro n hn hn' A hs hi a ha ho
  have hv := det_abs_ne hs.1
  obtain ⟨s⟩ := selector_exists hv
  obtain ⟨z,hz,hz',he,hp'⟩ := hp _ hn hn' A hs hi a ha ho s
  obtain ⟨r,B,D,W,h,hc,hal⟩ := best_link hn hv hz hz' he
  refine ⟨r,B,D,W,h,hc,le_trans ?_ (h.layer_bound hv hal s)⟩
  have hi' := mul_le_mul_of_nonneg_left hp' (sq_nonneg D.det)
  rw [← hc,dual_det_sq,←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (h.invert hv).2),
    one_mul] at hi'
  linarith

end Inhomogeneous.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus


open scoped ENNReal


def probe (A : Mat n) (z : Vec n) : Vec n →ₗ[ℝ] ℝ where
  toFun v := (A *ᵥ v) ⬝ᵥ (A *ᵥ z)
  map_add' _ _ := by rw [Matrix.mulVec_add, add_dotProduct]
  map_smul' _ _ := by rw [Matrix.mulVec_smul,smul_dotProduct];rfl

lemma probe_ne (ha : A.det ≠ 0) {z : Vec n} (hz : z ≠ 0) :
    LinearMap.ker (probe A z) ≠ ⊤ := by
  intro h
  have hq : probe A z z = 0 := LinearMap.mem_ker.mp (by rw [h];trivial)
  have hg : squared (A *ᵥ z) = 0 := by
    simpa [probe,squared,dotProduct,sq] using hq
  have he : A *ᵥ z = 0 := by
    ext i
    have hx := sq_coord (A *ᵥ z) i
    rw [hg, Real.sqrt_zero] at hx
    exact abs_nonpos_iff.mp hx
  exact hz (((full_sq _).mpr ha) (he.trans (Matrix.mulVec_zero _).symm))

lemma two_costs (A : Mat n) (x u v : Vec n) :
    squared (A *ᵥ (x+u)) - squared (A *ᵥ (x+v)) =
      2 * probe A (u - v) (x + (1/2:ℝ) • (u+v)) := by
  change _ = 2 * ((A *ᵥ _) ⬝ᵥ (A *ᵥ (u-v)))
  simp only [Matrix.mulVec_add,Matrix.mulVec_smul,Matrix.mulVec_sub,squared,dotProduct,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl;intro i _
  simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma cost_distinct (ha : A.det ≠ 0) (u v : Vec n) :
    ∀ᵐ x : Vec n, squared (A *ᵥ (x+u)) = squared (A *ᵥ (x+v)) → u = v := by
  by_cases he : u = v
  · exact ae_of_all _ (fun _ _ => he)
  let P := LinearMap.ker (probe A (u-v))
  have hz : volume (P : Set (Vec n)) = 0 :=
    Measure.addHaar_submodule _ P (probe_ne ha (sub_ne_zero.mpr he))
  have ht : volume {x : Vec n | x+(1/2:ℝ) • (u+v) ∈ P} = 0 :=
    (measure_preimage_add_right volume _ _).trans hz
  apply ae_iff.mpr
  apply measure_mono_null _ ht
  intro x hx
  have hh : squared (A *ᵥ (x+u)) = squared (A *ᵥ (x+v)) := by
    by_contra h;exact hx (fun h' => (h h').elim)
  apply LinearMap.mem_ker.mpr
  linarith [two_costs A x u v]

lemma ae_circle_section {P : Vec n → Prop} (hf : ∀ᵐ x, P x) :
    ∀ᵐ x ∂μ n, P (UnitAddTorus.measurableEquivPiIoc (0 : Vec n) x).1 := by
  let S := {x : Vec n | ∀ i, x i ∈ Set.Ioc ((0 : Vec n) i) ((0 : Vec n) i + 1)}
  have hS : MeasurableSet S := by
    unfold S
    simp_rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Ioc
  have h := (measurePreserving_subtype_coe (μa:=volume) hS).comp
    (UnitAddTorus.measurePreserving_equivPiIoc (0 : Vec n))
  exact h.quasiMeasurePreserving.ae (ae_restrict_of_ae hf)

theorem ae_unique (ha : A.det ≠ 0) :
    ∀ᵐ x ∂μ n, ∀ u v : Vec n, circle u = x → circle v = x →
      squared (A *ᵥ u) = squared (A *ᵥ v) → u = v := by
  let b : (Fin n → ℤ) → Vec n := fun j i => j i
  let a : Tor n → Vec n := fun x => (UnitAddTorus.measurableEquivPiIoc (0 : Vec n) x).1
  have he (x : Tor n) : circle (a x) = x :=
    (UnitAddTorus.measurableEquivPiIoc (0 : Vec n)).symm_apply_apply x
  have hl (x : Tor n) (u : Vec n) (hu : circle u = x) : ∃ m, u = a x + b m := by
    choose m hm using circle_ker (hu.trans (he x).symm)
    exact ⟨m, by rw [← show u - a x = b m from funext hm,add_sub_cancel]⟩
  have hh : ∀ᵐ y : Vec n, ∀ i j, squared (A *ᵥ (y+b i)) =
      squared (A *ᵥ (y+b j)) → b i = b j :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => cost_distinct ha _ _
  filter_upwards [ae_circle_section hh] with x hx
  intro u v hu hv huv
  obtain ⟨i,rfl⟩ := hl x u hu
  obtain ⟨j,rfl⟩ := hl x v hv
  rw [hx i j huv]

end Inhomogeneous.Frame
end
open Filter Topology Finset Matrix
open scoped RealInnerProductSpace
noncomputable section
namespace Inhomogeneous.Frame
open scoped Classical
variable {n r s t : ℕ}
variable {I J K L : Type*} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
variable [DecidableEq I] [DecidableEq J] [DecidableEq K] [DecidableEq L]
set_option linter.unusedSectionVars false

variable {A : Mat n} {B : Mat r} {C : Mat 1} {W : Matrix (Fin r) (Fin 1) ℝ}

open MeasureTheory UnitAddTorus


open scoped ENNReal


lemma len_cont (v : Vec n) : Continuous (fun F : Mat n => squared (F *ᵥ v)) := by
  unfold squared
  fun_prop

lemma drift_bounds (F : Mat n) (hF : drift F ≤ 1/2) (v : Vec n) :
    squared v ≤ 2 * squared (F *ᵥ v) ∧ 2*squared (F *ᵥ v) ≤ 3*squared v := by
  have h := abs_le.mp (drift_bound F v)
  have hl := mul_le_mul_of_nonneg_right hF (sq_nonnegative v)
  constructor <;> linarith

lemma Q_drift_bound (ha : A.det ≠ 0) (F : Mat n) (hF : drift F ≤ 1) (x : Tor n) :
    |Q (F*A) x - Q A x| ≤ drift F * Q A x := by
  refine abs_le.mpr ⟨?_,by linarith [Q_drift ha F x]⟩
  obtain ⟨u,rfl⟩ := quotient_circle.surjective x
  simp only [Q_circle]
  rw [le_sub_iff_add_le]
  apply le_q
  intro z hz
  have h := (abs_le.mp (drift_bound F (A *ᵥ (u-z)))).1
  rw [Matrix.mulVec_mulVec] at h
  linarith [mul_le_mul_of_nonneg_left (q_le A u hz) (sub_nonneg.mpr hF)]

lemma stay_near (ha : A.det ≠ 0) (s : Selector A) :
    ∀ᵐ x ∂μ n, ∀ᶠ F : Mat n in 𝓝 1, Q (F*A) x = squared (F *ᵥ (s.physical x)) := by
  filter_upwards [ae_unique ha] with x hx
  let u := s.v x
  let S := {z : Vec n | ZVec z ∧ z ≠ 0 ∧ squared (A *ᵥ z) ≤ 8 * Q A x}
  have hi : S.Finite := short_finite ha _
  have he : ∀ᶠ F : Mat n in 𝓝 1, ∀ z ∈ S,
      squared (F *ᵥ (A *ᵥ u)) < squared (F *ᵥ (A *ᵥ (u-z))) := by
    apply (eventually_all_finite hi).2
    intro z hz
    have hl : squared (A *ᵥ u) ≤ squared (A *ᵥ (u-z)) := by
      rw [←show Q A x = squared (A *ᵥ u) from s.dist x, ←show circle u = x from s.repr x,Q_circle]
      exact q_le A _ hz.1
    have hn : squared (A *ᵥ u) ≠ squared (A *ᵥ (u-z)) := by
      intro e
      have hq : circle (u-z) = x := by
        rw [circle_sub,hz.1.circle_zero,sub_zero]
        exact s.repr x
      have hu := hx u _ (s.repr x) hq e
      exact hz.2.1 (by simpa using hu.symm)
    apply (isOpen_lt (len_cont _) (len_cont _)).eventually_mem
    change squared ((1 : Mat n) *ᵥ (A *ᵥ u)) < squared ((1 : Mat n) *ᵥ (A *ᵥ (u-z)))
    simpa using lt_of_le_of_ne hl hn
  have hd : ∀ᶠ F : Mat n in 𝓝 1, drift F < 1/2 :=
    drift_cont.continuousAt.eventually (Iio_mem_nhds (by simp [drift]))
  filter_upwards [he, hd] with F hf hd'
  have hl : circle u = x := s.repr x
  change Q (F*A) x = squared (F *ᵥ (A *ᵥ u))
  rw [←hl,Matrix.mulVec_mulVec]
  refine le_antisymm (Q_le_sq _ _) ?_
  rw [Q_circle]
  apply le_q
  intro z hz
  by_cases hh : z = 0
  · simp [hh]
  rw [← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
  by_contra! hbad
  have hz' : squared (A *ᵥ z) ≤ 8 * Q A x := by
    have hpar := sq_par A u (u-z)
    rw [sub_sub_cancel] at hpar
    rw [show Q A x = squared (A *ᵥ u) from s.dist x]
    linarith [(drift_bounds F hd'.le (A *ᵥ u)).2,(drift_bounds F hd'.le (A *ᵥ (u-z))).1,
      sq_nonnegative (A *ᵥ (u+(u-z)))]
  exact (hf z ⟨hz,hh,hz'⟩).not_ge hbad.le

end Inhomogeneous.Frame
end

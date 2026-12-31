import Lipecki.Section

/-! Splitting an extension of a Dirac law along a clopen subset.
Both normalized restrictions have the same Dirac marginal. -/
open Set Filter Topology
noncomputable section
namespace Lipecki
open MeasureTheory TopologicalSpace

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
variable {q : C(Y,X)} {s : C(X,Y)} {μ : Charge X} {ν τ σ : Charge Y} {x : X}

variable [CompactSpace Y]

def cut (U : Clopens Y) : C(Y,ℝ) →L[ℝ] C(Y,ℝ) where
  toFun f := flag U * f
  map_add' _ _ := mul_add _ _ _
  map_smul' c f := by
    ext z
    simp only [ContinuousMap.mul_apply,ContinuousMap.smul_apply,smul_eq_mul,RingHom.id_apply]
    ring
  cont := continuous_const.mul continuous_id

def conditional (ν : Charge Y) (U : Clopens Y) : Charge Y :=
  (ν (flag U))⁻¹ • transpose (cut U) ν

@[simp] theorem conditional_eval (ν : Charge Y) (U : Clopens Y) (f : C(Y,ℝ)) :
    conditional ν U f = (ν (flag U))⁻¹ * ν (flag U * f) := rfl

omit [CompactSpace Y] in
theorem flag_sum (U : Clopens Y) : flag U + flag Uᶜ = 1 := by
  ext y
  by_cases h : y ∈ U
  · rw [ContinuousMap.add_apply,flag_one h,flag_zero (U:=Uᶜ) (fun b => b h)]
    exact add_zero _
  rw [ContinuousMap.add_apply,flag_zero h,flag_one (U:=Uᶜ) h]
  exact zero_add _

omit [CompactSpace Y] in
theorem flag_sq (U : Clopens Y) : flag U * flag U = flag U := by
  ext y
  rw [ContinuousMap.mul_apply]
  by_cases h : y ∈ U
  · rw [flag_one h,mul_one]
  rw [flag_zero h,mul_zero]

omit [CompactSpace Y] in
theorem restriction_marginal (h : IsLift q (dirac x) ν) (U : Clopens Y) (f : C(X,ℝ)) :
    ν (flag U * f.comp q) = f x * ν (flag U) := by
  let H := distanceTest f (ContinuousMap.const X (f x))
  have v : ν (H.comp q) = 0 := by
    rw [h.2]
    change |f x - f x| = 0
    simp
  have e : ν (flag U * f.comp q) = ν (f x • flag U) := by
    apply h.1.equal_of_bound _ v
    intro y
    change |flag U y * f (q y) - f x * flag U y| ≤ |f (q y) - f x|
    by_cases d : y ∈ U
    · rw [flag_one d,one_mul,mul_one]
    rw [flag_zero d,zero_mul,mul_zero,sub_self,abs_zero]
    exact abs_nonneg _
  rw [e,map_smul,smul_eq_mul]

theorem conditional_lift (h : IsLift q (dirac x) ν) (U : Clopens Y)
    (a : 0 < ν (flag U)) : IsLift q (dirac x) (conditional ν U) := by
  refine ⟨fun f v => ?_,fun f => ?_⟩
  · rw [conditional_eval]
    exact mul_nonneg (inv_nonneg.mpr a.le) (h.1 _ (fun y => mul_nonneg (flag_nonneg U y) (v y)))
  rw [conditional_eval,restriction_marginal h,mul_comm (f x),←mul_assoc,
    inv_mul_cancel₀ a.ne',one_mul,dirac_apply]

omit [CompactSpace Y] in
theorem mass_compl (h : IsLift q (dirac x) ν) (U : Clopens Y) :
    ν (flag Uᶜ) = 1 - ν (flag U) := by
  have e := congrArg ν (flag_sum U)
  rw [map_add,h.extends.mass] at e
  exact eq_sub_of_add_eq' e

theorem extreme_indicator (h : ExtremeLift q (dirac x) ν) (U : Clopens Y) :
    ν (flag U) = 0 ∨ ν (flag U) = 1 := by
  have a := h.1.1 _ (flag_nonneg U)
  have b := h.1.1 _ (flag_nonneg Uᶜ)
  have c := mass_compl h.1 U
  rcases a.eq_or_lt with t|t
  · exact .inl t.symm
  right
  rcases b.eq_or_lt with u|u
  · exact (sub_eq_zero.mp (c.symm.trans u.symm)).symm
  have v : ν (flag U) < 1 := sub_pos.mp (c ▸ u)
  have eq : ν = ν (flag U) • conditional ν U + (1 - ν (flag U)) • conditional ν Uᶜ := by
    rw [←c,conditional,conditional,smul_smul,smul_smul,mul_inv_cancel₀ t.ne',
      mul_inv_cancel₀ u.ne',one_smul,one_smul]
    apply charge_ext
    intro f
    change ν f = ν (flag U * f) + ν (flag Uᶜ * f)
    rw [←map_add,←add_mul,flag_sum,one_mul]
  have l := (h.2 _ t v _ _ (conditional_lift h.1 U t) (conditional_lift h.1 Uᶜ u) eq).1
  calc
    ν (flag U) = conditional ν U (flag U) := congrArg (fun ρ : Charge Y => ρ (flag U)) l.symm
    _ = 1 := by rw [conditional_eval,flag_sq,inv_mul_cancel₀ t.ne']

end Lipecki

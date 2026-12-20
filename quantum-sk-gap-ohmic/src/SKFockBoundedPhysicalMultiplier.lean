module

public import SKPhysicalBoundedComposition

@[expose] public section


noncomputable section

namespace SK.PhysicalRenewal.Mehl

open Filter MeasureTheory
open scoped ENNReal NNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem bounded_coordinate_mul_memLp (q : X→ℝ) (hq : Measurable q)
    (C : ℝ) (h : ∀ x, |q x|≤C) (u : Lp ℝ 2 μ) :
    MemLp (fun x=>q x*u x) 2 μ := by
  apply ((Lp.memLp u).const_mul C).mono (hq.aestronglyMeasurable.mul (Lp.aestronglyMeasurable u))
  exact ae_of_all _ (fun x=>by
    change ‖q x*u x‖≤‖C*u x‖
    rw [norm_mul,Real.norm_eq_abs (q x),norm_mul]
    exact mul_le_mul_of_nonneg_right ((h x).trans (le_abs_self C)) (norm_nonneg (u x)))

def boundedCoordinateMulLinear (q : X→ℝ) (hq : Measurable q) (C : ℝ)
    (h : ∀ x, |q x|≤C) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 μ where
  toFun u := (bounded_coordinate_mul_memLp q hq C h u).toLp _
  map_add' u v := by
    apply Lp.ext
    filter_upwards [(bounded_coordinate_mul_memLp q hq C h (u+v)).coeFn_toLp,
      (bounded_coordinate_mul_memLp q hq C h u).coeFn_toLp,
      (bounded_coordinate_mul_memLp q hq C h v).coeFn_toLp,
      Lp.coeFn_add u v,Lp.coeFn_add ((bounded_coordinate_mul_memLp q hq C h u).toLp _)
        ((bounded_coordinate_mul_memLp q hq C h v).toLp _)] with x ha hb hc hsum hS
    change ((bounded_coordinate_mul_memLp q hq C h (u+v)).toLp _) x =
      (((bounded_coordinate_mul_memLp q hq C h u).toLp _)+
        ((bounded_coordinate_mul_memLp q hq C h v).toLp _)) x
    rw [ha,hS]
    change q x*(u+v) x =
      ((bounded_coordinate_mul_memLp q hq C h u).toLp _) x+
        ((bounded_coordinate_mul_memLp q hq C h v).toLp _) x
    rw [hb,hc]
    change (u+v) x=u x+v x at hsum
    rw [hsum,mul_add]
  map_smul' c u := by
    apply Lp.ext
    filter_upwards [(bounded_coordinate_mul_memLp q hq C h (c • u)).coeFn_toLp,
      (bounded_coordinate_mul_memLp q hq C h u).coeFn_toLp,Lp.coeFn_smul c u,
      Lp.coeFn_smul c ((bounded_coordinate_mul_memLp q hq C h u).toLp _)] with x ha hb hs hS
    change ((bounded_coordinate_mul_memLp q hq C h (c • u)).toLp _) x =
      (c • ((bounded_coordinate_mul_memLp q hq C h u).toLp _)) x
    rw [ha,hS]
    change q x*(c • u) x=c*((bounded_coordinate_mul_memLp q hq C h u).toLp _) x
    rw [hb]
    change (c • u) x=c*u x at hs
    rw [hs]
    ring

/-- Literal bounded physical endpoint multiplication, without a
point-evaluation definition on all a.e. choices or any finite Fock cutoff. -/
def boundedCoordinateMul (q : X→ℝ) (hq : Measurable q) (C : ℝ)
    (hC : 0≤C) (h : ∀ x,|q x|≤C) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (boundedCoordinateMulLinear q hq C h).mkContinuous C (fun u=>by
    calc
      _ ≤ ‖C • u‖ := by
        apply Lp.norm_le_norm_of_ae_le
        filter_upwards [(bounded_coordinate_mul_memLp q hq C h u).coeFn_toLp,
          Lp.coeFn_smul C u] with x hx hcx
        change ‖((bounded_coordinate_mul_memLp q hq C h u).toLp _) x‖≤‖(C • u) x‖
        rw [hx,hcx]
        change ‖q x*u x‖≤‖C*u x‖
        rw [norm_mul,norm_mul,Real.norm_eq_abs (q x),Real.norm_of_nonneg hC]
        exact mul_le_mul_of_nonneg_right (h x) (norm_nonneg _)
      _ = _ := by rw [norm_smul,Real.norm_of_nonneg hC])

theorem bounded_coordinate_mul_ae (q : X→ℝ) (hq : Measurable q) (C : ℝ)
    (hC : 0≤C) (h : ∀ x,|q x|≤C) (u : Lp ℝ 2 μ) :
    boundedCoordinateMul q hq C hC h u =ᵐ[μ] (fun x=>q x*u x) :=
  (bounded_coordinate_mul_memLp q hq C h u).coeFn_toLp

theorem bounded_coordinate_mul_norm_le (q : X→ℝ) (hq : Measurable q) (C : ℝ)
    (hC : 0≤C) (h : ∀ x,|q x|≤C) :
    ‖(boundedCoordinateMul q hq C hC h : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖≤C :=
  LinearMap.mkContinuous_norm_le _ hC _

def BoundedPhysicalKernel.leftMulMark {w : X→ℝ} (_hw : ∀ x,0≤w x)
    (k : BoundedPhysicalKernel w) (q : X→ℝ) (hq : Measurable q) (C : ℝ)
    (hC : 0≤C) (h : ∀ x,|q x|≤C) : BoundedPhysicalKernel w where
  value x y := q x*k.value x y
  jointly := (hq.comp measurable_fst).mul k.jointly
  bound := C*k.bound
  nonneg := mul_nonneg hC k.nonneg
  dom x y := by
    rw [abs_mul]
    calc
      _ ≤ C*(k.bound*w x*w y) :=
        mul_le_mul (h x) (k.dom x y) (abs_nonneg _) hC
      _ = _ := by ring

theorem bounded_physical_left_mul_mark_operator [SFinite μ] {w : X→ℝ} (hw : ∀ x,0≤w x)
    (hm : Measurable w) (hL : MemLp w 2 μ)
    (k : BoundedPhysicalKernel w) (q : X→ℝ) (hq : Measurable q) (C : ℝ) (hC : 0≤C)
    (h : ∀ x,|q x|≤C) :
    ((k.leftMulMark hw q hq C hC h).toPhysical hm hL).operator =
      (boundedCoordinateMul q hq C hC h).comp (k.toPhysical hm hL).operator := by
  ext u : 1
  apply Lp.ext
  have hk := (k.toPhysical hm hL).operator_ae u
  have hl := ((k.leftMulMark hw q hq C hC h).toPhysical hm hL).operator_ae u
  have hm' := bounded_coordinate_mul_ae q hq C hC h ((k.toPhysical hm hL).operator u)
  filter_upwards [hk,hl,hm'] with x h₁ h₂ h₃
  change ((k.leftMulMark hw q hq C hC h).toPhysical hm hL).operator u x =
    boundedCoordinateMul q hq C hC h ((k.toPhysical hm hL).operator u) x
  rw [h₂,h₃,h₁]
  change (∫ y,(q x*k.value x y)*u y ∂μ)=q x*(∫ y,k.value x y*u y ∂μ)
  simp_rw [mul_assoc,integral_const_mul]

end SK.PhysicalRenewal.Mehl

#print axioms SK.PhysicalRenewal.Mehl.bounded_coordinate_mul_norm_le
#print axioms SK.PhysicalRenewal.Mehl.bounded_physical_left_mul_mark_operator

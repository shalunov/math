module
public import SKR102StrictLocalPressureUpper

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace
namespace SK

variable {Γ β t : ℝ} {C Y : Kern}

/-- A genuine optimizer in a strictly curved scalar basin must be the
canonical point, if one knows the actual lower bound at that point.
The input lower bound concerns the original amplitude pressure, not
the unconstrained scalar or annealed supremum. -/
theorem r102_actual_realization_of_ring_growth_and_lower (hg : 0≤Γ) (hb : 0<β) (ht : 0<t)
    (y : Y∈ampCenters Γ β t) {κ : ℝ} (strict : 4*circleScale β t*κ<1)
    (lower : ringFree Γ β (ringField β t C)-circleScale β t*‖C‖^2≤ampLimit Γ β t)
    (growth : ringFree Γ β (ringField β t Y) ≤ ringFree Γ β (ringField β t C) +
      inner ℝ (ringField β t Y-ringField β t C) C +κ*‖ringField β t Y-ringField β t C‖^2) :
    Y=C ∧ C∈ampCenters Γ β t ∧
      ampLimit Γ β t=ringFree Γ β (ringField β t C)-circleScale β t*‖C‖^2 := by
  let a := circleScale β t
  have a0 : 0<a := by unfold a circleScale; positivity
  have u : ringField β t Y-ringField β t C=(2*a) • (Y-C) := by rw [ringField,ringField,smul_sub]
  have inner_eq : inner ℝ (ringField β t Y-ringField β t C) C =
      2*a*(inner ℝ Y C-‖C‖^2) := by
    rw [u,real_inner_smul_left,inner_sub_left,real_inner_self_eq_norm_sq]
  have norm_eq : ‖ringField β t Y-ringField β t C‖^2=(2*a)^2*‖Y-C‖^2 := by
    rw [u,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),mul_pow]
  have p := amplitude_upper hg hb ht y
  have diff : ‖Y-C‖^2=‖Y‖^2-2*inner ℝ Y C+‖C‖^2 := norm_sub_sq_real Y C
  have e : ampLimit Γ β t ≤ ringFree Γ β (ringField β t C)-a*‖C‖^2 -
      (a*(1-4*a*κ))*‖Y-C‖^2 := by
    rw [inner_eq,norm_eq] at growth
    change ampLimit Γ β t≤ringFree Γ β (ringField β t Y)-a*‖Y‖^2 at p
    calc
      _ ≤ ringFree Γ β (ringField β t C)+2*a*(inner ℝ Y C-‖C‖^2)+
          κ*((2*a)^2*‖Y-C‖^2)-a*‖Y‖^2 := by linarith only [p,growth]
      _ = _ := by rw [diff]; ring
  have c0 : 0<a*(1-4*a*κ) := mul_pos a0 (sub_pos.mpr strict)
  have z : ‖Y-C‖^2=0 := by
    by_contra h
    have hz : 0<‖Y-C‖^2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm h)
    change ringFree Γ β (ringField β t C)-a*‖C‖^2≤ampLimit Γ β t at lower
    linarith only [e,lower,mul_pos c0 hz]
  have h : Y=C := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (Y-C)] : ‖Y-C‖=0))
  refine ⟨h,h ▸ y, le_antisymm ?_ lower⟩
  simpa only [a,z,mul_zero,sub_zero] using e

/-- True smaller-amplitude pressure and canonical optimizer realization
from genuine basin entry and the actual canonical pressure lower.
Every L² optimizer in the indicated basin is identified, without a
small-β cut or a requirement of stationarity for that optimizer. -/
theorem r102_local_canonical_optimizer_of_strict_ring (hg : 0<Γ) (hb : 0<β)
    (ht : 0<t) (hle : t≤1) (C : Kern)
    (fixed : ringFixed Γ β (ringField β t C) C)
    (pos : ∀ᵐ y ∂clock2,0≤ringField β t C y)
    {χ : ℝ} {c : ℝ→ℝ} (pc : Function.Periodic c β) (cn : ∀u,0≤c u) (χ0 : 0≤χ) (χ1 : χ<1)
    (mass : (∫ u in 0..β,c u)≤χ)
    (base : ∀ y : ℝ×ℝ, y.1∈Icc (0:ℝ) 1 → y.2∈Icc (0:ℝ) 1 →
      r102RingCov Γ β (ringField β t C) y=r102CircleDyad β c y)
    (lower : ringFree Γ β (ringField β t C)-circleScale β t*‖C‖^2≤ampLimit Γ β t) :
    ∃ ρ : ℝ, 0<ρ ∧ ∀ Y ∈ ampCenters Γ β t, ‖ringField β t Y-ringField β t C‖<ρ →
      Y=C ∧ C∈ampCenters Γ β t ∧
      ampLimit Γ β t=ringFree Γ β (ringField β t C)-circleScale β t*‖C‖^2 := by
  have v := r102_strict_ring_dyad_variance hg hb (ringField β t C) pos pc cn χ0 mass base
  have q : β^2*(2*(χ/β)^2/2)=χ^2 := by field_simp [hb.ne']
  have p : β^2*(2*(χ/β)^2/2)<1 := by
    rw [q]
    simpa using pow_lt_pow_left₀ χ1 χ0 (n:=2) (by decide)
  obtain ⟨ρ,κ,hr,hk,s,g⟩ := r102_ring_local_growth_of_strict_variance hg.le hb (by positivity) p v fixed
  refine ⟨ρ,hr,fun Y hy hs=>?_⟩
  have eq : 4*circleScale β t=t^2*β^2 := by unfold circleScale; ring
  have t2 : t^2≤1 := by simpa using pow_le_pow_left₀ ht.le hle 2
  have k0 : 0≤β^2*κ := mul_nonneg (sq_nonneg β) hk
  apply r102_actual_realization_of_ring_growth_and_lower hg.le hb ht hy _ lower (g _ hs)
  rw [eq,mul_assoc]
  exact (mul_le_of_le_one_left k0 t2).trans_lt s

end SK
end
end
#print axioms SK.r102_actual_realization_of_ring_growth_and_lower
#print axioms SK.r102_local_canonical_optimizer_of_strict_ring

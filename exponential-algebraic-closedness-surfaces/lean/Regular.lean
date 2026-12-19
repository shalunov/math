module
public import Sheets
public import Mathlib.RingTheory.Polynomial.GaussLemma
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

namespace Branch
open Polynomial

open scoped nonZeroDivisors
open IsLocalization
variable {P : Eqn}
def Regular (P : Eqn) (z : ℂ) := ∀ y, val P z y = 0 → val (derivative P) z y ≠ 0


/-- Clear a Bezout identity over the rational function field. -/
theorem clear_pair {Q : Eqn} (hc : IsCoprime
    (P.map (algebraMap ℂ[X] (FractionRing ℂ[X])))
    (Q.map (algebraMap ℂ[X] (FractionRing ℂ[X])))) :
    ∃ d : ℂ[X], d ≠ 0 ∧ ∃ U V : Eqn, U * P + V * Q = C d := by
  let K := FractionRing ℂ[X]
  let i := algebraMap ℂ[X] K
  obtain ⟨U,V,h⟩ := hc
  change U * P.map i + V * Q.map i = 1 at h
  obtain ⟨a,ha,hu⟩ := integerNormalization_spec ℂ[X]⁰ U
  obtain ⟨b,hb,hv⟩ := integerNormalization_spec ℂ[X]⁰ V
  refine ⟨a*b,mul_ne_zero (nonZeroDivisors.ne_zero ha) (nonZeroDivisors.ne_zero hb),
    C b * integerNormalization ℂ[X]⁰ U,C a * integerNormalization ℂ[X]⁰ V,?_⟩
  apply Polynomial.map_injective i (IsFractionRing.injective _ _)
  rw [← algebraMap_smul K a U,smul_eq_C_mul] at hu
  rw [← algebraMap_smul K b V,smul_eq_C_mul] at hv
  change Polynomial.map i _ = C (i a) * U at hu
  change Polynomial.map i _ = C (i b) * V at hv
  simp only [Polynomial.map_add,Polynomial.map_mul,map_C,hu,hv,map_mul]
  linear_combination (C (i a) * C (i b)) * h

theorem bezout (hm : P.Monic) (hi : Irreducible P) :
    ∃ d : ℂ[X], d ≠ 0 ∧ ∃ U V : Eqn, U * P + V * derivative P = C d := by
  let K := FractionRing ℂ[X]
  have hir := (hm.isPrimitive.irreducible_iff_irreducible_map_fraction_map (K := K)).mp hi
  apply clear_pair
  rw [← derivative_map]
  exact hir.separable

theorem regular_cofinite (hm : P.Monic) (hi : Irreducible P) :
    ∀ᶠ z in cofinite, Regular P z := by
  obtain ⟨d,hd,U,V,h⟩ := bezout hm hi
  have he : {z | d.IsRoot z}ᶜ ∈ (cofinite : Filter ℂ) :=
    mem_cofinite.mpr (by rw [compl_compl]; exact finite_setOfPred_isRoot hd)
  filter_upwards [he] with z hz y hy hy'
  have h0 := congrArg (fun T => val T z y) h
  apply hz
  simp only [val,spec,Polynomial.map_add,Polynomial.map_mul,map_C,eval_add,eval_mul,
    eval_C,coe_evalRingHom] at hy hy' h0
  rw [hy,hy',mul_zero,mul_zero,add_zero] at h0
  exact h0.symm

def disk (r : ℝ) : Set ℂ := ball 0 r ∩ {0}ᶜ

theorem regular_disk (hm : P.Monic) (hi : Irreducible P) :
    ∃ r > 0, ∀ z ∈ disk r, Regular P z :=
  Metric.mem_nhdsWithin_iff.mp ((regular_cofinite hm hi).filter_mono (nhdsNE_le_cofinite 0))


variable {r : ℝ}

theorem open_proj (hm : P.Monic) (q : locus P r) (hq : proj q ∈ ball 0 r) :
    𝓝 (proj q) ≤ Filter.map proj (𝓝 q) := by
  intro s hs
  obtain ⟨ε,hε,hs⟩ := Metric.mem_nhds_iff.mp (Filter.mem_map.mp hs)
  have hv := root_near hm q.property.2 hε
  filter_upwards [hv,ball_mem_nhds (proj q) hε,isOpen_ball.mem_nhds hq] with z hz ha hb
  obtain ⟨w,hw,hbw⟩ := hz
  let p : locus P r := ⟨(z,w),ball_subset_closedBall hb,hw⟩
  suffices p ∈ proj ⁻¹' s from this
  apply hs
  change max (dist z (proj q)) (dist w q.val.2) < ε
  exact max_lt ha hbw

theorem inj_proj {q : locus P r} (hq : Regular P (proj q)) :
    ∃ s ∈ 𝓝 q, InjOn proj s := by
  have h := unique_local (hq _ q.property.2)
  obtain ⟨ε,hε,he⟩ := Metric.mem_nhds_iff.mp h
  refine ⟨_,ball_mem_nhds q hε,fun u hu v hv heq => ?_⟩
  change max (dist (proj u) (proj q)) (dist u.val.2 q.val.2) < ε at hu
  change max (dist (proj v) (proj q)) (dist v.val.2 q.val.2) < ε at hv
  have hmem : (proj u,u.val.2,v.val.2) ∈ ball (proj q,q.val.2,q.val.2) ε :=
    max_lt (max_lt_iff.mp hu).1 (max_lt (max_lt_iff.mp hu).2 (max_lt_iff.mp hv).2)
  apply Subtype.ext
  exact Prod.ext heq (he hmem u.property.2 (by
    change val P (proj u) v.val.2 = 0
    rw [heq]
    exact v.property.2))

end Branch
end EAC.ResultI
end

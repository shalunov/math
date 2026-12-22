module

public import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Strong rational separation of a joint finite quota obstruction. -/

public section

open scoped BigOperators Classical
open Set

namespace InvariantsUniversality.Transport.Quotas

variable {S I : Type*} [TopologicalSpace S]

/-- Observations have a convex downward image; this formulation includes
jointly affine observations on a convex domain and also simultaneous
concave observations. The same witness must work for every observation. -/
@[expose] def JointQuotaMix (g : I → S → ℝ) : Prop :=
  ∀ (x y : S) (a b : ℝ), 0 ≤ a → 0 ≤ b → a + b = 1 →
    ∃ z : S, ∀ i, a * g i x + b * g i y ≤ g i z

private theorem eval_finite_dual [Fintype I] (L : StrongDual ℝ (I → ℝ)) (p : I → ℝ) :
    L p = ∑ i, p i * L (Pi.single i 1) := by
  classical
  have h : (∑ i, p i • (Pi.single i (1 : ℝ) : I → ℝ)) = p := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  calc
    L p = L (∑ i, p i • (Pi.single i (1 : ℝ) : I → ℝ)) := congrArg L h.symm
    _ = _ := by simp only [map_sum, map_smul, smul_eq_mul]

/-- A finite unrealizable quota vector has a nonnegative rational separating
test, with strict uniform gap on all actual points. -/
theorem finite_rational_quota_separation [Fintype I] [CompactSpace S] [Nonempty S]
    (g : I → S → ℝ) (c : I → ℝ) (husc : ∀ i, UpperSemicontinuous (g i))
    (hmix : JointQuotaMix g) (h : ¬∃ x : S, ∀ i, c i ≤ g i x) :
    ∃ r : I → ℚ, (∀ i, 0 ≤ r i) ∧
      ∀ x : S, (∑ i, (r i : ℝ) * g i x) < ∑ i, (r i : ℝ) * c i := by
  classical
  let D : Set (I → ℝ) := {p | ∃ x : S, ∀ i, p i ≤ g i x}
  have hD : IsClosed D := by
    let P : Set (S × (I → ℝ)) := ⋂ i, (fun z => (z.1,z.2 i)) ⁻¹' {z : S × ℝ | z.2 ≤ g i z.1}
    have hP : IsClosed P := isClosed_iInter fun i =>
      (husc i).IsClosed_hypograph.preimage (continuous_fst.prodMk
        ((continuous_apply i).comp continuous_snd))
    have hDP : Prod.snd '' P = D := by
      ext p
      constructor
      · rintro ⟨⟨x,p'⟩, hx, rfl⟩
        exact ⟨x, fun i => mem_iInter.mp hx i⟩
      · rintro ⟨x,hx⟩
        exact ⟨(x,p), mem_iInter.mpr hx, rfl⟩
    rw [← hDP]
    exact isClosedMap_snd_of_compactSpace P hP
  have hDconv : Convex ℝ D := by
    intro p hp q hq a b ha hb hab
    obtain ⟨x,hx⟩ := hp
    obtain ⟨y,hy⟩ := hq
    obtain ⟨z,hz⟩ := hmix x y a b ha hb hab
    refine ⟨z, fun i => ?_⟩
    change a * p i + b * q i ≤ g i z
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx i) ha)
      (mul_le_mul_of_nonneg_left (hy i) hb)).trans (hz i)
  obtain ⟨L,u,hL,hu⟩ := geometric_hahn_banach_closed_point (x := c) hDconv hD h
  have hs (p : I → ℝ) (hp : p ∈ D) : L p < u := hL p hp
  have huc : u < L c := hu
  let a : I → ℝ := fun i => L (Pi.single i 1)
  have ha (i : I) : 0 ≤ a i := by
    by_contra! hn
    let x₀ : S := Classical.choice ‹Nonempty S›
    let p : I → ℝ := fun j => g j x₀
    have hpu : L p < u := hs p ⟨x₀, fun _ => le_rfl⟩
    let t : ℝ := (u - L p + 1) / (-a i)
    have ht : 0 ≤ t := div_nonneg (by linarith) (by linarith)
    have hpt : p - t • Pi.single i (1 : ℝ) ∈ D := by
      refine ⟨x₀, fun j => ?_⟩
      change p j - t * (Pi.single i (1 : ℝ) : I → ℝ) j ≤ p j
      have hsingle : 0 ≤ (Pi.single i (1 : ℝ) : I → ℝ) j := by by_cases e : j = i <;> simp [e]
      linarith [mul_nonneg ht hsingle]
    have hsep := hs _ hpt
    rw [map_sub, map_smul, smul_eq_mul] at hsep
    change L p - t * a i < u at hsep
    have hprod : t * a i = -(u - L p + 1) := by
      dsimp [t]
      field_simp [hn.ne]
    rw [hprod] at hsep
    linarith
  let Δ : ℝ := L c - u
  have hΔ : 0 < Δ := sub_pos.mpr huc
  have hcore (x : S) : (∑ i, a i * (g i x - c i)) < -Δ := by
    have hsep := hs (fun i => g i x) ⟨x,fun _ => le_rfl⟩
    rw [eval_finite_dual] at hsep
    simp only [mul_sub, Finset.sum_sub_distrib]
    have heq : L c = ∑ i, a i * c i := by
      rw [eval_finite_dual]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    dsimp [Δ]
    rw [heq]
    have hs' : (∑ i, a i * g i x) < u := by
      simpa only [a, mul_comm] using hsep
    linarith
  have hbound (i : I) : ∃ b : ℝ, ∀ x, g i x - c i ≤ b := by
    obtain ⟨z,_,hz⟩ := ((husc i).upperSemicontinuousOn (univ : Set S)).exists_isMaxOn univ_nonempty isCompact_univ
    exact ⟨g i z - c i, fun x => sub_le_sub_right (hz (mem_univ x)) _⟩
  choose b hb using hbound
  obtain ⟨B₀,hB₀⟩ := (Set.finite_range b).bddAbove
  let B := max B₀ 1
  have hB : 0 < B := zero_lt_one.trans_le (le_max_right _ _)
  have hbnd (i : I) (x : S) : g i x - c i ≤ B :=
    (hb i x).trans ((hB₀ (mem_range_self i)).trans (le_max_left _ _))
  let η : ℝ := Δ / (2 * ((Fintype.card I : ℝ) + 1))
  have hη : 0 < η := by dsimp [η]; positivity
  let δ : ℝ := η / B
  have hδ : 0 < δ := div_pos hη hB
  have hx (i : I) : ∃ q : ℚ, a i < (q : ℝ) ∧ (q : ℝ) < a i + δ :=
    exists_rat_btwn (lt_add_of_pos_right _ hδ)
  choose q hqa haq using hx
  refine ⟨q, fun i => Rat.cast_nonneg.mp ((ha i).trans (hqa i).le), fun x => ?_⟩
  have hp (i : I) : ((q i : ℝ) - a i) * (g i x - c i) ≤ η := by
    calc
      _ ≤ ((q i : ℝ) - a i) * B :=
        mul_le_mul_of_nonneg_left (hbnd i x) (sub_nonneg.mpr (hqa i).le)
      _ ≤ δ * B := mul_le_mul_of_nonneg_right (by linarith [haq i]) hB.le
      _ = η := div_mul_cancel₀ _ hB.ne'
  have hpSum : (∑ i, ((q i : ℝ) - a i) * (g i x - c i)) ≤ Δ / 2 := by
    calc
      _ ≤ ∑ _ : I, η := Finset.sum_le_sum fun i _ => hp i
      _ = (Fintype.card I : ℝ) * η := by simp
      _ ≤ ((Fintype.card I : ℝ) + 1) * η := by gcongr; linarith
      _ = Δ / 2 := by
        dsimp [η]
        field_simp
  have hcombined : (∑ i, (q i : ℝ) * (g i x - c i)) < 0 := by
    have heq : (∑ i, a i * (g i x - c i)) + (∑ i, ((q i : ℝ) - a i) * (g i x - c i)) =
        ∑ i, (q i : ℝ) * (g i x - c i) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring
    linarith [hcore x]
  simp only [mul_sub, Finset.sum_sub_distrib] at hcombined
  linarith

end InvariantsUniversality.Transport.Quotas


module

public import IntegerTransfer
public import FiniteHall

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite weighted transport by separation of its compact row/column/score image.
This needs neither measure-space imports nor a finite LP axiom. -/

public section
open scoped BigOperators Classical
open Set
open InvariantsUniversality.Transport.ThresholdRounding

namespace InvariantsUniversality.Transport.FiniteWeighted

variable {X Y : Type*} [Fintype X] [Fintype Y]

abbrev IsCoupling (a : X → ℝ) (b : Y → ℝ) (p : X × Y → ℝ) : Prop :=
  FiniteHall.IsFullPlan a b (fun x y => p (x, y))

@[expose] def score (w : X → Y → ℤ) (p : X × Y → ℝ) : ℝ :=
  ∑ x, ∑ y, p (x, y) * (w x y : ℝ)

private def rows (p : X × Y → ℝ) (x : X) : ℝ := ∑ y, p (x, y)
private def cols (p : X × Y → ℝ) (y : Y) : ℝ := ∑ x, p (x, y)
private abbrev Profile (X Y : Type*) := (X → ℝ) × (Y → ℝ) × ℝ

private noncomputable def profile (w : X → Y → ℤ) : (X × Y → ℝ) →ₗ[ℝ] Profile X Y where
  toFun p := (rows p, cols p, score w p)
  map_add' p q := by
    apply Prod.ext
    · funext x
      change rows (p + q) x = rows p x + rows q x
      simp only [rows, Pi.add_apply, Finset.sum_add_distrib]
    · apply Prod.ext
      · funext y
        change cols (p + q) y = cols p y + cols q y
        simp only [cols, Pi.add_apply, Finset.sum_add_distrib]
      · change score w (p + q) = score w p + score w q
        simp only [score, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r p := by
    apply Prod.ext
    · funext x
      change rows (r • p) x = r * rows p x
      simp only [rows, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    · apply Prod.ext
      · funext y
        change cols (r • p) y = r * cols p y
        simp only [cols, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      · change score w (r • p) = r * score w p
        simp only [score, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

private theorem profile_continuous (w : X → Y → ℤ) : Continuous (profile w) :=
  (profile w).continuous_of_finiteDimensional

private theorem profile_apply (w : X → Y → ℤ) (p : X × Y → ℝ) :
    profile w p = (rows p, cols p, score w p) := rfl

private def probBody (Z : Type*) [Fintype Z] : Set (Z → ℝ) :=
  Set.Icc 0 1 ∩ {p | ∑ z, p z = 1}

private noncomputable def totalL (Z : Type*) [Fintype Z] : (Z → ℝ) →ₗ[ℝ] ℝ where
  toFun p := ∑ z, p z
  map_add' p q := by simp only [Pi.add_apply, Finset.sum_add_distrib]
  map_smul' r p := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

private theorem isCompact_probBody (Z : Type*) [Fintype Z] : IsCompact (probBody Z) :=
  isCompact_Icc.inter_right (isClosed_eq (totalL Z).continuous_of_finiteDimensional
    continuous_const)

private theorem convex_probBody (Z : Type*) [Fintype Z] : Convex ℝ (probBody Z) :=
  (convex_Icc 0 1).inter ((convex_singleton (1 : ℝ)).linear_preimage (totalL Z))

private theorem simplex_of_coupling {a : X → ℝ} {b : Y → ℝ} {p : X × Y → ℝ}
    (ha : (∑ x, a x) = 1) (hp : IsCoupling a b p) : p ∈ probBody (X × Y) := by
  have hs : (∑ z, p z) = 1 := by
    rw [Fintype.sum_prod_type]
    simpa only [hp.row_eq] using ha
  refine ⟨⟨fun z => hp.nonneg z.1 z.2, fun z => ?_⟩, hs⟩
  have h := Finset.single_le_sum (fun q _ => hp.nonneg q.1 q.2) (Finset.mem_univ z)
  exact h.trans_eq hs

theorem score_le_price {a : X → ℝ} {b : Y → ℝ} {w : X → Y → ℤ} {p : X × Y → ℝ}
    (hp : IsCoupling a b p) {f : X → ℝ} {g : Y → ℝ}
    (h : ∀ x y, (w x y : ℝ) ≤ f x + g y) : score w p ≤ priceCost a b f g := by
  calc
    _ ≤ ∑ x, ∑ y, p (x, y) * (f x + g y) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_left (h x y) (hp.nonneg x y)
    _ = ((∑ x, ∑ y, p (x, y) * f x) + ∑ x, ∑ y, p (x, y) * g y) := by
      simp only [mul_add, Finset.sum_add_distrib]
    _ = priceCost a b f g := by
      unfold priceCost
      congr 1
      · simp_rw [← Finset.sum_mul, hp.row_eq]
      · rw [Finset.sum_comm]
        simp_rw [← Finset.sum_mul, hp.col_eq]

/-- The normalized finite primal maximum exists, for real rather than rational budgets. -/
theorem exists_max_score (a : X → ℝ) (b : Y → ℝ) (w : X → Y → ℤ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y)
    (ha1 : (∑ x, a x) = 1) (hb1 : (∑ y, b y) = 1) :
    ∃ p : X × Y → ℝ, IsCoupling a b p ∧
      ∀ q : X × Y → ℝ, IsCoupling a b q → score w q ≤ score w p := by
  classical
  let S : Set (X × Y → ℝ) :=
    (probBody (X × Y) ∩ {p | rows p = a}) ∩ {p | cols p = b}
  have hR : Continuous (fun p : X × Y → ℝ => rows p) := (profile_continuous w).fst
  have hC : Continuous (fun p : X × Y → ℝ => cols p) := (profile_continuous w).snd.fst
  have hW : Continuous (score w) := (profile_continuous w).snd.snd
  have hcomp : IsCompact S := ((isCompact_probBody (X × Y)).inter_right
    (isClosed_eq hR continuous_const)).inter_right (isClosed_eq hC continuous_const)
  let p₀ : X × Y → ℝ := fun xy => a xy.1 * b xy.2
  have h0 : IsCoupling a b p₀ :=
    ⟨fun x y => mul_nonneg (ha x) (hb y),
      fun x => by simp only [p₀, ← Finset.mul_sum, hb1, mul_one],
      fun y => by simp only [p₀, ← Finset.sum_mul, ha1, one_mul]⟩
  have hS : S.Nonempty := ⟨p₀, ⟨⟨simplex_of_coupling ha1 h0, funext h0.row_eq⟩,
    funext h0.col_eq⟩⟩
  obtain ⟨p, hp, hpmax⟩ := hcomp.exists_isMaxOn hS hW.continuousOn
  refine ⟨p, ⟨fun x y => hp.1.1.1.1 (x, y), fun x => congrFun hp.1.2 x,
    fun y => congrFun hp.2 y⟩, ?_⟩
  intro q hq
  exact hpmax ⟨⟨simplex_of_coupling ha1 hq, funext hq.row_eq⟩, funext hq.col_eq⟩


private theorem profile_single (w : X → Y → ℤ) (x : X) (y : Y) :
    profile w (Pi.single (x, y) (1 : ℝ)) = (Pi.single x 1, Pi.single y 1, (w x y : ℝ)) := by
  classical
  rw [profile_apply]
  apply Prod.ext
  · funext u
    by_cases hu : u = x
    · subst u
      simp [rows, Pi.single_apply, Prod.mk.injEq]
    · simp [rows, Prod.mk.injEq, hu]
  · apply Prod.ext
    · funext v
      by_cases hv : v = y
      · subst v
        simp [cols, Pi.single_apply, Prod.mk.injEq]
      · simp [cols, Prod.mk.injEq, hv]
    · change score w (Pi.single (x, y) 1) = (w x y : ℝ)
      unfold score
      rw [← Fintype.sum_prod_type (fun z : X × Y => ((Pi.single (x, y) 1 : X × Y → ℝ) z) *
        (w z.1 z.2 : ℝ))]
      simp [Pi.single_apply, ite_mul]

private theorem single_mem_probBody (x : X) (y : Y) :
    Pi.single (x, y) (1 : ℝ) ∈ probBody (X × Y) := by
  classical
  refine ⟨⟨fun z => ?_, fun z => ?_⟩, ?_⟩
  · change 0 ≤ (Pi.single (x, y) 1 : X × Y → ℝ) z
    by_cases h : z = (x, y) <;> simp [h]
  · change (Pi.single (x, y) 1 : X × Y → ℝ) z ≤ 1
    by_cases h : z = (x, y) <;> simp [h]
  · simp

set_option linter.unusedSimpArgs false in
private theorem eval_profile (L : StrongDual ℝ (Profile X Y))
    (a : X → ℝ) (b : Y → ℝ) (s : ℝ) :
    L (a, b, s) =
      ((∑ x, a x * L (Pi.single x 1, 0, 0)) + ∑ y, b y * L (0, Pi.single y 1, 0)) +
        s * L (0, 0, 1) := by
  classical
  let ex : X → Profile X Y := fun x => (Pi.single x 1, 0, 0)
  let ey : Y → Profile X Y := fun y => (0, Pi.single y 1, 0)
  let ez : Profile X Y := (0, 0, 1)
  have hex : (∑ x, a x • ex x) = (a, 0, 0) := by
    apply Prod.ext
    · funext u
      simp [ex, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
    · apply Prod.ext <;> simp [ex, Prod.snd_sum, Prod.fst_sum]
  have hey : (∑ y, b y • ey y) = (0, b, 0) := by
    apply Prod.ext
    · simp [ey, Prod.fst_sum]
    · apply Prod.ext
      · funext v
        simp [ey, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
      · simp [ey, Prod.snd_sum]
  have he : (∑ x, a x • ex x) + (∑ y, b y • ey y) + s • ez = (a, b, s) := by
    rw [hex, hey]
    simp [ez]
  rw [← he]
  simp only [map_add, map_sum, map_smul, smul_eq_mul]
  rfl

/-- Real prices obtained by separating a high point over fixed budgets from the
compact image of the finite probability-body arrays. -/
theorem exists_real_cover_at_above_score (a : X → ℝ) (b : Y → ℝ) (w : X → Y → ℤ)
    (ha1 : (∑ x, a x) = 1)
    (p : X × Y → ℝ) (hp : IsCoupling a b p)
    (hmax : ∀ q, IsCoupling a b q → score w q ≤ score w p)
    (t : ℝ) (ht : score w p < t) :
    ∃ (f : X → ℝ) (g : Y → ℝ),
      (∀ x y, (w x y : ℝ) ≤ f x + g y) ∧ priceCost a b f g = t := by
  classical
  let K : Set (Profile X Y) := profile w '' probBody (X × Y)
  let target : Profile X Y := (a, b, t)
  have hK : IsCompact K := (isCompact_probBody (X × Y)).image (profile_continuous w)
  have hconv : Convex ℝ K := (convex_probBody (X × Y)).linear_image (profile w)
  have hn : target ∉ K := by
    rintro ⟨q, hq, hqt⟩
    have hrows : rows q = a := congrArg Prod.fst hqt
    have hcols : cols q = b := congrArg (fun z : Profile X Y => z.2.1) hqt
    have hscore : score w q = t := congrArg (fun z : Profile X Y => z.2.2) hqt
    have hc : IsCoupling a b q :=
      ⟨fun x y => hq.1.1 (x, y), fun x => congrFun hrows x, fun y => congrFun hcols y⟩
    exact (not_le_of_gt ht) (hscore ▸ hmax q hc)
  obtain ⟨L, u, v, hu, huv, hv⟩ := geometric_hahn_banach_compact_closed hconv hK
    (convex_singleton target) isClosed_singleton (Set.disjoint_singleton_right.mpr hn)
  have hsep (q : X × Y → ℝ) (hq : q ∈ probBody (X × Y)) :
      L (profile w q) < L target :=
    (hu _ ⟨q, hq, rfl⟩).trans (huv.trans (hv _ (by simp)))
  let A : X → ℝ := fun x => L (Pi.single x 1, 0, 0)
  let B : Y → ℝ := fun y => L (0, Pi.single y 1, 0)
  let lam : ℝ := L (0, 0, 1)
  let aA : ℝ := ∑ x, a x * A x
  let bB : ℝ := ∑ y, b y * B y
  have hrows : rows p = a := funext hp.row_eq
  have hcols : cols p = b := funext hp.col_eq
  have hlam : 0 < lam := by
    have he := hsep p (simplex_of_coupling ha1 hp)
    rw [profile_apply, hrows, hcols] at he
    change L (a, b, score w p) < L (a, b, t) at he
    rw [eval_profile L a b (score w p), eval_profile L a b t] at he
    change aA + bB + score w p * lam < aA + bB + t * lam at he
    by_contra! hz
    have hz' := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.le) hz
    nlinarith
  have hc (x : X) (y : Y) :
      A x + B y + (w x y : ℝ) * lam < aA + bB + t * lam := by
    have he := hsep _ (single_mem_probBody x y)
    rw [profile_single] at he
    change L (Pi.single x 1, Pi.single y 1, (w x y : ℝ)) < L (a, b, t) at he
    rw [eval_profile L (Pi.single x 1) (Pi.single y 1) (w x y : ℝ), eval_profile L a b t] at he
    simpa [A, B, aA, bB, lam, Pi.single_apply, ite_mul] using he
  let c : ℝ := aA + bB + t * lam
  let f : X → ℝ := fun x => (c - A x) / lam
  let g : Y → ℝ := fun y => -B y / lam
  have hf (x : X) : lam * f x = c - A x := by dsimp [f]; field_simp [hlam.ne']
  have hg (y : Y) : lam * g y = -B y := by dsimp [g]; field_simp [hlam.ne']
  refine ⟨f, g, ?_, ?_⟩
  · intro x y
    apply (mul_le_mul_iff_right₀ hlam).mp
    rw [mul_add, hf, hg]
    dsimp [c]
    linarith [hc x y]
  · apply mul_left_cancel₀ hlam.ne'
    calc
      lam * priceCost a b f g =
          (∑ x, a x * (lam * f x)) + ∑ y, b y * (lam * g y) := by
        unfold priceCost
        simp only [mul_add, Finset.mul_sum]
        congr 1 <;> exact Finset.sum_congr rfl fun _ _ => by ring
      _ = lam * t := by
        simp_rw [hf, hg, mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
        rw [← Finset.sum_mul, ha1, one_mul]
        change c - aA + -bB = lam * t
        dsimp [c]
        ring

/-- Finite W-layer transport, attaining both the full-coupling primal and the
bounded integer-price dual for all nonnegative real probability budgets. -/
theorem exists_weighted_optimum (a : X → ℝ) (b : Y → ℝ) (w : X → Y → ℤ) (W : ℕ)
    (ha : ∀ x, 0 ≤ a x) (hb : ∀ y, 0 ≤ b y)
    (ha1 : (∑ x, a x) = 1) (hb1 : (∑ y, b y) = 1)
    (hw : ∀ x y, 0 ≤ w x y ∧ w x y ≤ (W : ℤ)) :
    ∃ (p : X × Y → ℝ) (f : X → ℤ) (g : Y → ℤ),
      IsCoupling a b p ∧ (∀ q, IsCoupling a b q → score w q ≤ score w p) ∧
      (∀ x, 0 ≤ f x ∧ f x ≤ (W : ℤ)) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ (W : ℤ)) ∧
      (∀ x y, w x y ≤ f x + g y) ∧
      priceCost a b (fun x => (f x : ℝ)) (fun y => (g y : ℝ)) = score w p := by
  classical
  have hnX : Nonempty X := by
    by_contra h
    have := not_nonempty_iff.mp h
    simp at ha1
  obtain ⟨p, hp, hmax⟩ := exists_max_score a b w ha hb ha1 hb1
  have happrox (ε : ℝ) (hε : 0 < ε) :
      ∃ f g, (∀ x, 0 ≤ f x ∧ f x ≤ (W : ℝ)) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ (W : ℝ)) ∧
        (∀ x y, (w x y : ℝ) ≤ f x + g y) ∧ priceCost a b f g ≤ score w p + ε := by
    obtain ⟨f, g, hfg, hcost⟩ := exists_real_cover_at_above_score a b w ha1 p hp hmax
      (score w p + ε) (by linarith)
    obtain ⟨F, G, hF, hG, hFG, hless⟩ := exists_normalized_cover_le a b w W f g ha hb
      (ha1.trans hb1.symm) hw hfg
    exact ⟨F, G, hF, hG, hFG, hless.trans_eq hcost⟩
  obtain ⟨f, g, hf, hg, hfg, hcost⟩ := exists_integer_optimum_of_approx a b w W (score w p)
    (fun _ _ h => score_le_price hp h) happrox
  exact ⟨p, f, g, hp, hmax, hf, hg, hfg, hcost⟩

end InvariantsUniversality.Transport.FiniteWeighted

#print axioms InvariantsUniversality.Transport.FiniteWeighted.exists_max_score
#print axioms InvariantsUniversality.Transport.FiniteWeighted.exists_real_cover_at_above_score
#print axioms InvariantsUniversality.Transport.FiniteWeighted.exists_weighted_optimum

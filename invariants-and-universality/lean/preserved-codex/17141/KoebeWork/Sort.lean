import KoebeWork.Jump
import KoebeWork.Rotation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Sort each star by angle and integrate the signed jumps. Balance at the
vertex cancels the common term, also at wraparound and one-edge stars. -/

namespace PlanarHost
noncomputable section
open Equiv Finset SimpleGraph
open scoped Classical
universe u

namespace StarOrder

private def Adjacent {X : Type u} (θ : X → ℝ) (x y : X) : Prop :=
  (θ x < θ y ∧ ∀ z, θ z ≤ θ x ∨ θ y ≤ θ z) ∨
    (∀ z, θ y ≤ θ z ∧ θ z ≤ θ x)

private theorem sort {X : Type u} [Fintype X] (θ : X → ℝ) (hi : Function.Injective θ) :
    ∃ r : Perm X, (∀ Q : X → Prop, (∀ x, Q x ↔ Q (r x)) → ∀ x y, Q x ↔ Q y) ∧
      ∀ x, Adjacent θ x (r x) := by
  let : LinearOrder X := LinearOrder.lift' θ hi
  obtain ⟨n,e⟩ : ∃ n : ℕ, Nonempty (Fin n ≃o X) :=
    ⟨_,⟨Fintype.orderIsoFinOfCardEq X rfl⟩⟩
  obtain ⟨e⟩ := e
  let r := (e.symm.toEquiv.trans (finRotate n)).trans e.toEquiv
  have rot (i : Fin n) : r (e i) = e (finRotate n i) := by simp [r]
  refine ⟨r, ?_, ?_⟩
  · intro Q hQ x y
    obtain ⟨i,rfl⟩ := e.surjective x
    obtain ⟨j,rfl⟩ := e.surjective y
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      have all (k : ℕ) (hk : k < m+1) : Q (e 0) ↔ Q (e ⟨k,hk⟩) := by
        induction k with
        | zero => rfl
        | succ k ih =>
          have h := hQ (e ⟨k,by omega⟩)
          rw [rot,finRotate_of_lt (by omega)] at h
          exact (ih (by omega)).trans h
      exact (all _ i.isLt).symm.trans (all _ j.isLt)
  · intro x
    obtain ⟨i,rfl⟩ := e.surjective x
    rw [rot]
    cases n with
    | zero => exact Fin.elim0 i
    | succ m =>
      by_cases h : i = Fin.last m
      · subst i
        rw [finRotate_last]
        right
        intro z
        obtain ⟨j,rfl⟩ := e.surjective z
        exact ⟨e.monotone (Fin.zero_le j),e.monotone (Fin.le_last j)⟩
      · left
        have hr := coe_finRotate_of_ne_last h
        refine ⟨e.strictMono (by omega),?_⟩
        intro z
        obtain ⟨j,rfl⟩ := e.surjective z
        by_cases h' : j ≤ i
        · exact Or.inl (e.monotone h')
        · exact Or.inr (e.monotone (by omega))

private theorem diff {X : Type u} (θ : X → ℝ) (hi : Function.Injective θ)
    {x y : X} (ha : Adjacent θ x y) :
    ∃ t : ℝ, ∀ z, jump (θ x) (θ z) - jump (θ y) (θ z) =
      t + (if z = x then Real.pi else 0) + (if z = y then Real.pi else 0) := by
  rcases ha with ⟨hlt,h⟩|h
  · refine ⟨θ x - θ y, ?_⟩
    intro z
    rcases h z with hz|hz
    · rcases hz.eq_or_lt with hz|hz
      · obtain rfl := hi hz
        simp [jump,hlt,ne_of_apply_ne θ hlt.ne, hlt.ne.symm]
        ring
      · have hzy := hz.trans hlt
        simp [jump,hz,hzy,hz.ne.symm,hzy.ne.symm,ne_of_apply_ne θ hz.ne,ne_of_apply_ne θ hzy.ne]
    · rcases hz.eq_or_lt with hz|hz
      · obtain rfl := hi hz
        simp [jump,hlt.not_gt,hlt.ne,ne_of_apply_ne θ hlt.ne.symm]
      · have hxz := hlt.trans hz
        simp [jump,hz.not_gt,hxz.not_gt,hz.ne,hxz.ne,ne_of_apply_ne θ hz.ne.symm,
          ne_of_apply_ne θ hxz.ne.symm]
  · refine ⟨θ x - θ y - 2 * Real.pi, ?_⟩
    intro z
    obtain ⟨hy,hx⟩ := h z
    by_cases hz : z = x
    · subst z
      by_cases hh : x = y
      · subst y
        simp [jump]
        ring
      · simp [jump,hh,hi.ne (Ne.symm hh),hy.not_gt]
        ring
    · have hz' := lt_of_le_of_ne hx (hi.ne hz)
      by_cases hh : z = y
      · subst z
        simp [jump,hz,hz',hz'.ne.symm]
        ring
      · simp [jump,hz,hh,hz',hz'.ne.symm,hi.ne (Ne.symm hh),hy.not_gt]
        ring

variable {V : Type u} [Fintype V] {G : SimpleGraph V} [DecidableEq V] [DecidableRel G.Adj]

private theorem rotate (θ : G.Dart → ℝ)
    (hinj : ∀ d e, d.fst = e.fst → θ d = θ e → d = e) :
    ∃ R : Perm G.Dart, (∀ d, (R d).fst = d.fst) ∧
      (∀ d e, d.fst = e.fst → R.SameCycle d e) ∧
      ∀ d, ∃ t : ℝ, ∀ e : G.Dart, e.fst = d.fst →
        jump (θ d) (θ e) - jump (θ (R d)) (θ e) =
        t + (if e = d then Real.pi else 0) + (if e = R d then Real.pi else 0) := by
  let X (v : V) := {d : G.Dart // d.fst = v}
  let η (v : V) (x : X v) := θ x.val
  have hi (v : V) : Function.Injective (η v) :=
    fun x y h => Subtype.ext (hinj _ _ (x.property.trans y.property.symm) h)
  choose r cycle adj using fun v => sort (η v) (hi v)
  let f : G.Dart → G.Dart := fun d => (r d.fst ⟨d,rfl⟩).val
  have act (v : V) (x : X v) : f x.val = (r v x).val := by
    obtain ⟨x,hx⟩ := x
    subst v
    rfl
  have sur : Function.Surjective f := by
    intro d
    obtain ⟨x,hx⟩ := (r d.fst).surjective ⟨d,rfl⟩
    exact ⟨x.val, (act _ _).trans (congrArg Subtype.val hx)⟩
  let R : Perm G.Dart := Equiv.ofBijective f sur.bijective_of_finite
  refine ⟨R, fun d => (r d.fst ⟨d,rfl⟩).property, ?_, ?_⟩
  · intro d e hde
    let Q (x : X d.fst) := R.SameCycle d x.val
    have hQ (x : X d.fst) : Q x ↔ Q (r d.fst x) := by
      change R.SameCycle d x.val ↔ R.SameCycle d (r _ x).val
      rw [← act]
      exact Perm.sameCycle_apply_right.symm
    exact (cycle d.fst Q hQ ⟨d,rfl⟩ ⟨e,hde.symm⟩).mp Perm.SameCycle.rfl
  · intro d
    obtain ⟨t,ht⟩ := diff _ (hi _) (adj d.fst ⟨d,rfl⟩)
    refine ⟨t, fun e he => ?_⟩
    have h := ht ⟨e,he⟩
    have co (x y : X d.fst) : x = y ↔ x.val = y.val := Subtype.ext_iff
    simp only [co] at h
    exact h

end StarOrder

variable {V : Type u}
/-- Increasing cyclic order around each star. A symmetric edge label with
the indicated local jump differences gives a global face potential. -/
theorem sortedRotation [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (θ : G.Dart → ℝ) (hinj : ∀ d e, d.fst = e.fst → θ d = θ e → d = e) :
    ∃ R : Perm G.Dart, (∀ d, (R d).fst = d.fst) ∧
      (∀ d e, d.fst = e.fst → R.SameCycle d e) ∧
      ∀ h : G.Dart → ℝ, (∀ d, h d.symm = -h d) →
        (∀ v, ∑ d : G.Dart, (if d.fst = v then h d else 0) = 0) →
      ∀ w : G.Dart → ℝ, (∀ d, w d.symm = w d) →
        (∀ d f, d.fst = f.fst → w d - w f =
          ∑ e : G.Dart, if e.fst = d.fst then
            h e * (jump (θ f) (θ e) - jump (θ d) (θ e)) else 0) →
      ∃ F : G.Dart → ℝ, (∀ d, F (R d.symm) = F d) ∧ ∀ d, F d - F d.symm = h d := by
  obtain ⟨R,hfst,hstar,hdiff⟩ := StarOrder.rotate θ hinj
  refine ⟨R,hfst,hstar,?_⟩
  intro h skew bal w sym step
  have changeW (d : G.Dart) : w (R d) - w d = Real.pi * (h d + h (R d)) := by
    obtain ⟨t,ht⟩ := hdiff d
    rw [step _ _ (hfst d), hfst d]
    calc
      _ = ∑ e : G.Dart, ((if e.fst = d.fst then h e else 0) * t +
            (if e = d then h e * Real.pi else 0) +
            (if e = R d then h e * Real.pi else 0)) := by
        apply sum_congr rfl
        intro e _
        by_cases he : e.fst = d.fst
        · rw [ite_eq_left he, ite_eq_left he, ht e he]
          simp [mul_add, mul_ite]
        · have h₁ : e ≠ d := fun eq => he (eq ▸ rfl)
          have h₂ : e ≠ R d := fun eq => he (eq ▸ hfst d)
          simp [he,h₁,h₂]
      _ = _ := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_mul, bal]
        simp only [sum_ite_eq',mem_univ,ite_true]
        ring
  refine ⟨fun d => (Real.pi * h d - w d) / (2 * Real.pi), ?_, ?_⟩
  · intro d
    have hh := changeW d.symm
    rw [skew,sym] at hh
    dsimp only
    rw [sub_eq_iff_eq_add.mp hh]
    ring
  · intro d
    dsimp only
    rw [sym,skew,← sub_div,div_eq_iff (mul_ne_zero two_ne_zero Real.pi_ne_zero)]
    ring

end
end PlanarHost

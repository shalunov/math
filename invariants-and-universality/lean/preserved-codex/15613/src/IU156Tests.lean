module
public import IU156Expansion
public import Mathlib.Algebra.Field.Defs

/-! Theorem 15.6.1, pp. 297–298. Set all but one or two variables to zero.
The converse follows by adding one variable at a time. -/
@[expose] public section
universe u v
namespace IU.Root.Ch17.JointGroups.Boundary
noncomputable section

section Tests
variable {K : Type v} [CommRing K]

/-- Collect the left side minus the right side of each identity. -/
def difference (e : AdditiveWord K × AdditiveWord K) : AdditiveWord K :=
  .add e.1 (.neg e.2)

def unaryTests (E : Set (AdditiveWord K × AdditiveWord K)) : Set (K × K) :=
  {p | ∃ e ∈ E, ∃ i, p = ((difference e).linear i, -(difference e).quad i i)}

def pairTests (E : Set (AdditiveWord K × AdditiveWord K)) : Set (K × K) :=
  {p | (∃ e ∈ E, ∃ i j, i ≠ j ∧ p = ((difference e).quad i j, (difference e).quad j i)) ∨
    ∃ r ∈ unaryTests E, p = (r.2,r.2)}

theorem polarization_mem {E : Set (AdditiveWord K × AdditiveWord K)}
    {p : K × K} (h : p ∈ unaryTests E) : (p.2,p.2) ∈ pairTests E :=
  .inr ⟨p,h,rfl⟩

variable {A : Type u} [AddCommGroup A] [Module K A] (F : A →ₗ[K] A →ₗ[K] A)

theorem unary_polarization {a b : K} (h : ∀ x, a • x = b • F x x) (x y : A) :
    b • F x y + b • F y x = 0 := by
  have hh := h (x + y)
  rw [smul_add, h x, h y, LinearMap.map_add₂, map_add, map_add,
    smul_add, smul_add, smul_add] at hh
  apply add_left_cancel (a := b • F x x + b • F y y)
  rw [add_zero]
  refine Eq.trans ?_ hh.symm
  abel

open AdditiveWord in
private theorem difference_zero {e : AdditiveWord K × AdditiveWord K} (v : ℕ → A) :
    (difference e).eval (fun x y => F x y) (fun k x => k • x) v = 0 ↔
      e.1.eval (fun x y => F x y) (fun k x => k • x) v =
      e.2.eval (fun x y => F x y) (fun k x => k • x) v := by
  rw [difference, eval, eval, ← sub_eq_add_neg, sub_eq_zero]

open AdditiveWord in
theorem bilinear_tests (E : Set (AdditiveWord K × AdditiveWord K))
    (F : A →ₗ[K] A →ₗ[K] A) (hl : ∀ x y z, F (F x y) z = 0)
    (hr : ∀ x y z, F x (F y z) = 0) :
    AdditiveModels E (fun x y => F x y) (fun k x => k • x) ↔
    (∀ p ∈ unaryTests E, ∀ x, p.1 • x = p.2 • F x x) ∧
    (∀ p ∈ pairTests E, ∀ x y, p.1 • F x y + p.2 • F y x = 0) := by
  constructor
  · intro h
    have hz (e) (he : e ∈ E) (s : Finset ℕ) (v : ℕ → A) :
        expand F (difference e) s v = 0 := by
      rw [← eval_cut F hl hr]
      exact (difference_zero F _).mpr (h e he _)
    have hi (e) (he : e ∈ E) (i : ℕ) (x : A) :
        (difference e).linear i • x + (difference e).quad i i • F x x = 0 := by
      simpa [expand] using hz e he {i} (fun _ => x)
    have hu : ∀ p ∈ unaryTests E, ∀ x, p.1 • x = p.2 • F x x := by
      rintro _ ⟨e,he,i,rfl⟩ x
      dsimp
      rw [neg_smul, eq_neg_iff_add_eq_zero]
      exact hi e he i x
    refine ⟨hu, ?_⟩
    rintro _ (⟨e,he,i,j,hij,rfl⟩ | ⟨r,hr,rfl⟩) x y
    · let v : ℕ → A := fun l => if l = i then x else y
      have ht := hz e he (insert i {j}) v
      rw [expand_insert F _ _ _ (by simpa using hij), hz e he, hi e he,
        zero_add, zero_add, Finset.sum_singleton] at ht
      simpa [v,hij.symm] using ht
    · exact unary_polarization F (hu r hr) x y
  · rintro ⟨hu,hp⟩ e he v
    have hz (s : Finset ℕ) : expand F (difference e) s v = 0 := by
      induction s using Finset.induction_on with
      | empty => simp [expand]
      | @insert i s hni ih =>
        have h := hu _ ⟨e,he,i,rfl⟩ (v i)
        dsimp at h
        rw [neg_smul, eq_neg_iff_add_eq_zero] at h
        rw [expand_insert F _ _ _ hni, ih, h, zero_add, zero_add]
        apply Finset.sum_eq_zero
        intro j hj
        exact hp _ (.inl ⟨e,he,i,j,fun hij => hni (hij.symm ▸ hj),rfl⟩) (v i) (v j)
    apply (difference_zero F v).mp
    rw [← eval_on_vars F _ (difference e).vars (Finset.Subset.refl _), eval_cut F hl hr]
    exact hz _

end Tests

theorem unary_nonzero_trivial {K : Type v} [Field K] {A : Type u} [AddCommGroup A]
    [Module K A] (F : A →ₗ[K] A →ₗ[K] A) (hl : ∀ x y z, F (F x y) z = 0)
    {a b : K} (ha : a ≠ 0) (h : ∀ x, a • x = b • F x x) : Subsingleton A := by
  have cancel (x : A) (hx : a • x = 0) : x = 0 := by
    have e := congrArg (fun y : A => a⁻¹ • y) hx
    simpa only [← mul_smul, inv_mul_cancel₀ ha, one_smul, smul_zero] using e
  have zero (x : A) : x = 0 := by
    have hxx : F x x = 0 := by
      apply cancel
      rw [← LinearMap.map_smul₂, h x, LinearMap.map_smul₂, hl, smul_zero]
    apply cancel
    rw [h x, hxx, smul_zero]
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

#print axioms bilinear_tests
#print axioms unary_nonzero_trivial
end
end IU.Root.Ch17.JointGroups.Boundary

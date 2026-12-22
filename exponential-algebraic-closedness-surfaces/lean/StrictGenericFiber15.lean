module
public import StrictCharacterBasis14

@[expose] public section
noncomputable section
open Set Cardinal MvPolynomial
open scoped Classical
namespace EAC.ResultI.StrictCone
variable {K : Type} [Field K] [Algebra ℂ K] {n r s d : ℕ} {W : Set (Point n)}
    {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem signal_equations {ι : Type} (hc : ClosedG W) (hq : Generic W q)
    (a : ι → Signals n) (Q : MvPolynomial ι ℂ) :
    aeval (values q ∘ a) Q = 0 ↔ ∀ p∈W,eval (signals p ∘ a) Q=0 := by
  have e := q_eval q (fun p => signals p ∘ a) Q
  constructor
  · intro h
    obtain ⟨g,b,hg,_,rel⟩ := regular_poly (F := fun p => signals p ∘ a)
      (fun i => signal_regular (a i)) (poly_eval Q)
    have test := q_zero hq (f := (fun p => eval (signals p ∘ a) Q) * fun p => b (coords p))
      (g := fun p => g (coords p)) (fun p hp => (rel p (hc.1 p hp)).2)
    rw [map_mul,e,show aeval (fun i => q (fun t => (signals t ∘ a) i)) Q = 0 from h,zero_mul] at test
    intro p hp
    exact (mul_eq_zero.mp (((rel p (hc.1 p hp)).2).trans (hq.2 g hg test.symm p hp))).resolve_right
      (rel p (hc.1 p hp)).1
  · intro h
    exact e.symm.trans (hq.1 _ h)

theorem character_overfull {ι : Type} [Fintype ι] (hc : ClosedG W) (hir : Irred W)
    (hq : Generic W q) (upper : ¬AtLeast W Prod.snd (d+1)) (a : ι → Row n)
    (big : d < Fintype.card ι) : ¬ AlgebraicIndependent ℂ (fun i => values q (character (a i))) := by
  intro ind
  let y := fun i => values q (character (a i))
  let M := geom K
  have indep : M.Indep (range y) := ind.to_subtype_range
  have bound : #ι ≤ (d:Cardinal) := by
    rw [← mk_range_eq y ind.injective]
    refine (indep.cardinalMk_le_cRk_of_subset (X := M.closure (ran q Prod.snd)) ?_).trans ?_
    · rintro _ ⟨j,rfl⟩; exact character_closure hc hir.1 hq _
    · rw [M.cRk_closure]; exact rank_bound hq upper
  rw [mk_fintype] at bound
  exact (not_le_of_gt big) (by exact_mod_cast bound)

/-- Specializing the character variables of a mixed polynomial relation
    preserves nontriviality wherever one marked coefficient survives. -/
theorem slice_eval {α β : Type} (P : MvPolynomial (β ⊕ α) ℂ) (x : α → ℂ) (y : β → ℂ) :
    eval y (map (eval x) (sumAlgEquiv ℂ β α P)) = eval (Sum.elim y x) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [sumAlgEquiv_C_inl]
  | add p t hp ht => simp [map_add,hp,ht]
  | mul_X p i ih => cases i <;> simp [map_mul,sumAlgEquiv_X_inl,sumAlgEquiv_X_inr,ih]

theorem marked_fiber_equation (hc : ClosedG W) (hq : Generic W q)
    (a : Fin r → Signals n) (b : Fin s → Signals n)
    (ha : AlgebraicIndependent ℂ (values q ∘ a))
    (dep : ¬ AlgebraicIndependent ℂ (values q ∘ Sum.elim b a)) :
    ∃ P : MvPolynomial (Signals n) ℂ, aeval (values q) P ≠ 0 ∧
      ∀ w : Point n, eval (signals w) P ≠ 0 →
      ¬Dominant {p ∈ W | signals p ∘ a = signals w ∘ a} (fun p => signals p ∘ b) := by
  classical
  rw [algebraicIndependent_iff] at dep
  push Not at dep
  obtain ⟨Q,hQ,ne⟩ := dep
  let Q' := sumAlgEquiv ℂ (Fin s) (Fin r) Q
  obtain ⟨j,hj⟩ := exists_coeff_ne_zero (show Q' ≠ 0 from (sumAlgEquiv ℂ (Fin s) (Fin r)).map_ne_zero_iff.mpr ne)
  refine ⟨rename a (Q'.coeff j),?_,?_⟩
  · rw [aeval_rename]
    exact fun he => hj (ha.eq_zero_of_aeval_eq_zero _ he)
  intro w keep dom
  rw [reindex_C] at keep
  let H := map (eval (signals w ∘ a)) Q'
  have hz : H=0 := by
    apply MvPolynomial.funext
    intro y
    rw [map_zero]
    apply dom _ (poly_eval H)
    intro p hp
    change eval (signals p ∘ b) (map (eval (signals w ∘ a)) Q')=0
    rw [← hp.2,slice_eval]
    have eq : Sum.elim (signals p ∘ b) (signals p ∘ a) = signals p ∘ Sum.elim b a := funext fun i => by cases i <;> rfl
    rw [eq]
    exact (signal_equations hc hq (Sum.elim b a) Q).mp hQ p hp.1
  apply keep
  have e : H.coeff j=0 := by rw [hz]; simp
  exact (coeff_map _ Q' j).symm.trans e

end EAC.ResultI.StrictCone
end

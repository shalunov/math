module
public import StrictDirectionRemaining14
@[expose] public section
noncomputable section
open Set Filter Topology MvPolynomial Cardinal
namespace EAC.ResultI.StrictCone
variable {n : ℕ} {X : Set (Vec n)} {K : Type} [Field K] [Algebra ℂ K]

theorem value_in_additive_algebra (q : (Point n → ℂ) →ₐ[ℂ] K) {f : Vec n → ℂ} (hf : Poly f) :
    q (fun p => f p.1) ∈ Algebra.adjoin ℂ (ran q Prod.fst) := by
  let S := Algebra.adjoin ℂ (ran q Prod.fst)
  induction hf with
  | c c =>
    change q (algebraMap ℂ (Point n → ℂ) c) ∈ S
    rw [q.commutes]; exact S.algebraMap_mem c
  | x j => exact Algebra.subset_adjoin ⟨j,rfl⟩
  | @add f g _ _ h k =>
    change q ((fun p : Point n => f p.1) + fun p => g p.1) ∈ S
    rw [map_add]; exact S.add_mem h k
  | @mul f g _ _ h k =>
    change q ((fun p : Point n => f p.1) * fun p => g p.1) ∈ S
    rw [map_mul]; exact S.mul_mem h k

theorem additive_function_equation (hx : ClosedPrime X) (dim : ¬ AtLeast X id 3)
    (A : Rows 2 n) (f : Vec n → ℂ) (hf : Poly f) :
    ¬ Dominant X (fun x => Fin.cons (f x) (addMap A x)) := by
  let V := affineLift '' X
  have dim' : ¬ AtLeast V Prod.fst 3 := by
    rintro ⟨s,hs⟩
    exact dim ⟨s,fun g hg zero => hs g hg (by rintro _ ⟨x,hX,rfl⟩; exact zero x hX)⟩
  apply with_generic (affineLift_irred hx)
  intro K _ _ _ q hq
  let F (p : Point n) : Vec 3 := Fin.cons (f p.1) (addMap A p.1)
  have sub : ran q F ⊆ (geom K).closure (ran q Prod.fst) := by
    rintro _ ⟨i,rfl⟩
    cases i using Fin.cases with
    | zero =>
      rw [geom,AlgebraicIndependent.matroid_closure_eq]
      let S := Algebra.adjoin ℂ (ran q Prod.fst)
      have hm := value_in_additive_algebra q hf
      exact (Subalgebra.mem_algebraicClosure _ _).mpr
        (isAlgebraic_algebraMap (A := K) (⟨_,hm⟩ : S))
    | succ i => exact additive_span q A ⟨i,rfl⟩
  have rk := ((geom K).cRk_mono sub).trans (((geom K).cRk_closure _).le.trans (rank_bound (d := 2) hq dim'))
  intro hd
  have fd : AtLeast V F 3 := ⟨Function.Embedding.refl _,fun g hg zero => hd g hg (fun x hX => zero _ ⟨x,hX,rfl⟩)⟩
  have reg (i : Fin 3) : RegularFn (fun p => F p i) := by
    cases i using Fin.cases with
    | zero => exact regular_poly (fun i => signal_regular (raw (.inl i))) hf
    | succ i => exact signal_regular (row (A i))
  have hh : (3:Cardinal) ≤ 2 := (rank_low (affineLift_closed hx) hq reg fd).trans rk
  norm_num at hh

theorem vertical_function_prime (hx : ClosedPrime X) (hi : ¬ AtLeast X id 3)
    (A : Rows 2 n) (dom : Dominant X (addMap A)) (f : Vec n → ℂ) (hf : Poly f) :
    ∃ p : Polynomial BasePoly, Irreducible p ∧ p.natDegree ≠ 0 ∧
      ∀ x ∈ X, (p.map (eval (addMap A x))).eval (f x) = 0 := by
  let F (x : Vec n) : Vec 3 := Fin.cons (f x) (addMap A x)
  let Y := StrictInitial.hull (F '' X)
  have polys (i : Fin 3) : Poly (fun x => F x i) := by
    cases i using Fin.cases with
    | zero => exact hf
    | succ i => have pol := poly_linear ((LinearMap.proj i).comp (integralRows A))
                simpa [F] using pol
  have prime : ClosedPrime Y := by
    apply StrictInitial.hull_prime (hx.1.image _)
    intro f g pf pg eq
    have h := hx.2.2 _ _ (pf.comp F polys) (pg.comp F polys) (fun x hX => eq _ ⟨x,hX,rfl⟩)
    exact h.imp (fun h _ ⟨x,hx,e⟩ => e ▸ h x hx) (fun h _ ⟨x,hx,e⟩ => e ▸ h x hx)
  have lower : AtLeast Y id 2 := by
    refine ⟨Fin.succEmb 2,fun g hg he => dom g hg (fun x hX => ?_)⟩
    exact he (F x) (StrictInitial.subset_hull _ ⟨x,hX,rfl⟩)
  have upper : ¬ AtLeast Y id 3 := by
    intro h
    have eq := full_initial prime h
    apply additive_function_equation hx hi A f hf
    intro g pg he y
    exact (show y ∈ Y from eq ▸ mem_univ _) g pg (by rintro _ ⟨x,hX,rfl⟩; exact he x hX)
  obtain ⟨P,pp,he,eq⟩ := prime_equation_three prime lower upper
  let p := finSuccEquiv ℂ 2 P
  have irr : Irreducible p := pp.irreducible.map (finSuccEquiv ℂ 2)
  have rel (x) (hX : x ∈ X) : (p.map (eval (addMap A x))).eval (f x) = 0 :=
    (vertical_value P _ _).trans ((eq (F x)).mpr (StrictInitial.subset_hull _ ⟨x,hX,rfl⟩))
  refine ⟨p,irr,?_,rel⟩
  intro deg
  have val := Polynomial.eq_C_of_natDegree_eq_zero deg
  have zero : p.coeff 0 = 0 := by
    apply MvPolynomial.funext
    intro y
    simpa only [map_zero] using dom _ (poly_eval (p.coeff 0)) (fun x hx => by
      have h := rel x hx
      have t : (p.map (eval (addMap A x))).eval (f x) = eval (addMap A x) (p.coeff 0) :=
        (congrArg (fun Q : Polynomial BasePoly => (Q.map (eval (addMap A x))).eval (f x)) val).trans (by simp)
      exact t.symm.trans h) y
  exact irr.ne_zero (val.trans (by rw [zero,map_zero]))

end EAC.ResultI.StrictCone
end

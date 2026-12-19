module
public import Fiber
@[expose] public section
noncomputable section
open Set Cardinal MvPolynomial
namespace EAC.ResultI
variable {K : Type} [Field K] [Algebra ℂ K] {n k : ℕ} {V W : Set (Point n)}
  {q : (Point n → ℂ) →ₐ[ℂ] K} {R : Point n → Prop}

theorem base_pair (s : Surface V) (hq : Generic V q) :
    ∃ a : Fin 2 → K, AlgebraicIndependent ℂ a ∧ range a ⊆ ran q Prod.fst ∧
      ran q Prod.fst ⊆ (geom K).closure (range a) := by
  obtain ⟨u,hu⟩ := s.2.2.1
  let a := fun i => q (fun p => p.1 (u i))
  have ha : AlgebraicIndependent ℂ a := indep_of_dominant hu fun _ hf =>
    hq.2 _ (hf.comp (fun (x : Coord n → ℂ) i => x (.inl (u i))) (fun _ => Poly.x _))
  have hs : range a ⊆ ran q Prod.fst := by rintro _ ⟨i,rfl⟩; exact ⟨u i,rfl⟩
  refine ⟨a,ha,hs,fun x hx => ?_⟩
  rw [geom,AlgebraicIndependent.matroid_closure_eq]
  apply (Subalgebra.mem_algebraicClosure _ _).mpr
  exact generated_alg (F := Prod.fst) (q := q) u ha (rank_bound (d := 2) hq s.2.2.2)
    x (Algebra.subset_adjoin hx)

theorem retain_open (hc : ClosedG V) (hq : Generic V q)
    (P : MvPolynomial (Coord n) ℂ) (hp : ∃ p ∈ V, eval (coords p) P ≠ 0)
    {e : ℂ →+* K} (ha : Agree signals V (values q) e)
    (he : ∀ j ∈ P.support, e (P.coeff j) = algebraMap ℂ K (P.coeff j)) :
    ∃ p ∈ specialized V e (values q), eval (coords p) P ≠ 0 := by
  by_contra! h
  obtain ⟨p,hp,hne⟩ := hp
  apply hne
  apply hq.2 _ (poly_eval P) _ p hp
  rw [q_eval,aeval_eq_eval₂Hom]
  refine Eq.trans ?_ ((specialize_zero hc ha raw P).mpr h)
  change eval₂ _ (values q ∘ raw) _ = eval₂ _ _ _
  rw [eval₂_eq,eval₂_eq]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [he _ hj]

def CharDim (W : Set (Point n)) (A : Rows k n) (d : ℕ) :=
  AtLeast W (fun p => monMap A p.2) d

/-- A closed irreducible toric model in a single complex fiber. Its
simultaneous projection dimensions are the relative character dimensions.
It meets the principal open required by this particular request. -/
structure FiberModel (V : Set (Point n)) (R : Point n → Prop) (W : Set (Point n)) : Prop where
  realized : ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (_ : IsAlgClosed L)
      (q : (Point n → ℂ) →ₐ[ℂ] L) (e : ℂ →+* L),
      Generic V q ∧ (∀ x, x ∈ e.range ↔ x ∈ (geom L).closure (ran q Prod.fst)) ∧
      Agree signals V (values q) e ∧ W = specialized V e (values q)
  sub : W ⊆ V
  closed : ClosedG W
  irred : Irred W
  fixed : ∃ x, ∀ p ∈ W, p.1 = x
  good : ∃ f, Principal W R f
  ranks : ∀ k, ∀ A : Rows k n, ∀ d, CharDim W A d ↔ AtLeast V (joint A) (d+2)
  codim : AtLeast W Prod.snd (n-2) ∧ ¬ AtLeast W Prod.snd (n-2+1)
  defect : ∀ k, 0 < k → k < n → ∀ A : Rows k n, Indep A → CharDim W A (k-1)

theorem fiber_model (s : Surface V) (hr : SelectorRanks V) (req : Request V R) :
    ∃ W, FiberModel V R W := by
  obtain ⟨f,hf,hp,hR⟩ := principal req s.1
  obtain ⟨P,hP⟩ := as_polynomial hf
  simp_rw [hP] at hp
  apply with_generic s.1.2.1
  intro K _ _ _ q hq
  obtain ⟨a,hi,hs,ht⟩ := base_pair s hq
  obtain ⟨D,hD,hg⟩ := record_equations hq signals
  obtain ⟨e,he,hcl⟩ := move_pair _ (hD.union ((Finset.finite_toSet P.support).image P.coeff).countable) hi
  have ha : Agree signals V (values q) e := hg e (fun c hc => he c (Or.inl hc))
  have hsub : specialized V e (values q) ⊆ V := fun _ h => h.1
  have hdim {k} (A : Rows k n) := specialized_dimension s.1.1 hq ha hi hs ht hcl A
  have heq : (geom K).closure (range a) = (geom K).closure (ran q Prod.fst) :=
    le_antisymm ((geom K).closure_mono hs) (((geom K).closure_mono ht).trans
      ((geom K).closure_closure _).le)
  refine ⟨_,⟨K,inferInstance,inferInstance,inferInstance,q,e,hq,fun x => by rw [← heq]; exact hcl x,ha,rfl⟩,hsub,specialized_closed s.1.1 _ _,specialized_irred s.1.1 ha,?_,?_,fun _ => hdim,?_,?_⟩
  · have hw (j : Fin n) : ∃ c, e c = q (fun p => p.1 j) :=
      (hcl _).mpr (ht (mem_range_self j))
    choose x hx using hw
    refine ⟨x,fun p hp => funext fun j => ?_⟩
    have hz := hp.2 (X (raw (.inl j)) - C (x j)) (by
      rw [map_sub,eval₂Hom_X',eval₂Hom_C,hx]; exact sub_self _)
    rw [map_sub,eval_X,eval_C,sub_eq_zero] at hz
    exact hz
  · refine ⟨f,hf,?_,fun p h => hR p (hsub h)⟩
    simp_rw [hP]
    exact retain_open s.1.1 hq P hp ha (fun j hj => he _ (Or.inr (mem_image_of_mem _ hj)))
  · obtain ⟨u,_⟩ := s.2.2.1
    have hn : 2 ≤ n := by simpa using Fintype.card_le_of_injective u u.injective
    have h := hdim (1 : Rows n n)
    have h1 : joint (1 : Rows n n) = coords := by funext p; simp [joint,coords]
    simp only [h1,mon_one] at h
    refine ⟨(h _).mpr ?_,fun hh => s.2.1.2 ?_⟩
    · rw [Nat.sub_add_cancel hn]
      exact s.2.1.1
    · have ht' := (h _).mp hh
      rw [show n-2+1+2=n+1 by omega] at ht'
      exact ht'
  · intro k hk hkn A hA
    apply (hdim A _).mpr
    rw [show k-1+2=k+1 by omega]
    exact hr k hk hkn A hA
end EAC.ResultI
end

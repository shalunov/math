module
public import Place
@[expose] public section
noncomputable section
open Set Cardinal
namespace EAC.ResultI
variable {n k : ℕ} {A : Rows k n} {V : Set (Point n)}
  {K : Type} [Field K] [Algebra ℂ K] {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem additive_integral (s : Surface V) (hf : Full V A) (hq : Generic V q) (i : Fin n) :
    IsAlgebraic (Algebra.adjoin ℂ (ran q (block A))) (q (fun p => p.1 i)) := by
  let M := geom K
  let F := fun p => Sum.elim (block A p) (joint A p)
  have hsub : ran q F ⊆ M.closure (ran q (joint A)) := by
    have hy := M.subset_closure (ran q (joint A)) (by simp [M,geom])
    have hx : ran q Prod.fst ⊆ ran q (joint A) := by rw [ran_joint]; exact subset_union_left
    rintro _ ⟨((j|j)|j),rfl⟩
    · exact M.closure_mono hx (additive_span q A ⟨j,rfl⟩)
    · exact hy ⟨.inr j,rfl⟩
    · exact hy ⟨j,rfl⟩
  have hr : M.cRk (ran q F) ≤ k :=
    (M.cRk_mono hsub).trans ((M.cRk_closure _).le.trans (rank_bound hq hf.2))
  obtain ⟨u,hu⟩ := s.1.2.2.2 k hf.1.1 hf.1.2.1.le A hf.1.2.2.1
  let w : Fin k ↪ Coord k ⊕ (Fin n ⊕ Fin k) :=
    ⟨fun j => .inl (u j),fun _ _ h => u.injective (Sum.inl.inj h)⟩
  have hi : AlgebraicIndependent ℂ (fun j => q (fun p => F p (w j))) :=
    indep_of_dominant hu fun f h => q_project s.1.1 hq A
      (h.comp (fun (t : Coord k → ℂ) i => t (u i)) (fun _ => Poly.x _))
  have ha := generated_alg w hi hr (q (fun p => p.1 i)) (Algebra.subset_adjoin ⟨.inr (.inl i),rfl⟩)
  have hl : ran q (fun p j => F p (w j)) ⊆ ran q (block A) := by
    rintro _ ⟨j,rfl⟩
    exact ⟨u j,rfl⟩
  have hmono := M.closure_mono hl
  simp only [M,geom,AlgebraicIndependent.matroid_closure_eq] at hmono
  exact (Subalgebra.mem_algebraicClosure _ _).mp
    (hmono ((Subalgebra.mem_algebraicClosure _ _).mpr ha))

theorem transport_lift {R : Type} [CommRing R] [Algebra R K] {S : Subalgebra R K}
    {g : S →+* ℂ} (s : Surface V) (hf : Full V A) (hq : Generic V q)
    (hconst : ∀ c, AtPlace g (algebraMap ℂ K c) c) (p : Point k) (hp : Torus p.2)
    (hb : ∀ j, AtPlace g (q (fun u => block A u j)) (coords p j))
    (x : Vec n) (hx : ∀ j, AtPlace g (q (fun u => u.1 j)) (x j)) :
    Liftable V A p := by
  obtain ⟨B,hB⟩ := hf.1.2.2.2.1
  have eq : addMap A x = p.1 := by
    funext i
    have hlin : Poly (lin (A i)) := Poly.finsum Finset.univ
      (fun j (x : Vec n) => (A i j : ℂ) * x j) (fun j => (Poly.c _).mul (Poly.x _))
    have h := place_poly q hconst Prod.fst x hx hlin
    have hu := h.add ((hconst (-1)).mul (hb (.inl i)))
    have hs : addMap A x i + (-1) * p.1 i = 0 := hu.zero (by
      rw [map_neg,map_one,neg_one_mul]
      exact add_neg_cancel _)
    simpa [sub_eq_add_neg] using (sub_eq_zero.mp (by simpa [sub_eq_add_neg] using hs :
      addMap A x i - p.1 i = 0))
  let v := (x,monMap B p.2)
  let F := fun u : Point n => (u.1,monMap B (monMap A u.2))
  have proj {y : Vec k} (h : Torus y) : monMap A (monMap B y) = y := by
    rw [← mon_comp A B h,hB,mon_one]
  have hv : v ∈ V := by
    apply s.1.1.2 v (mon_torus B hp)
    intro f hpoly hz
    have hplace : ∀ j, AtPlace g (q (fun u => coords (F u) j)) (coords v j) := by
      rintro (j|j)
      · exact hx j
      obtain ⟨a,d,ha,hd,he⟩ := clear_pair B (Poly.x (.inr j))
      have h1 := place_poly q hconst (block A) (coords p) hb ha
      have h2 := place_poly q hconst (block A) (coords p) hb hd
      apply h2.cancel (he p hp).1
      change AtPlace g (q (fun u => coords (pairMap B (pairMap A u)) (.inr j)) *
          q (fun u => d (block A u))) (coords (pairMap B p) (.inr j) * d (coords p))
      rw [(he p hp).2,← map_mul]
      have hzero := q_zero hq (f := (fun u => coords (pairMap B (pairMap A u)) (.inr j)) *
          (fun u => d (block A u))) (g := fun u => a (block A u))
        (fun u h => (he _ (mon_torus A (s.1.1.1 _ h))).2)
      rw [hzero]
      exact h1
    apply (place_poly q hconst (fun u => coords (F u)) (coords v) hplace hpoly).zero
    apply hq.1
    intro u hu
    apply hz
    rw [← torus_product_fiber s hf]
    have ht := mon_torus A (s.1.1.1 u hu)
    refine ⟨mon_torus B ht,u,hu,?_⟩
    change Sum.elim u.1 (monMap A u.2) = Sum.elim u.1 (monMap A (monMap B (monMap A u.2)))
    rw [proj ht]
  refine ⟨x,eq,fun y hy he => ?_⟩
  rw [← torus_product_fiber s hf]
  refine ⟨hy,v,hv,?_⟩
  change Sum.elim x (monMap A (monMap B p.2)) = Sum.elim x (monMap A y)
  rw [proj hp,he]


theorem product_open : ProductOpen := by
  classical
  intro n k V A s m
  apply with_generic s.1.2.1
  intro K _ _ _ q hq
  let R := Algebra.adjoin ℂ (ran q (block A))
  let S := integralClosure R K
  choose d hd hi using fun i => (additive_integral s m.1 hq i).exists_integral_multiple
  let D : R := ∏ i, d i
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hd i
  obtain ⟨f,hf,he⟩ := generated_rep (q := q) (F := block A) D.property
  refine ⟨f,hf,?_,?_⟩
  · by_contra! h
    apply hD
    exact Subtype.ext (he.symm.trans (hq.1 _ (fun p hp => h _ (map_into s.1.1 A hp))))
  intro p hp hn
  obtain ⟨φ,hφ⟩ := evaluation (F := block A) (t := coords p) q
    (fun _ hu hz => hp.2 _ hu (q_project s.1.1 hq A hu hz))
  have hne : φ D ≠ 0 := by rw [hφ f hf D he]; exact hn
  have hds : ∀ i, φ (d i) ≠ 0 := by
    unfold D at hne
    rw [map_prod] at hne
    exact fun i => Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ _)
  have hin : Function.Injective (algebraMap R S) := fun a b h =>
    Subtype.ext (congrArg ((↑) : S → K) h)
  obtain ⟨g,hg⟩ := integral_lift S hin φ
  have hR (x : R) : AtPlace g x.val (φ x) := by
    rw [← hg]
    exact AtPlace.direct g (algebraMap R S x)
  let w := fun i => (⟨_,hi i⟩ : S)
  let x := fun i => g (w i) / φ (d i)
  refine transport_lift (g := g) s m.1 hq ?_ p hp.1 ?_ x ?_
  · intro c
    have hh := hR (algebraMap ℂ R c)
    rw [show φ (algebraMap ℂ R c) = c from φ.commutes c] at hh
    exact hh
  · intro j
    let z : R := ⟨_,Algebra.subset_adjoin (show q (fun u => block A u j) ∈ ran q (block A)
      from ⟨j,rfl⟩)⟩
    have hh : φ z = coords p j := hφ _ (Poly.x j) z rfl
    rw [← hh]
    exact hR z
  · intro i
    refine ⟨algebraMap R S (d i),w i,by rw [hg]; exact hds i,?_,?_⟩
    · change q (fun u => u.1 i) * (d i).val = d i • q (fun u => u.1 i)
      rw [mul_comm,Algebra.smul_def]
      rfl
    · rw [hg]
      exact div_mul_cancel₀ _ (hds i)
end EAC.ResultI
end

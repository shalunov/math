module
public import Orbit
@[expose] public section
noncomputable section
open Set Cardinal MvPolynomial
namespace EAC.ResultI
variable {n k : ℕ} {V : Set (Point n)} {K : Type} [Field K] [Algebra ℂ K]
    {q : (Point n → ℂ) →ₐ[ℂ] K} {ι : Type}

theorem in_generated {F : Point n → ι → ℂ} (q : (Point n → ℂ) →ₐ[ℂ] K)
    {f : (ι → ℂ) → ℂ} (hf : Poly f) :
    q (fun p => f (F p)) ∈ Algebra.adjoin ℂ (ran q F) := by
  obtain ⟨P,hP⟩ := as_polynomial hf
  simp_rw [hP,q_eval,ran,Algebra.adjoin_range_eq_range_aeval]
  exact ⟨P,rfl⟩

theorem generated_rep {F : Point n → ι → ℂ} {x : K} (hx : x ∈ Algebra.adjoin ℂ (ran q F)) :
    ∃ f, Poly f ∧ q (fun p => f (F p)) = x := by
  rw [ran,Algebra.adjoin_range_eq_range_aeval] at hx
  obtain ⟨P,hP⟩ := hx
  exact ⟨_,poly_eval P,(q_eval q F P).trans hP⟩

theorem generated_alg {F : Point n → ι → ℂ} (u : Fin k ↪ ι)
    (hi : AlgebraicIndependent ℂ (fun i => q (fun p => F p (u i))))
    (hr : (geom K).cRk (ran q F) ≤ k) :
    ∀ x ∈ Algebra.adjoin ℂ (ran q F),
      IsAlgebraic (Algebra.adjoin ℂ (ran q (fun p i => F p (u i)))) x := by
  let B := ran q (fun p i => F p (u i))
  let M := geom K
  have hs : B ⊆ ran q F := by rintro _ ⟨i,rfl⟩; exact ⟨u i,rfl⟩
  have h : ran q F ⊆ M.closure B := by
    intro x hx
    by_contra hn
    have ht : Transcendental (Algebra.adjoin ℂ B) x := by
      rw [show M = geom K from rfl,geom,AlgebraicIndependent.matroid_closure_eq] at hn
      exact fun he => hn ((Subalgebra.mem_algebraicClosure _ _).mpr he)
    have hw : AlgebraicIndependent ℂ (Sum.elim (fun _ : Unit => x)
        (fun i => q (fun p => F p (u i)))) :=
      AlgebraicIndependent.sumElim_iff.mpr ⟨hi,algebraicIndependent_unique_type_iff.mpr ht⟩
    have hb : M.Indep (range (Sum.elim (fun _ : Unit => x)
        (fun i => q (fun p => F p (u i))))) := hw.to_subtype_range
    have hl := (hb.cardinalMk_le_cRk_of_subset (show _ ⊆ ran q F from by
      rintro _ ⟨(i|i),rfl⟩
      · exact hx
      · exact ⟨u i,rfl⟩)).trans hr
    rw [mk_range_eq _ hw.injective,mk_sum,lift_id,lift_id,mk_unit,mk_fin] at hl
    have : 1 + k ≤ k := by exact_mod_cast hl
    omega
  rw [show M = geom K from rfl,geom,AlgebraicIndependent.matroid_closure_eq] at h
  have he : Algebra.adjoin ℂ (ran q F) ≤
      (Subalgebra.algebraicClosure (Algebra.adjoin ℂ B) K).restrictScalars ℂ :=
    Algebra.adjoin_le h
  exact fun x hx => (Subalgebra.mem_algebraicClosure _ _).mp (he hx)

/-- A nonzero polynomial vanishing on a closed n-fold forces the rank
of any larger irreducible set where it is nonzero to exceed n. -/
theorem no_growth {W : Set (Point n)} (hc : ClosedG V) (hd : Fold V) (hs : V ⊆ W)
    (ht : ∀ p ∈ W, Torus p.2) (hq : Generic W q)
    (hR : (geom K).cRk (ran q coords) ≤ n) : W ⊆ V := by
  obtain ⟨u,hu⟩ := hd.1
  let F := fun p : Point n => fun i => coords p (u i)
  let L := Algebra.adjoin ℂ (ran q F)
  let T := Algebra.adjoin ℂ (ran q coords)
  have hL : L ≤ T := Algebra.adjoin_mono (by
    rintro _ ⟨i,rfl⟩; exact ⟨u i,rfl⟩)
  have hi := ind_coords hq (s := u) (fun f hf hz => hu f hf fun p hp => hz p (hs hp))
  intro p hp
  apply hc.2 p (ht p hp)
  intro f hf hz
  let x := q (fun p => f (coords p))
  have hx : x ∈ T := in_generated q hf
  suffices he : x = 0 from hq.2 _ hf he p hp
  by_contra hne
  have ha : IsAlgebraic L x := generated_alg u hi hR _ hx
  obtain ⟨t,ht',r,hr,eq⟩ := ha.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero hne)
  have htT : t ∈ T := by
    clear eq
    induction ht' using Algebra.adjoin_induction with
    | mem y hy => exact (Set.mem_singleton_iff.mp hy).symm ▸ hx
    | algebraMap a => exact hL a.property
    | add _ _ _ _ h g => exact T.add_mem h g
    | mul _ _ _ _ h g => exact T.mul_mem h g
  obtain ⟨g,hg,hg'⟩ := generated_rep htT
  obtain ⟨b,hb,hb'⟩ := generated_rep (F := F) (q := q) r.property
  let b' := fun y : Coord n → ℂ => b (fun i => y (u i))
  have hzero : q (fun p => f (coords p) * g (coords p) - b' (coords p)) = 0 := by
    change q ((fun p => f (coords p)) * (fun p => g (coords p)) - (fun p => b (F p))) = 0
    rw [map_sub,map_mul,hg',hb',sub_eq_zero]
    exact eq
  have H := hq.2 _ ((hf.mul hg).sub (hb.comp (fun y i => y (u i)) (fun _ => Poly.x _))) hzero
  have hall := hu b hb fun p hp => by
    have he := H p (hs hp)
    rw [hz p hp,zero_mul,zero_sub,neg_eq_zero] at he
    exact he
  apply hr
  apply Subtype.ext
  exact hb'.symm.trans (hq.1 _ (fun p _ => hall (F p)))

theorem torus_product_fiber {A : Rows k n} (s : Surface V) (hf : Full V A) :
    enlarged V A = V := by
  apply Subset.antisymm _ (included s.1.1 A)
  apply with_generic (enlarged_irred hf.1.2.2.2.1 s.1.1 s.1.2.1)
  intro K _ _ _ q hq
  exact no_growth s.1.1 s.2.1 (included s.1.1 A) (fun _ h => h.1) hq (enlarged_rank hf hq)
end EAC.ResultI
end

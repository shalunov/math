module
public import Slice
@[expose] public section
noncomputable section
open Set MvPolynomial

namespace EAC.ResultI
variable {n k d : ℕ} {V : Set (Point n)}
  {K : Type} [Field K] [Algebra ℂ K] {q : (Point n → ℂ) →ₐ[ℂ] K}
  {e : ℂ →+* K}

/-- A protected hyperplane cut retains all strict proper-row inequalities. -/
theorem strict_on_protected_cut (hv : Hyp V) (hq : Generic V q)
    (ha : Agree signals V (values q) e) (he : preserves n e (values q))
    (st : Strict V) : Strict (locus V e (values q)) := by
  refine ⟨preserve_rotund hv hq ha he, ?_⟩
  intro k hk hkn A hA
  obtain ⟨s, hs⟩ := st.2 k hk hkn A hA
  let u := test A ∘ s
  have hi : AlgebraicIndependent ℂ (values q ∘ u) := by
    change AlgebraicIndependent ℂ (fun j => q (fun p => signals p (test A (s j))))
    simp_rw [test_spec]
    exact indep_of_dominant hs fun f hf => q_project hv.1 hq A
      (hf.comp (fun x j => x (s j)) (fun _ => Poly.x _))
  refine ⟨s, ?_⟩
  simpa only [Function.comp_def, u, test_spec] using transport hv.1 ha he u hkn hi

/-- The same cut preserves the dimension of the actual additive image closure. -/
theorem addDim_on_protected_cut (hc : ClosedG V) (hq : Generic V q)
    (ha : Agree signals V (values q) e) (he : preserves n e (values q))
    (dim : AddDim V d) : AddDim (locus V e (values q)) d := by
  obtain ⟨⟨s, hs⟩, upper⟩ := dim
  let u (i : Fin d) : Signals n := raw (.inl (s i))
  have hd : d ≤ n := by simpa using Fintype.card_le_of_injective s s.injective
  have hi : AlgebraicIndependent ℂ (values q ∘ u) :=
    indep_of_dominant hs fun _ hf => hq.2 _
      (hf.comp (fun (x : Coord n → ℂ) i => x (.inl (s i))) fun _ => Poly.x _)
  refine ⟨⟨s, transport hc ha he u hd hi⟩, ?_⟩
  rintro ⟨v, dom⟩
  exact upper ⟨v, fun f hf van => dom f hf (fun p hp => van p hp.1)⟩

/-- Fixing the coefficients of a paired polynomial retains its nonvanishing
on the cut, even when the polynomial involves both halves of the pair. -/
theorem open_on_protected_cut (hc : ClosedG V) (hq : Generic V q)
    (ha : Agree signals V (values q) e) (P : MvPolynomial (Coord n) ℂ)
    (fixed : ∀ j ∈ P.support, e (P.coeff j) = algebraMap ℂ K (P.coeff j))
    (live : ∃ p ∈ V, eval (coords p) P ≠ 0) :
    ∃ p ∈ locus V e (values q), eval (coords p) P ≠ 0 := by
  by_contra! van
  obtain ⟨p, hp, nz⟩ := live
  apply nz
  apply hq.2 _ (poly_eval P) _ p hp
  rw [q_eval, aeval_eq_eval₂Hom]
  have zero := locus_reflect hc ha raw P van
  change eval₂ _ (values q ∘ raw) _ = 0
  refine Eq.trans ?_ zero
  change eval₂ _ (values q ∘ raw) _ = eval₂ _ _ _
  rw [eval₂_eq, eval₂_eq]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [fixed _ hj]

private theorem cut_paired_open (hn : 0 < n) (hv : Hyp V) (dim : AddDim V d)
    {f : (Coord n → ℂ) → ℂ} (hf : Poly f) (live : ∃ p ∈ V, f (coords p) ≠ 0)
    (u : Fin (n+1) ↪ Coord n) (hu : Dominant V (fun p i => coords p (u i))) :
    ∃ W ⊆ V, Hyp W ∧ AddDim W d ∧ (Strict V → Strict W) ∧
      (∃ p ∈ W, f (coords p) ≠ 0) ∧ ¬ Dominant W (fun p i => coords p (u i)) := by
  classical
  obtain ⟨P, hP⟩ := as_polynomial hf
  apply with_generic hv.2.1
  intro K _ _ _ q hq
  obtain ⟨e, ha, he, fixed, cut⟩ := protected_cut hq u hu
    (P.coeff '' (P.support : Set _)) ((Finset.finite_toSet P.support).image P.coeff).countable
  refine ⟨locus V e (values q), fun _ hp => hp.1,
    ⟨locus_closed hv.1 _ _, locus_irred hv.1 ha, preserve_free hn hv hq ha he,
      preserve_rotund hv hq ha he⟩, addDim_on_protected_cut hv.1 hq ha he dim,
    strict_on_protected_cut hv hq ha he, ?_, cut⟩
  simp_rw [hP] at live ⊢
  exact open_on_protected_cut hv.1 hq ha P (fun j hj => fixed _ (mem_image_of_mem _ hj)) live

/-- Slice to dimension n while preserving a given paired open, the additive
dimension, and all strict proper-row inequalities when they hold on V. -/
theorem slice_paired_open (hn : 0 < n) (hv : Hyp V) (dim : AddDim V d)
    {f : (Coord n → ℂ) → ℂ} (hf : Poly f) (live : ∃ p ∈ V, f (coords p) ≠ 0) :
    ∃ W ⊆ V, Hyp W ∧ Fold W ∧ AddDim W d ∧ (Strict V → Strict W) ∧
      ∃ p ∈ W, f (coords p) ≠ 0 := by
  classical
  let J := Fin (n+1) ↪ Coord n
  let bad (W : Set (Point n)) (u : J) := Dominant W (fun p i => coords p (u i))
  have step : ∀ t : Finset J, ∃ W ⊆ V, Hyp W ∧ AddDim W d ∧ (Strict V → Strict W) ∧
      (∃ p ∈ W, f (coords p) ≠ 0) ∧ ∀ u ∈ t, ¬ bad W u := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨V, Subset.rfl, hv, dim, id, live, by simp⟩
    | @insert u t _ ih =>
      obtain ⟨W, sub, hw, dw, sw, lw, prev⟩ := ih
      by_cases hu : bad W u
      · obtain ⟨U, usub, uh, ud, su, lu, cut⟩ := cut_paired_open hn hw dw hf lw u hu
        refine ⟨U, usub.trans sub, uh, ud, su ∘ sw, lu, ?_⟩
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | h
        · exact cut
        · exact fun dom => prev j h fun g hg van => dom g hg fun p hp => van p (usub hp)
      · exact ⟨W, sub, hw, dw, sw, lw, fun j hj =>
          (Finset.mem_insert.mp hj).elim (fun h => h ▸ hu) (prev j)⟩
  obtain ⟨W, sub, hw, dw, sw, lw, no⟩ := step Finset.univ
  refine ⟨W, sub, hw, ⟨?_, ?_⟩, dw, sw, lw⟩
  · simpa [ProjectDim, pairMap] using hw.2.2.2 n hn le_rfl 1 (fun x => ⟨x, EAC.add_one x⟩)
  · rintro ⟨u, hu⟩
    exact no u (Finset.mem_univ u) hu

end EAC.ResultI
end

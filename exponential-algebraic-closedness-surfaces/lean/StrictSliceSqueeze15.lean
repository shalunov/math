module
public import StrictAffineSlice15
@[expose] public section
noncomputable section
open Set Filter Topology Module MvPolynomial Cardinal
namespace EAC.ResultI.StrictCone
variable {n k r d : ℕ} {W : Set (Point n)}

theorem toric_image_dimension_le (hc : ClosedG W) (hr : Irred W)
    (dim : ¬ AtLeast W Prod.snd (d+1)) {A : Rows k n} (low : CharDim W A r) : r ≤ d := by
  apply with_generic hr
  intro K _ _ _ q hq
  let M := geom K
  have upper : ran q (fun p => monMap A p.2) ⊆ M.closure (ran q Prod.snd) := by
    rintro _ ⟨i,rfl⟩
    exact character_closure hc hr.1 hq (A i)
  have h := (rank_low hc hq (fun j => signal_regular (character (A j))) low).trans
    ((M.cRk_mono upper).trans ((M.cRk_closure _).le.trans (rank_bound hq dim)))
  exact_mod_cast h

theorem joint_degree_sum (K : Type) [Field K] [Algebra ℂ K] (x y : Fin n → K) :
    Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (range x ∪ range y)) ≤
      Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (range x)) +
      Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (range y)) := by
  simp only [EAC.ResultI.Count.HP.Path.Relative.degree_eq_rank]
  exact le_add_self.trans ((geom K).cRk_inter_add_cRk_union_le _ _)

/-- At a *single* generic w this is the upper half of the sliced Ax
inequality, with no input transcendence-degree bound, no generic-fibre
axiom, and no smoothness/rank assumption on the slice. Works for any
filter and any compatible joint field of its additive and toric germs.
The A-rows and their constant levels may be chosen after w. -/
theorem simultaneous_slice_upper {V : Set (Point (d+2))} {W : Set (Point (d+2))}
    {R} (fib : FiberModel V R W) (H : Submodule ℂ (Vec (d+2)))
    (plane : finrank ℂ H = 2) (ft : FiberTest W (H : Set (Vec (d+2))))
    {ι : Type} [Countable ι] (Q : ι → MvPolynomial (Signals (d+2)) ℂ)
    (nz : ∀ i, ∃ p ∈ W, eval (signals p) (Q i) ≠ 0) :
    ∃ w ∈ W, (∀ i, eval (signals w) (Q i) ≠ 0) ∧
      ∀ (k : ℕ) (A : Rows k (d+2)), k < d+2 → Indep A →
      ∀ (S : Type) (μ : Filter S) (x : S → Vec (d+2)) (y : S → Point (d+2)) (b : Vec (d+2)),
      (∀ᶠ t in μ, x t - b ∈ H ∧ addMap A (x t) = addMap A b) →
      (∀ᶠ t in μ, y t ∈ W ∧ monMap A (y t).2 = monMap A w.2) →
      ∀ (K : Type) [Field K] [Algebra ℂ K] (u v : Fin (d+2) → K),
      (∀ P : MvPolynomial (Fin (d+2)) ℂ, (∀ᶠ t in μ, eval (x t) P = 0) → aeval u P = 0) →
      torusGermIdeal μ y ≤ RingHom.ker (aeval v).toRingHom →
      Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (range u ∪ range v)) ≤ (d+2-k : ℕ) := by
  have dim : ¬ AtLeast W Prod.snd (d+1) := by simpa using fib.codim.2
  obtain ⟨w,hw,hQ,degrees⟩ := simultaneous_character_germ_degree fib.closed fib.irred dim Q nz
  refine ⟨w,hw,hQ,?_⟩
  intro k A proper hi S μ x y b ah yh K _ _ u v g₁ g₂
  obtain ⟨r,cr,test⟩ := proper_dimension_test ft fib.irred.1 A proper hi
  have rle := toric_image_dimension_le fib.closed fib.irred dim cr
  have ale := Submodule.finrank_map_le (integralRows A) H
  have add := additive_affine_slice_degree μ x H A b ah K u g₁
  have mul := degrees k r A cr S μ y yh K v g₂
  have h := (joint_degree_sum K u v).trans (add_le_add add mul)
  have ar : (finrank ℂ H - finrank ℂ (H.map (integralRows A))) + (d-r) ≤ d+2-k := by omega
  exact h.trans (by exact_mod_cast ar)

/-- The sliced Ax dimension lower bound is incompatible with a surviving
positive-rank logarithmic germ at the selected transverse test point. -/
theorem no_positive_slice {K : Type} [Field K] [Algebra ℂ K] {s h : ℕ} {u v : Fin n → K}
    (upper : Algebra.trdeg ℂ (IntermediateField.adjoin ℂ (range u ∪ range v)) ≤ s)
    (coordinates : Fin (s+h) → Coord n)
    (ind : AlgebraicIndependent ℂ (fun j => Sum.elim u v (coordinates j))) : h = 0 := by
  let f := fun j => Sum.elim u v (coordinates j)
  have independent : (geom K).Indep (range f) := ind.to_subtype_range
  have incl : range f ⊆ range u ∪ range v := by
    rintro _ ⟨j,rfl⟩
    cases he : coordinates j with
    | inl i => exact Or.inl ⟨i,by simp [f,he]⟩
    | inr i => exact Or.inr ⟨i,by simp [f,he]⟩
  have rank := independent.cardinalMk_le_cRk_of_subset incl
  rw [mk_range_eq _ ind.injective,mk_fin] at rank
  rw [EAC.ResultI.Count.HP.Path.Relative.degree_eq_rank] at upper
  have bound : s+h ≤ s := by exact_mod_cast rank.trans upper
  omega

end EAC.ResultI.StrictCone
end

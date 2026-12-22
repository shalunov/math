module
public import RelativeResidueGate14

@[expose] public section
noncomputable section
open Set Cardinal Matrix
open scoped Classical
namespace EAC.ResultI.Count.HP.Path.Relative
variable {K : Type} [Field K] [Algebra ℂ K] {n k m : ℕ} {V : Set (Point n)}
  {q : (Point n → ℂ) →ₐ[ℂ] K}

theorem closure_eq_field (s : Set K) :
    (geom K).closure s = ↑((algebraicClosure (IntermediateField.adjoin ℂ s) K).restrictScalars ℂ) := by
  ext x
  rw [geom,AlgebraicIndependent.matroid_closure_eq]
  change x ∈ Subalgebra.algebraicClosure (Algebra.adjoin ℂ s) K ↔ x ∈ algebraicClosure (IntermediateField.adjoin ℂ s) K
  rw [Subalgebra.mem_algebraicClosure,mem_algebraicClosure_iff,IntermediateField.isAlgebraic_adjoin_iff]

/-- If the fast rows finish a square invertible rational row system, every
    original additive coordinate belongs to the field of those linear forms.
    This is used for the one-fast-variable endpoint where the enlarged system
    is not proper. -/
theorem square_recovers_additive {t : ℕ} (W : Rows t n) (dims : n=t) (wi : Indep W)
    (q : (Point n → ℂ) →ₐ[ℂ] K) (Z : IntermediateField ℂ K)
    (hz : ∀ j, q (fun p => addMap W p.1 j) ∈ Z) (i : Fin n) : q (fun p => p.1 i) ∈ Z := by
  let M := W.map (Int.castRingHom ℂ)
  obtain ⟨N,hN⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp (show M.mulVec.Surjective from wi)
  have hNM : N*M=1 := (Matrix.mul_eq_one_comm_of_equiv (finCongr dims.symm)).mp hN
  have eq : (fun p : Point n => p.1 i) = ∑ j, algebraMap ℂ (Point n → ℂ) (N i j) *
      (fun p => addMap W p.1 j) := by
    funext p
    rw [Finset.sum_apply]
    change p.1 i = (N *ᵥ (M *ᵥ p.1)) i
    rw [Matrix.mulVec_mulVec,hNM,Matrix.one_mulVec]
  rw [eq,map_sum]
  exact Z.sum_mem (fun j _ => by rw [map_mul,q.commutes]; exact Z.mul_mem (Z.algebraMap_mem _) (hz _))

theorem row_projection_sets (A : Rows k n) (J : Rows 1 n) (q : (Point n → ℂ) →ₐ[ℂ] K) :
    ran q (block (combined A J)) ⊆ ran q (block A) ∪
      {q (fun p => lin (J 0) p.1), q (fun p => chi (J 0) p.2)} := by
  rintro _ ⟨(i|i),rfl⟩
  · obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl j =>
      apply Or.inl; refine ⟨.inl j,?_⟩
      change q (fun p => lin (A j) p.1) = q (fun p => lin (combined A J _) p.1)
      rw [combined_left]
    | inr j =>
      right; left
      change q (fun p => lin (combined A J _) p.1) = _
      rw [combined_right,Subsingleton.elim j 0]
  · obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
    cases j with
    | inl j =>
      apply Or.inl; refine ⟨.inr j,?_⟩
      change q (fun p => chi (A j) p.2) = q (fun p => chi (combined A J _) p.2)
      rw [combined_left]
    | inr j =>
      right; right
      change q (fun p => chi (combined A J _) p.2) = _
      rw [combined_right,Subsingleton.elim j 0]
/-- Every nonzero integral row in the remaining additive coordinates is
    transcendental over the actual projected function field. The case of just
    one remaining coordinate uses the rank k+1 of (x,y_A), not a nonexistent
    larger proper tight subsystem. -/
theorem fast_row_transcendental (hq : Generic V q) (hV : Surface V) (A : Rows k n) (mx : Maximal V A)
    (B : Rows n k) (C : Rows m n) (D : Rows n m) (dims : k+m=n) (split : B*A+D*C=1)
    (lo : AtLeast V (EAC.joint A) (k+1)) (a : Row m) (ha : a ≠ 0) :
    Transcendental (IntermediateField.adjoin ℂ (ran q (block A)))
      (q (fun p => lin a (addMap C p.1))) := by
  classical
  let U : Rows 1 m := fun _ => a
  let J := U*C
  let W := combined A J
  let X := ran q (block A)
  let f := q (fun p => lin (J 0) p.1)
  let y := q (fun p => chi (J 0) p.2)
  let M := geom K
  let Z := (algebraicClosure (IntermediateField.adjoin ℂ X) K).restrictScalars ℂ
  have hcl : M.closure X = ↑Z := closure_eq_field X
  have hx : X ⊆ M.closure X := M.subset_closure X (by simp [M,geom])
  have fk : M.cRk X ≤ k := rank_bound hq mx.1.2.2.2.2
  have hJ : (fun p : Point n => lin (J 0) p.1) = (fun p => lin a (addMap C p.1)) := by
    funext p; exact congrFun (add_comp U C p.1) 0
  intro alg
  have hf : f ∈ Z := by
    apply mem_algebraicClosure_iff.mpr
    change IsAlgebraic _ (q (fun p => lin (J 0) p.1))
    rwa [hJ]
  have hu : LinearIndependent ℤ U.row := linearIndependent_unique_iff.mpr ha
  obtain ⟨ab,ad,cb,cd⟩ := complement_blocks A B C D dims split
  have wi : Indep W := combined_indep A B C D ab ad cb cd U hu
  have mpos : 0 < m := by
    by_contra! z
    apply ha
    funext i
    have := i.isLt
    omega
  by_cases proper : k+1<n
  · have very := maximal_excludes hV A mx W (by omega) proper wi
    have rank := rank_low (F := block W) hV.1.1 hq (fun i => clear_pair W (Poly.x i)) very
    have sub : ran q (block W) ⊆ M.closure X ∪ {y} := by
      intro v hv
      rcases row_projection_sets A J q hv with h|h
      · exact Or.inl (hx h)
      rcases h with h|h
      · exact Or.inl (h ▸ hcl.symm ▸ hf)
      exact Or.inr h
    have sg : M.cRk ({y}:Set K) ≤ 1 := (M.cRk_le_cardinalMk _).trans (by simp)
    have hs := le_add_self.trans (M.cRk_inter_add_cRk_union_le (M.closure X) {y})
    have bound := rank.trans ((M.cRk_mono sub).trans (hs.trans ((add_le_add (M.cRk_closure X).le sg).trans
      (add_le_add fk (le_refl (1:Cardinal))))))
    have bad : k+1+1 ≤ k+1 := by exact_mod_cast bound
    omega
  · have sq : n=k+1 := by omega
    have first : ∀ j, q (fun p => addMap W p.1 j) ∈ Z := by
      intro i
      obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
      cases j with
      | inl j =>
        change q (fun p => lin (combined A J _) p.1) ∈ Z
        rw [combined_left]
        have hh := hx (show q (fun p => addMap A p.1 j) ∈ X from ⟨.inl j,rfl⟩)
        rwa [hcl] at hh
      | inr j =>
        change q (fun p => lin (combined A J _) p.1) ∈ Z
        rw [combined_right,Subsingleton.elim j 0]
        exact hf
    have incl : ran q Prod.fst ∪ mySet q A ⊆ M.closure X := by
      rintro _ (⟨i,rfl⟩|⟨i,rfl⟩)
      · rw [hcl]
        exact square_recovers_additive W sq wi q Z first i
      · exact hx ⟨.inr i,rfl⟩
    have bound := (joint_low hV.1.1 hq lo).trans ((M.cRk_mono incl).trans ((M.cRk_closure _).le.trans fk))
    have bad : k+1≤k := by exact_mod_cast bound
    omega

end EAC.ResultI.Count.HP.Path.Relative
end

module
public import StrictRationalEnvelope14
@[expose] public section
noncomputable section
open Set Cardinal MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n d r k : ℕ} {W : Set (Point n)}

/-- Matroid extension *inside a chosen alphabet of integer rows*. The
extension simultaneously keeps every prescribed row, stays in the alphabet,
and has a surjective d-dimensional tropical section. -/
theorem restricted_character_basis (hc : ClosedG W) (hir : Irred W) (hi : ¬ AtLeast W Prod.snd (d+1))
    (T : Set (Row n)) (B : Rows k n) (bT : ∀ i, B i ∈ T) (low : CharDim W B d)
    (C : Rows r n) (cT : ∀ i, C i ∈ T) (dom : Dominant W (fun p => monMap C p.2)) :
    ∃ D : Rows d n, Dominant W (fun p => monMap D p.2) ∧ (∀ i, D i ∈ T) ∧
      ∀ j, ∃ i, D i = C j := by
  classical
  apply with_generic hir
  intro L _ _ _ q hq
  let z (a : Row n) := values q (character a)
  let M := geom L
  let S := z '' T
  have ind : AlgebraicIndependent ℂ (fun i => z (C i)) := indep_of_dominant dom
    (fun _ hf => q_project hc hq C (hf.comp (fun (x : Coord r → ℂ) i => x (.inr i)) (fun _ => Poly.x _)))
  have s : range (fun i => z (C i)) ⊆ S := by rintro _ ⟨i,rfl⟩; exact ⟨C i,cT i,rfl⟩
  have indep : M.Indep (range (fun i => z (C i))) := ind.to_subtype_range
  obtain ⟨G,hG,inc⟩ := indep.subset_isBasis_of_subset s (by simp [M,geom])
  have inS : ran q (fun p => monMap B p.2) ⊆ S := by
    rintro _ ⟨i,rfl⟩
    exact ⟨B i,bT i,rfl⟩
  have upper : S ⊆ M.closure (ran q Prod.snd) := by
    rintro _ ⟨a,_,rfl⟩
    exact character_closure hc hir.1 hq a
  have rank : M.cRk S = d := le_antisymm
    ((M.cRk_mono upper).trans ((M.cRk_closure _).le.trans (rank_bound hq hi)))
    ((rank_low hc hq (fun j => signal_regular (character (B j))) low).trans (M.cRk_mono inS))
  have count : #(Fin d) = #↥G := by rw [mk_fin,hG.cardinalMk_eq_cRk,rank]
  obtain ⟨e⟩ := Cardinal.eq.mp count
  have choose (b : G) : ∃ a ∈ T, z a = b.val ∧ ∀ i, z (C i) = b.val → C i = a := by
    by_cases yes : ∃ i, z (C i) = b.val
    · obtain ⟨i,he⟩ := yes
      exact ⟨C i,cT i,he,fun j hj => congrArg C (ind.injective (hj.trans he.symm))⟩
    · obtain ⟨a,ain,ha⟩ := hG.subset b.2
      exact ⟨a,ain,ha,fun i hi => (yes ⟨i,hi⟩).elim⟩
  choose a ain ha force using choose
  let D : Rows d n := fun i => a (e i)
  have hind : AlgebraicIndependent ℂ (fun i => z (D i)) := by
    have he : (fun i => z (D i)) = fun i => (e i).val := funext fun i => ha (e i)
    rw [he]
    exact (show AlgebraicIndependent ℂ ((↑) : G → L) from hG.indep).comp e e.injective
  refine ⟨D,dominant_of_independent hq hind,fun i => ain (e i),fun i => ?_⟩
  let b : G := ⟨z (C i),inc (mem_range_self i)⟩
  refine ⟨e.symm b,?_⟩
  change a (e (e.symm b)) = C i
  rw [e.apply_symm_apply]
  exact (force b i rfl).symm

end EAC.ResultI.StrictCone
end

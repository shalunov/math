module
public import StrictRationalPlane14
@[expose] public section
noncomputable section
open Set Cardinal MvPolynomial
namespace EAC.ResultI.StrictCone
variable {n d r : ℕ} {W : Set (Point n)} {K : Type} [Field K] [Algebra ℂ K]

theorem dominant_of_independent {q : (Point n → ℂ) →ₐ[ℂ] K} (hq : Generic W q)
    {F : Point n → Vec r} (ind : AlgebraicIndependent ℂ (fun i => q (fun p => F p i))) :
    Dominant W F := by
  intro f hf he x
  obtain ⟨P,hP⟩ := as_polynomial hf
  simp_rw [hP] at he ⊢
  have hh := hq.1 _ he
  rw [q_eval] at hh
  have eq := (algebraicIndependent_iff_injective_aeval.mp ind) (hh.trans (map_zero _).symm)
  rw [eq,map_zero]

/-- Extend any prescribed algebraically dominant integral character tuple
to a full toric transcendence basis of integral characters on the actual
fibre, keeping the original integer rows literally in the new matrix. -/
theorem extend_character_basis (hc : ClosedG W) (hir : Irred W)
    (lo : AtLeast W Prod.snd d) (hi : ¬ AtLeast W Prod.snd (d+1))
    (C : Rows r n) (dom : Dominant W (fun p => monMap C p.2)) :
    ∃ D : Rows d n, Dominant W (fun p => monMap D p.2) ∧ ∀ j, ∃ i, D i = C j := by
  classical
  apply with_generic hir
  intro L _ _ _ q hq
  let z (a : Row n) := values q (character a)
  let M := geom L
  have ind : AlgebraicIndependent ℂ (fun i => z (C i)) := indep_of_dominant dom
    (fun _ hf => q_project hc hq C (hf.comp (fun (x : Coord r → ℂ) i => x (.inr i)) (fun _ => Poly.x _)))
  have s : range (fun i => z (C i)) ⊆ range z := by rintro _ ⟨i,rfl⟩; exact mem_range_self _
  have indep : M.Indep (range (fun i => z (C i))) := ind.to_subtype_range
  obtain ⟨B,hB,inc⟩ := indep.subset_isBasis_of_subset s (by simp [M,geom])
  have coords_le : ran q Prod.snd ⊆ range z := by
    rintro _ ⟨i,rfl⟩
    refine ⟨(1 : Rows n n) i,q_zero hq (fun p _ => ?_)⟩
    exact congrFun (mon_one p.2) i
  have upper : range z ⊆ M.closure (ran q Prod.snd) := by
    rintro _ ⟨a,rfl⟩
    exact character_closure hc hir.1 hq a
  have rank : M.cRk (range z) = d := le_antisymm
    ((M.cRk_mono upper).trans ((M.cRk_closure _).le.trans (rank_bound hq hi)))
    ((rank_low hc hq (fun j => signal_regular (raw (.inr j))) lo).trans (M.cRk_mono coords_le))
  have count : #(Fin d) = #↥B := by rw [mk_fin,hB.cardinalMk_eq_cRk,rank]
  obtain ⟨e⟩ := Cardinal.eq.mp count
  have choose (b : B) : ∃ a : Row n, z a = b.val ∧ ∀ i, z (C i) = b.val → C i = a := by
    by_cases yes : ∃ i, z (C i) = b.val
    · obtain ⟨i,he⟩ := yes
      exact ⟨C i,he,fun j hj => congrArg C (ind.injective (hj.trans he.symm))⟩
    · obtain ⟨a,ha⟩ := hB.subset b.2
      exact ⟨a,ha,fun i hi => (yes ⟨i,hi⟩).elim⟩
  choose a ha force using choose
  let D : Rows d n := fun i => a (e i)
  have hind : AlgebraicIndependent ℂ (fun i => z (D i)) := by
    have he : (fun i => z (D i)) = fun i => (e i).val := funext fun i => ha (e i)
    rw [he]
    exact (show AlgebraicIndependent ℂ ((↑) : B → L) from hB.indep).comp e e.injective
  refine ⟨D,dominant_of_independent hq hind,fun i => ?_⟩
  let b : B := ⟨z (C i),inc (mem_range_self i)⟩
  refine ⟨e.symm b,?_⟩
  change a (e (e.symm b)) = C i
  rw [e.apply_symm_apply]
  exact (force b i rfl).symm

end EAC.ResultI.StrictCone
end

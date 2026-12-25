import Mathlib.Topology.Algebra.Nonarchimedean.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.GroupTheory.GroupAction.FixingSubgroup
import Mathlib.GroupTheory.Perm.Basic

/-! The full symmetric group on the naturals with the pointwise topology. -/
namespace InvariantsUniversality.OrbitCompact.Permutations

open Set Topology TopologicalSpace Function

/-- Pointwise convergence in the discrete naturals. -/
scoped instance pointwise : TopologicalSpace (Equiv.Perm ℕ) :=
  induced (fun p : Equiv.Perm ℕ => (p : ℕ → ℕ)) inferInstance

theorem forward : IsInducing (fun p : Equiv.Perm ℕ => (p : ℕ → ℕ)) := ⟨rfl⟩

theorem backward : Continuous (fun p : Equiv.Perm ℕ => (p.symm : ℕ → ℕ)) := by
  apply continuous_pi
  intro n
  rw [continuous_def]
  intro V _
  apply isOpen_iff_mem_nhds.mpr
  intro g hg
  have he : Continuous (fun p : Equiv.Perm ℕ => p (g.symm n)) :=
    (continuous_apply _).comp forward.continuous
  have hu := ((isOpen_discrete ({n} : Set ℕ)).preimage he).mem_nhds
    (show g (g.symm n) = n from g.apply_symm_apply n)
  apply Filter.mem_of_superset hu
  intro p hp
  change p.symm n ∈ V
  rw [p.symm_apply_eq.mpr (show p (g.symm n) = n from hp).symm]
  exact hg

/-- Composition on Baire space is jointly continuous. -/
theorem compose : Continuous (fun p : (ℕ → ℕ) × (ℕ → ℕ) => p.1 ∘ p.2) := by
  have ev : Continuous (fun q : (ℕ → ℕ) × ℕ => q.1 q.2) :=
    continuous_prod_of_discrete_right.mpr continuous_apply
  exact continuous_pi fun n => ev.comp (continuous_fst.prodMk
    ((continuous_apply n).comp continuous_snd))

/-- The same topology results from recording both directions. -/
theorem pair_embedding : IsClosedEmbedding
    (fun p : Equiv.Perm ℕ => ((p : ℕ → ℕ), (p.symm : ℕ → ℕ))) := by
  refine ⟨⟨.of_comp (forward.continuous.prodMk backward) continuous_fst forward,
    fun _ _ h => Equiv.ext (congrFun (congrArg Prod.fst h))⟩, ?_⟩
  have eq : range (fun p : Equiv.Perm ℕ => ((p : ℕ → ℕ), (p.symm : ℕ → ℕ))) =
      {w | w.1 ∘ w.2 = id} ∩ {w | w.2 ∘ w.1 = id} := by
    ext w
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨funext p.apply_symm_apply, funext p.symm_apply_apply⟩
    · rintro ⟨h, k⟩
      exact ⟨⟨w.1, w.2, congrFun k, congrFun h⟩, rfl⟩
  rw [eq]
  exact (isClosed_eq compose continuous_const).inter
    (isClosed_eq (compose.comp continuous_swap) continuous_const)

scoped instance permPolish : PolishSpace (Equiv.Perm ℕ) := pair_embedding.polishSpace

theorem topologicalGroup : IsTopologicalGroup (Equiv.Perm ℕ) where
  continuous_mul := forward.continuous_iff.mpr
    (compose.comp ((forward.continuous.comp continuous_fst).prodMk
      (forward.continuous.comp continuous_snd)))
  continuous_inv := forward.continuous_iff.mpr backward

/-- Pointwise stabilizers of finite subsets of ℕ are open. -/
theorem open_fixing (s : Finset ℕ) :
    IsOpen (fixingSubgroup (Equiv.Perm ℕ) (s : Set ℕ) : Set (Equiv.Perm ℕ)) := by
  have e : (fixingSubgroup (Equiv.Perm ℕ) (s : Set ℕ) : Set (Equiv.Perm ℕ)) =
      ⋂ n ∈ s, (fun p : Equiv.Perm ℕ => p n) ⁻¹' {n} := by
    ext p
    simp only [SetLike.mem_coe, mem_fixingSubgroup_iff, Equiv.Perm.smul_def,
      mem_iInter, mem_preimage, mem_singleton_iff]
  rw [e]
  exact isOpen_biInter_finset fun n _ =>
    (isOpen_discrete _).preimage ((continuous_apply n).comp forward.continuous)

scoped instance permNonarchimedean : NonarchimedeanGroup (Equiv.Perm ℕ) where
  toIsTopologicalGroup := topologicalGroup
  is_nonarchimedean U hU := by
    obtain ⟨V, sub, op, h⟩ := mem_nhds_iff.mp hU
    obtain ⟨W, oW, rfl⟩ := forward.isOpen_iff.mp op
    obtain ⟨s, T, hT, hs⟩ := isOpen_pi_iff.mp oW id h
    refine ⟨⟨fixingSubgroup _ (s : Set ℕ), open_fixing s⟩, ?_⟩
    intro p hp
    apply sub
    apply hs
    intro n hn
    have e : p n = n := (mem_fixingSubgroup_iff (Equiv.Perm ℕ)).mp hp n hn
    change p n ∈ T n
    rw [e]
    exact (hT n hn).2

scoped instance permMeasurable : MeasurableSpace (Equiv.Perm ℕ) := borel _
scoped instance permBorel : BorelSpace (Equiv.Perm ℕ) := ⟨rfl⟩

end InvariantsUniversality.OrbitCompact.Permutations

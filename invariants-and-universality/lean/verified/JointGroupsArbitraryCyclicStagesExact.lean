module
public import JointGroupsBoundedDecompositionExact
public import JointGroupsFactorialSplitExact
public import JointGroupsTableTensorExact
public import JointGroupsEmbedSmallDivisibleExact

@[expose] public section
open scoped Cardinal DirectSum
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

def intCyclicZeroEquiv : IntCyclic 0 ≃+ ℤ := by
  have H : AddSubgroup.zmultiples (0 : ℤ) = ⊥ := by
    ext x
    rw [AddSubgroup.mem_zmultiples_iff]
    simp [eq_comm]
  change (ℤ ⧸ AddSubgroup.zmultiples (0 : ℤ)) ≃+ ℤ
  rw [H]
  exact QuotientAddGroup.quotientBot

theorem cyclicDecompAt_integralFree {I : Type u} {b : Cardinal.{u}} (hI : Cardinal.mk I ≤ b) :
    CyclicDecompAt (I →₀ ℤ) b := by
  classical
  refine ⟨I,fun _ => 0,hI,⟨?_⟩⟩
  exact (directSumComponentEquiv (fun _ : I => intCyclicZeroEquiv)).trans finsuppAddEquivDFinsupp.symm

theorem abelian_has_cyclic_stages {A : Type u} [AddCommGroup A] {a : Cardinal.{u}}
    (ha : ℵ₀ ≤ a) (hA : Cardinal.mk A ≤ a) :
    ∃ S : AdditiveStages A, Nonempty (StageCyclicPresentation A S a) := by
  obtain ⟨f,hf⟩ := embeds_small_divisible A hA
  let S := factorialStages f
  have hEach (n : ℕ) : CyclicDecompAt (S.level n) a := by
    obtain ⟨I,K,⟨E⟩,hI,hK⟩ := factorialStage_splits hf n
    have hcard : Cardinal.mk K ≤ a :=
      (Cardinal.mk_subtype_le _).trans ((Cardinal.mk_subtype_le _).trans hA)
    have ht := bounded_torsion_cyclicDecompAt n.factorial (Nat.factorial_pos n) ha K hcard hK
    exact cyclicDecompAt_congr E (cyclicDecompAt_prod ha ht (cyclicDecompAt_integralFree hI))
  choose I ord hi H using hEach
  exact ⟨S,⟨⟨I,hi,ord,fun n => Classical.choice (H n)⟩⟩⟩

#print axioms abelian_has_cyclic_stages
end
end IU.Root.Ch17.JointGroups

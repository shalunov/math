module
public import JointGroupsMultiCyclicExact
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public section
open scoped DirectSum BigOperators Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

theorem alternate_cyclic_local {r : ℕ} {I K D : Type u} [LinearOrder K] [AddCommGroup D]
    (e : I ↪ K) (n : I → ℕ)
    (c : (⨁ j, IntCyclic (n j)) [⋀^Fin r]→ₗ[ℤ] D) :
    ∃ t : MultilinearMap ℤ (fun _ : Fin r => ⨁ j, IntCyclic (n j)) D,
      t.alternatization = c := by
  let G (j : Fin r → I) := multicyclicGenerator (fun _ => n) j
  let d (j : Fin r → I) : D := if StrictMono (e ∘ j) then c (G j) else 0
  have hd (j : Fin r → I) (i : Fin r) : (n (j i) : ℤ) • d j = 0 := by
    unfold d
    split_ifs
    · have hM := c.toMultilinearMap.map_update_smul (G j) i (n (j i) : ℤ) (G j i)
      rw [show (n (j i) : ℤ) • G j i = 0 from multicyclicGenerator_annihilated (fun _ => n) j i,
        c.toMultilinearMap.map_update_zero,Function.update_eq_self] at hM
      exact hM.symm
    · exact smul_zero _
  have hE : ∃ t : MultilinearMap ℤ (fun _ : Fin r => ⨁ j, IntCyclic (n j)) D,
      ∀ j, t (G j) = d j := finite_multicyclic_extend r (fun _ => I) (fun _ => n) d hd
  obtain ⟨t,ht⟩ := hE
  refine ⟨t,?_⟩
  suffices h' : (t.alternatization).toMultilinearMap = c.toMultilinearMap by
    exact AlternatingMap.ext (fun j => DFunLike.congr_fun h' j)
  apply finite_multicyclic_ext r (fun _ => I) (fun _ => n)
  intro j
  change t.alternatization (G j) = c (G j)
  by_cases hI : Function.Injective j
  · let s := Tuple.sort (e ∘ j)
    have hs : StrictMono ((e ∘ j) ∘ s) :=
      (Tuple.monotone_sort (e ∘ j)).strictMono_of_injective ((e.injective.comp hI).comp s.injective)
    have hterm (σ : Equiv.Perm (Fin r)) : t.domDomCongr σ (G j) = d (j ∘ σ) := ht _
    rw [MultilinearMap.alternatization_apply]
    trans Equiv.Perm.sign s • t.domDomCongr s (G j)
    · apply Finset.sum_eq_single s
      · intro σ _ hne
        have hnot : ¬ StrictMono (e ∘ (j ∘ σ)) := by
          intro h
          have he : (e ∘ j) ∘ σ = (e ∘ j) ∘ s := (Tuple.comp_sort_eq_comp_iff_monotone).mpr h.monotone
          apply hne
          apply Equiv.ext
          intro i
          exact (e.injective.comp hI) (congrFun he i)
        rw [hterm]
        unfold d
        rw [ite_eq_right hnot,smul_zero]
      · simp
    · rw [hterm]
      unfold d
      rw [ite_eq_left (show StrictMono (e ∘ (j ∘ s)) from hs)]
      change Equiv.Perm.sign s • c (G j ∘ s) = c (G j)
      rw [c.map_perm,smul_smul,Int.units_mul_self,one_smul]
  · obtain ⟨i,k,hjk,hik⟩ := Function.not_injective_iff.mp hI
    have he : G j i = G j k := congrArg (fun a : I =>
      DirectSum.of (fun j => IntCyclic (n j)) a (intCyclicOne (n a))) hjk
    rw [t.alternatization.map_eq_zero_of_eq _ he hik,c.map_eq_zero_of_eq _ he hik]

#print axioms alternate_cyclic_local
end
end IU.Root.Ch17.JointGroups

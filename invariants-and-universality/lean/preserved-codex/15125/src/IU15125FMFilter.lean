import IU15125FMQuot
import Mathlib.Order.Filter.Ultrafilter.Basic

/-! The maximal filter and the restricted ultraproduct congruence
in the proof of Freese–McKenzie, Theorem 10.1. -/

open Filter

namespace InvariantsUniversality.ResidualDetector.Whole

universe u v

noncomputable section

variable {σ : Signature.{v}} {A I : Type u} [AlgebraOf σ A]

theorem kernel_antitone (η : Set I → Congruence σ A)
    (hη : ∀ J K, η (J ∪ K) = η J ⊓ η K) : Antitone η := by
  intro J K h
  have eq := hη J K
  rw [Set.union_eq_right.mpr h] at eq
  exact eq.le.trans inf_le_left

/-- Extend a maximal filter of sets with kernel below θ to an ultrafilter.
Adjoining the complement of a member J must fail. Any offending K has
η K outside θ and η (J ∪ K) below θ. -/
theorem filter_split (η : Set I → Congruence σ A) (θ : Congruence σ A)
    (hη : ∀ J K, η (J ∪ K) = η J ⊓ η K) (htop : η Set.univ ≤ θ)
    (hbot : ¬ η ∅ ≤ θ) :
    ∃ U : Ultrafilter I, ∀ J ∈ U, η J ≤ θ ∨
      ∃ ρ : Congruence σ A, ¬ ρ ≤ θ ∧ η J ⊓ ρ ≤ θ := by
  let S : Set (Filter I) := { F | ∀ J ∈ F, η J ≤ θ }
  have htop' : (⊤ : Filter I) ∈ S := by
    intro J hJ
    rw [Filter.mem_top.mp hJ]
    exact htop
  have hc : ∀ c ⊆ S, IsChain (· ≥ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, ub ≤ z := by
    intro c hsub hchain y hy
    let _ : Nonempty (↥c) := ⟨⟨y,hy⟩⟩
    refine ⟨⨅ F : ↥c, F.val, ?_, fun z hz => iInf_le (fun F : ↥c => F.val) ⟨z,hz⟩⟩
    intro J hJ
    obtain ⟨F,hF⟩ := (Filter.mem_iInf_of_directed hchain.directedOn.directed_val J).mp hJ
    exact hsub F.property J hF
  obtain ⟨F,_,hF,hmin⟩ := zorn_ge_nonempty₀ S hc ⊤ htop'
  let _ : NeBot F := ⟨fun h => hbot (hF ∅ (Filter.empty_mem_iff_bot.mpr h))⟩
  refine ⟨Ultrafilter.of F,?_⟩
  intro J hJ
  right
  by_contra h
  have hg : F ⊓ 𝓟 Jᶜ ∈ S := by
    intro K hK
    by_contra hn
    apply h
    refine ⟨η K,hn,?_⟩
    rw [← hη]
    apply hF
    simpa only [compl_compl] using Filter.mem_inf_principal'.mp hK
  have hcompl : Jᶜ ∈ F := Filter.le_principal_iff.mp ((hmin hg inf_le_left).trans inf_le_right)
  exact (Ultrafilter.compl_notMem_iff.mpr hJ) (Ultrafilter.of_le F hcompl)

/-- Use the literal set witnesses in the relation, deriving its laws
from the directed union of the image congruences. -/
def ultraCon (η : Set I → Congruence σ A)
    (hη : ∀ J K, η (J ∪ K) = η J ⊓ η K) (U : Ultrafilter I) : Congruence σ A := by
  let S := η '' {J | J ∈ U}
  have hdir : DirectedOn (· ≤ ·) S := by
    rintro _ ⟨J,hJ,rfl⟩ _ ⟨K,hK,rfl⟩
    refine ⟨η (J ∩ K),⟨J ∩ K,?_,rfl⟩,kernel_antitone η hη Set.inter_subset_left,
      kernel_antitone η hη Set.inter_subset_right⟩
    exact Filter.inter_mem (f:=(U : Filter I)) hJ hK
  have hne : S.Nonempty := ⟨η Set.univ,Set.univ,Filter.univ_mem (f:=(U : Filter I)),rfl⟩
  let D := directedUnion S hdir hne
  have eq (x y : A) : (∃ J ∈ U, (η J).Rel x y) ↔ D.Rel x y := by
    constructor
    · rintro ⟨J,hJ,h⟩
      exact ⟨η J,⟨J,hJ,rfl⟩,h⟩
    · rintro ⟨_,⟨J,hJ,rfl⟩,h⟩
      exact ⟨J,hJ,h⟩
  exact {
    Rel := fun x y => ∃ J ∈ U, (η J).Rel x y
    refl := fun x => (eq _ _).mpr (D.refl x)
    symm := fun h => (eq _ _).mpr (D.symm ((eq _ _).mp h))
    trans := fun h k => (eq _ _).mpr (D.trans ((eq _ _).mp h) ((eq _ _).mp k))
    compatible := fun o a b h => (eq _ _).mpr
      (D.compatible o a b (fun i => (eq _ _).mp (h i)))
  }

end
end InvariantsUniversality.ResidualDetector.Whole

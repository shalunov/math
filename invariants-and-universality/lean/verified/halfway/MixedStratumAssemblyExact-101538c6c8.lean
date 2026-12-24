module
public import MixedStratumDescentExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators
open Function
noncomputable section

variable {I : Type*} [Fintype I]
variable {A : I → Type*} {D : Type*}
variable [∀ i, AddCommGroup (A i)] [AddCommGroup D]

def vanishesOn (T : ∀ i, Submodule ℤ (A i)) (f : MultilinearMap ℤ A D) (J : Finset I) : Prop :=
  ∀ x : ∀ i, A i, (∀ i ∈ J, x i ∈ T i) → f x = 0

variable {H : Finset I → I → Type*} [∀ J i, AddCommGroup (H J i)]

def StageReceiver (T : ∀ i, Submodule ℤ (A i)) (F : ∀ J, MultilinearMap ℤ (H J) D) : Prop :=
  ∀ (J : Finset I) (f : MultilinearMap ℤ A D),
    (∀ K, J ⊂ K → vanishesOn T f K) →
    ∃ p : ∀ i, A i →ₗ[ℤ] H J i,
      (∀ i ∉ J, ∀ a ∈ T i, p i a = 0) ∧
      (∀ x, (∀ i ∈ J, x i ∈ T i) → F J (fun i => p i (x i)) = f x)

theorem assemble_stratum_receivers (T : ∀ i, Submodule ℤ (A i))
    (F : ∀ J, MultilinearMap ℤ (H J) D) (hF : StageReceiver T F)
    (f : MultilinearMap ℤ A D) :
    ∃ p : ∀ J i, A i →ₗ[ℤ] H J i, ∀ x, f x = ∑ J : Finset I, F J (fun i => p J i (x i)) := by
  have work (R : Finset (Finset I)) :
      ∀ f : MultilinearMap ℤ A D,
      (∀ J ∈ R, ∀ K ⊆ J, K ∈ R) →
      (∀ K ∉ R, vanishesOn T f K) →
      ∃ p : ∀ J i, A i →ₗ[ℤ] H J i, ∀ x, f x = ∑ J ∈ R, F J (fun i => p J i (x i)) := by
    induction R using Finset.strongInductionOn
    · rename_i R ih
      intro f down hv
      by_cases hR : R.Nonempty
      · obtain ⟨J,hJ,hmax⟩ := Finset.exists_max_image R Finset.card hR
        have hn (K : Finset I) (hJK : J ⊂ K) : K ∉ R := fun hK =>
          (Finset.card_lt_card hJK).not_ge (hmax K hK)
        obtain ⟨p,hp,hcorr⟩ := hF J f (fun K hK => hv K (hn K hK))
        let f' := f - (F J).compLinearMap p
        have hv' (K : Finset I) (hK : K ∉ R.erase J) : vanishesOn T f' K := by
          intro x hx
          by_cases hKJ : K=J
          · subst K
            change f x - F J (fun i => p i (x i)) = 0
            rw [hcorr x hx,sub_self]
          · have hK' : K ∉ R := by
              intro hK'
              exact hK (Finset.mem_erase.mpr ⟨hKJ,hK'⟩)
            have hdiff : ∃ i ∈ K, i ∉ J := by
              by_contra! h
              exact hK' (down J hJ K h)
            obtain ⟨i,hi,hi'⟩ := hdiff
            have hz : F J (fun i => p i (x i)) = 0 :=
              (F J).map_coord_zero i (hp i hi' (x i) (hx i hi))
            change f x - F J (fun i => p i (x i)) = 0
            rw [hv K hK' x hx,hz,sub_zero]
        have down' : ∀ A ∈ R.erase J, ∀ B ⊆ A, B∈R.erase J := by
          intro A hA B hB
          obtain ⟨hAJ,hAr⟩ := Finset.mem_erase.mp hA
          refine Finset.mem_erase.mpr ⟨?_,down A hAr B hB⟩
          rintro rfl
          exact hn A (Finset.ssubset_iff_subset_ne.mpr ⟨hB,hAJ.symm⟩) hAr
        obtain ⟨q,hq⟩ := ih (R.erase J) (Finset.erase_ssubset hJ) f' down' hv'
        let P (K : Finset I) : ∀ i, A i →ₗ[ℤ] H K i := if h : K=J then h.symm ▸ p else q K
        have peq : P J = p := by simp [P]
        have pne (K : Finset I) (h : K≠J) : P K = q K := by simp [P,h]
        refine ⟨P,fun x => ?_⟩
        have ee : (∑ K ∈ R.erase J, F K (fun i => P K i (x i))) =
            ∑ K ∈ R.erase J, F K (fun i => q K i (x i)) := by
          apply Finset.sum_congr rfl
          intro K hK
          rw [pne K (Finset.mem_erase.mp hK).1]
        have hsum := Finset.sum_erase_add _ (fun K => F K (fun i => P K i (x i))) hJ
        rw [← hsum,ee,← hq,peq]
        change f x = f x - F J (fun i => p i (x i)) + F J (fun i => p i (x i))
        abel
      · have he : R=∅ := Finset.not_nonempty_iff_eq_empty.mp hR
        subst R
        refine ⟨fun _ _ => 0,fun x => ?_⟩
        simp only [Finset.sum_empty]
        exact hv ∅ (by simp) x (by simp)
  exact work Finset.univ f (by simp) (by simp)

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.assemble_stratum_receivers

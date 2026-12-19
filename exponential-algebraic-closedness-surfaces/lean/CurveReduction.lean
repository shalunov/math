module
public import ModelBuild
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

open Cardinal
variable {n : ℕ} {K : Type} [Field K] [Algebra ℂ K] {V : Set (Point n)}
  {q : (Point n → ℂ) →ₐ[ℂ] K}

/-- The general curve-normalization input. It only concerns a function
field of one variable with a finite generating tuple. -/
def Uniformize : Prop :=
  ∀ {n : ℕ} {L : Type} [Field L] [Algebra ℂ L] (x : Fin n → L),
    IntermediateField.adjoin ℂ (range x) = ⊤ → Algebra.trdeg ℂ L = 1 → Realized x

theorem coordinates_generate (q : (Point n → ℂ) →ₐ[ℂ] K) :
    IntermediateField.adjoin ℂ (range (addValue q)) = ⊤ := by
  apply top_unique
  rintro ⟨x,hx⟩ ht
  clear ht
  let S := IntermediateField.adjoin ℂ (range (addValue q))
  change x ∈ IntermediateField.adjoin ℂ (ran q Prod.fst) at hx
  change (⟨x,hx⟩ : functionField q) ∈ S
  induction hx using IntermediateField.adjoin_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact IntermediateField.subset_adjoin ℂ _ (mem_range_self (f := addValue q) i)
  | algebraMap c => exact S.algebraMap_mem c
  | add x y hx hy h g => exact S.add_mem h g
  | inv x hx h => exact S.inv_mem h
  | mul x y hx hy h g => exact S.mul_mem h g

theorem degree_one (hq : Generic V q) (e : AddDim V 1) :
    Algebra.trdeg ℂ (functionField q) = 1 := by
  refine le_antisymm (by simpa using (degree_bound _).trans (rank_bound hq e.2)) ?_
  obtain ⟨u,hu⟩ := e.1
  have hi : AlgebraicIndependent ℂ (fun i => addValue q (u i)) := by
    apply AlgebraicIndependent.of_comp (functionField q).val
    exact ind_coords hq (s := u.trans (Function.Embedding.inl ..)) hu
  simpa using hi.cardinalMk_le_trdeg

/-- If no compatible Laurent model exists, the specific one-variable
field furnished by the generic point lacks a meromorphic realization. -/
theorem missing_curve (hv : Hyp V) (hf : Fold V) (hd : AddDim V 1) (hm : ¬Modeled V) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra ℂ L) (x : Fin n → L),
      IntermediateField.adjoin ℂ (range x) = ⊤ ∧ Algebra.trdeg ℂ L = 1 ∧ ¬ Realized x := by
  apply with_generic hv.2.1
  intro K _ _ _ q hq
  exact ⟨functionField q,inferInstance,inferInstance,addValue q,coordinates_generate q,
    degree_one hq hd,fun hr => hm (build_model hq hv hf hd hr)⟩

theorem no_uniformization (hv : Hyp V) (hf : Fold V) (hd : AddDim V 1)
    (hm : ¬Modeled V) : ¬Uniformize := by
  obtain ⟨L,t,u,x,hx,h1,hno⟩ := missing_curve hv hf hd hm
  exact fun h => hno (h x hx h1)
end EAC.ResultI
end

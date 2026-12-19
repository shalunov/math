module
public import Valuation11
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
@[expose] public section
noncomputable section
open Set Polynomial IntermediateField
namespace EAC.ResultI.Count.HP.Path.Residue
variable {C K : Type} [Field C] [Field K] [Algebra C K] {t : K}

/-- Extend the singleton to a basis. The complement generates k. -/
theorem split_basis (ht : Transcendental C t) :
    ∃ k : IntermediateField C K, Transcendental k t ∧
      Algebra.IsAlgebraic (IntermediateField.adjoin k {t}) K := by
  let M := AlgebraicIndependent.matroid C K
  have hi : AlgebraicIndependent C (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.mpr ht
  have ht' : M.Indep {t} := by
    simpa only [range_const] using
      (show M.Indep (range (fun _ : Unit => t)) from hi.to_subtype_range)
  obtain ⟨B,hB,hle⟩ := ht'.subset_isBasis_of_subset (subset_univ _) (by simp [M])
  let S := B \ {t}
  have e : insert t S = B := by rw [show S = B \ {t} from rfl,insert_sdiff_singleton,insert_eq_of_mem (hle (mem_singleton _))]
  have hb := AlgebraicIndependent.matroid_isBasis_iff.mp hB
  refine ⟨IntermediateField.adjoin C S,IntermediateField.transcendental_adjoin_iff.mpr ?_,?_⟩
  · have hs : t ∉ S := by simp [S]
    have he : AlgebraicIndepOn C id (insert t S) := e.symm ▸ hb.1
    have hh := ((AlgebraicIndepOn.insert_iff hs).mp he).2
    have eS : id '' S = S := Set.image_id _
    rw [eS] at hh
    exact hh
  have hall : Algebra.IsAlgebraic (IntermediateField.adjoin C B) K :=
    IntermediateField.isAlgebraic_adjoin_iff_top.mpr ⟨fun x => hb.2.2 x (mem_univ _)⟩
  have he := IntermediateField.adjoin_adjoin_left C S {t}
  rw [union_comm,singleton_union,e] at he
  rw [← he] at hall
  exact hall

theorem rational_line (ht : Transcendental C t) :
    Line C (⟨t,mem_adjoin_simple_self C t⟩ : IntermediateField.adjoin C {t}) := by
  let F := IntermediateField.adjoin C {t}
  let a : F := ⟨t,mem_adjoin_simple_self C t⟩
  change Line C a
  constructor
  · rw [transcendental_iff_injective]
    intro p q he
    apply transcendental_iff_injective.mp ht
    change aeval (a : K) p = aeval (a : K) q
    rw [F.aeval_coe,F.aeval_coe,he]
  intro x
  by_cases hx : x = 0
  · exact ⟨0,1,by simp,by simp [hx]⟩
  obtain ⟨p,q,he⟩ := (mem_adjoin_simple_iff C _).mp x.property
  have eq : x = aeval a p / aeval a q := by
    apply F.val.injective
    rw [map_div₀]
    refine he.trans ?_
    change aeval (a : K) p / aeval (a : K) q = (aeval a p : F).val / (aeval a q : F).val
    rw [F.aeval_coe,F.aeval_coe]
  have hq : aeval a q ≠ 0 := fun e => hx (by rw [eq,e,div_zero])
  exact ⟨p,q,hq,(eq_div_iff hq).mp eq⟩
end EAC.ResultI.Count.HP.Path.Residue
end

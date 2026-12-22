module
public import TropicalFibreRank15
@[expose] public section
noncomputable section
open Set Matrix MvPolynomial Cardinal
namespace EAC.ResultI.StrictCone
open Count.HP.Path.Relative
variable {n k:ℕ} {K:Type} [Field K] [Algebra ℂ K] {W:Set (Point n)}
 {q:(Point n→ℂ)→ₐ[ℂ] K}

/-- One actual irreducible closed complex locus in one common character
fibre has EXACTLY the full generic relative tropicalization over the
(non-algebraically-closed) parameter function field. -/
theorem simultaneous_character_fibre [IsAlgClosed K] (hc:ClosedG W) (hq:Generic W q)
    (P:Rows k n) (dom:Dominant W (fun p=>monMap P p.2)) :
    let t:=genericCharacter hc hq
    let A:=IntermediateField.adjoin ℂ (range (fun i=>t.val (P i)))
    ∃ (Z:Set (Point n)) (b:Vec k), ClosedG Z ∧ Irred Z ∧ Z⊆W ∧
       (∀p∈Z,monMap P p.2=b) ∧ Trop Z=TropAt A t ∧
       ∀ {r} (C:Rows r n) (l:ℕ),CharDim Z C l ↔ ↑(l+k) ≤ (geom K).cRk (mySet q P ∪ mySet q C) := by
  classical
  let t:=genericCharacter hc hq
  let v (i:Fin k):=t.val (P i)
  let A:=IntermediateField.adjoin ℂ (range v)
  let B:=algebraicClosure A K
  have vi:AlgebraicIndependent ℂ v:=by
    have eq:v=(fun i=>q (fun p=>monMap P p.2 i)):=funext fun i=>genericCharacter_val hc hq _
    rw [eq]
    exact indep_of_dominant dom (fun _ hf=>q_project hc hq P
      (hf.comp (fun (x:Coord k→ℂ) i=>x (.inr i)) (fun _=>Poly.x _)))
  obtain ⟨D,dc,good⟩:=record_equations hq signals
  obtain ⟨e,fix,rangeE⟩:=generic_constant_field D dc vi
  have agree:=good e fix
  let Z:=specialized W e (values q)
  have eqR (x:K) : x∈e.range ↔ x∈B := by simpa [A,B,closure_eq_field] using rangeE x
  have valR (i:Fin k):v i∈e.range:=(rangeE _).mpr ((geom K).subset_closure _ (by simp [geom]) (mem_range_self i))
  choose b hb using valR
  refine ⟨Z,b,specialized_closed hc _ _,specialized_irred hc agree,fun _ hp=>hp.1,?_,?_,?_⟩
  · intro p pp;funext i
    have vanish := (specialize_zero hc agree (fun _:Fin 1=>character (P i))
      (X 0-C (b i))).mp (by
        simp only [map_sub,eval₂Hom_X',Function.comp_apply,eval₂Hom_C]
        exact sub_eq_zero.mpr ((genericCharacter_val hc hq _).symm.trans (hb i).symm))
    change chi (P i) p.2=b i
    exact sub_eq_zero.mp (show chi (P i) p.2-b i=0 from
      by simpa [signals,character] using vanish p pp)
  · change Trop Z=TropAt A t
    rw [specialized_trop_eq hc hq e agree]
    have same : TropVia e t=TropAt B t:=by
      apply Subset.antisymm
      · apply tropVia_range_le (algebraMap B K) e _ t
        rintro _ ⟨z,rfl⟩; exact (eqR _).mpr z.2
      · apply tropVia_range_le e (algebraMap B K) _ t
        intro z hz;exact ⟨⟨z,(eqR _).mp hz⟩,rfl⟩
    exact same.trans (tropAt_algebraic_constants B inferInstance t)

  · intro r C l
    let y:=fun j=>q (fun p=>monMap C p.2 j)
    have va:range v=mySet q P:=congrArg range (funext fun i=>genericCharacter_val hc hq (P i))
    rw [←va,show mySet q C=range y from rfl,relative_character_rank vi Subset.rfl ((geom K).subset_closure _ (by simp [geom]))]
    refine exists_congr fun u=>?_
    exact (specialize_independent hc agree (fun i=>character (C (u i)))).trans
      (independent_over_parameter_move rangeE (y ∘ u))
end EAC.ResultI.StrictCone
end

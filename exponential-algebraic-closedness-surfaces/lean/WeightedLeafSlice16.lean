module
public import WeightedLeafPencil16
@[expose] public section
noncomputable section
open Set Algebra Cardinal
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Leaf16
variable {F K:Type} [Field F] [Field K] [Algebra F K] {ι:Type} [Countable ι]
theorem generated_degree (S:Set K):trdeg F (IntermediateField.adjoin F S)≤#S:=by
  let L:=IntermediateField.adjoin F S
  let M:=AlgebraicIndependent.matroid F K
  obtain ⟨B,hB⟩:=exists_isTranscendenceBasis F L
  have h:=hB.1.map' (f:=L.val) Subtype.val_injective
  have ind:M.Indep (range (L.val ∘ ((↑):B→L))):=h.to_subtype_range
  have inc:range (L.val∘((↑):B→L))⊆M.closure S:=by
    rw [AlgebraicIndependent.matroid_closure_eq];rintro _ ⟨b,rfl⟩
    exact IsAlgebraic.algHom (IsScalarTower.toAlgHom (Algebra.adjoin F S) L K) (Algebra.IsAlgebraic.isAlgebraic b.val)
  have z:=ind.cardinalMk_le_cRk_of_subset inc
  rw [mk_range_eq _ h.injective,hB.cardinalMk_eq_trdeg,Matroid.cRk_closure] at z
  exact z.trans (M.cRk_le_cardinalMk S)
theorem transcendence_swap (x y:K)(xt:Transcendental F x)(yt:Transcendental (IntermediateField.adjoin F {x}) y):
    Transcendental (IntermediateField.adjoin F {y}) x:=by
  have rr (z:K):range (fun _:Unit=>z)={z}:=by ext v;exact ⟨fun ⟨_,e⟩=>e.symm,fun e=>⟨(),e.symm⟩⟩
  let g (a b:K):Option Unit→K:=fun i=>i.elim a (fun _=>b)
  have sx:AlgebraicIndependent F (fun _:Unit=>x):=algebraicIndependent_unique_type_iff.mpr xt
  have sy:AlgebraicIndependent F (g y x):=by
    apply sx.option_iff_transcendental y |>.mpr
    rw [rr x];exact IntermediateField.transcendental_adjoin_iff.mp yt
  let e:=Equiv.swap (none:Option Unit) (some ())
  have sw:g y x∘e=g x y:=by funext i;cases i with
                             |none=>simp [g,e]
                             |some i=>cases i;simp [g,e]
  have independent:AlgebraicIndependent F (g x y):=sw ▸ sy.comp e e.injective
  have h:Transcendental (Algebra.adjoin F (range (fun _:Unit=>y))) x:=(AlgebraicIndependent.option_iff.mp independent).2
  rw [rr y] at h
  exact IntermediateField.transcendental_adjoin_iff.mpr h
/-- On the algebraic generic surface slice selected by one projection,
all countably many originally nonconstant functions remain transcendental,
even after passing to the relative algebraic closure of the slice constants. -/
theorem rows_on_generic_leaf (x:ι→K)(free:∀i,Transcendental F (x i))(v:Fin 2→K)(ind:AlgebraicIndependent F v)
    {C:Type}[Field C][Uncountable C](j:C→+*F):
    ∃c:C,let z:=v 0+algebraMap F K (j c)*v 1
      let T:=IntermediateField.adjoin F {z}
      ∀i,Transcendental (algebraicClosure T K) (x i):=by
  let L (i:ι):=IntermediateField.adjoin F {x i}
  obtain ⟨c,avoid⟩:=simultaneous_generic_projection L (fun i=>by simpa [L] using generated_degree (F:=F) ({x i}:Set K)) v ind j
  refine ⟨c,?_⟩
  intro z T i
  exact (Algebra.IsAlgebraic.transcendental_iff T (algebraicClosure T K)).mp (transcendence_swap (x i) z (free _) (avoid _))
end EAC.ResultI.Weighted15.Leaf16
end

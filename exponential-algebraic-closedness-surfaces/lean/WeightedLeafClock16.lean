module
public import WeightedLeafSlice16
@[expose] public section
noncomputable section
open Set Algebra Cardinal
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16
variable {F K:Type} [Field F] [Field K] [Algebra F K]
theorem parameters_over_clock (v:Fin 3→K)(ind:AlgebraicIndependent F v):
    AlgebraicIndependent (IntermediateField.adjoin F {v 0}) (fun i:Fin 2=>v i.succ):=by
  let a:Set (Fin 3):={0}
  have sub:AlgebraicIndepOn (Algebra.adjoin F (v '' a)) v aᶜ:=((AlgebraicIndependent.iff_adjoin_image a).mp ind).2
  let j (i:Fin 2):↥(aᶜ):=⟨i.succ,Fin.succ_ne_zero i⟩
  have inj:Function.Injective j:=fun _ _ e=>Fin.succ_injective _ (congrArg Subtype.val e)
  have hj:AlgebraicIndependent (Algebra.adjoin F (v '' a)) (fun i:Fin 2=>v i.succ):=sub.comp j inj
  rw [show v '' a={v 0} by simp [a]] at hj
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr hj

/-- A single fixed complex projection for the first cut over the *moving* clock:
all nonconstant old rows survive base change to algebraically closed slice constants. -/
theorem clock_slice {ι:Type}[Countable ι](v:Fin 3→K)(ind:AlgebraicIndependent F v)
    (x:ι→K)(free:∀i,Transcendental F (x i))
    (clock:∀i,Transcendental (IntermediateField.adjoin F {x i}) (v 0))
    [Uncountable F]:
    ∃c:F, let T:=IntermediateField.adjoin F {v 0}
      let z:=v 1+algebraMap F K c*v 2
      ∀i,Transcendental (algebraicClosure (IntermediateField.adjoin T {z}) K) (x i):=by
  let T:=IntermediateField.adjoin F {v 0}
  have fr(i):Transcendental T (x i):=transcendence_swap _ _ (free i) (clock i)
  obtain ⟨c,h⟩:=rows_on_generic_leaf (F:=T) x fr (fun i:Fin 2=>v i.succ) (parameters_over_clock v ind) (algebraMap F T)
  exact ⟨c,h⟩
end EAC.ResultI.Weighted15.Leaf16
end

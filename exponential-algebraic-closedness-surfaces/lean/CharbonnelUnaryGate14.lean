module
public import CharbonnelFirstOrder14
public import CapsulePositiveFrontier14
public import CharbonnelRows14
public import AllChartInput14
@[expose] public section
noncomputable section
open Set Filter Topology FirstOrder
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
open Many14

theorem formula_unary (cc:ComplementClosed) : Local.Unary := by
  classical
  apply unary_iff_exp_arctan.mpr
  intro m P hp
  let r : Option (Fin m)→Fin (m+1):=Option.elim' 0 Fin.succ
  let S:Set (Space (m+1)):={z|P (Fin.tail z) (z 0)}
  have hs : (univ:Set ℝ).Definable base S := hp.preimage_comp r
  obtain ⟨K,cap⟩:=(definable_positive positive_ops cc hs).fibres
  refine ⟨K,fun x thin s inside=>?_⟩
  let e:=Fintype.equivFin (↥s)
  let a:Fin (Fintype.card (↥s))→ℝ:=fun i=>(e.symm i).1
  have inj:Function.Injective a:=Subtype.val_injective.comp e.symm.injective
  have each i:Local.put (a i) x∈S:=inside _ (e.symm i).2
  have bound:=Rows.finite_fibre_at_point (cap x) thin inj each
  simpa using bound

/-- The final logical join: vertical cell sorting is the sole remaining local
input, without any restriction on quantifier depth, signs, or real parameters. -/
theorem unary_of_vertical (v:∀n,VerticalStep (fun _ S=>Positive S) n) : Local.Unary :=
  formula_unary (global_complement positive_ops v)

theorem chartInput_of_vertical (v:∀n,VerticalStep (fun _ S=>Positive S) n) : Path.ChartInput :=
  Path.chartInput_iff_unary.mpr (unary_of_vertical v)

end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Charbonnel.Cell14
end

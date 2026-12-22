module
public import CoupledOracle14
@[expose] public section
noncomputable section
open Set
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block
open EAC.ResultI.Count.HP.Uniform.SurfaceSigns
/-- Two active real variables per nonlinear block; the block may combine the
old variables in unrelated polynomial arguments, and feed different nonlinear
residuals into its nested subqueries. Quantifier-free/alternating calls need
not have uniform truth type across external parameters. -/
inductive TwoLive (S:Type) : (S×ℝ→Prop)→Prop
  | atomic {P:S×ℝ→Prop} : BoundaryFinite P→TwoLive S P
  | boolean {J:Type} [Fintype J] {P:J→S×ℝ→Prop} (Q:(J→Prop)→Prop) (old:∀j,TwoLive S (P j)) :
      TwoLive S (fun z=>Q (fun j=>P j z))
  | existsBlock {I J H:Type} [Fintype I] [Fintype J] [Fintype H] {R:H→S×ℝ→Prop}
      (q:S→I→ℝ) (e:J→Bool) (a b:J→ParamPoly I 2) (f:H→Bool) (c g:H→ParamPoly I 2)
      (Q:S→(J→Fin 3)→(H→Prop)→Prop) (old:∀i,TwoLive S (R i)) :
      TwoLive S (fun z=>∃t:ℝ,Q z.1 (Signs (planar e a b (q z.1)) (z.2,t)) (fun i=>R i (z.1,planar f c g (q z.1) i (z.2,t))))
theorem TwoLive.boundary {S:Type} {P:S×ℝ→Prop} (h:TwoLive S P) : BoundaryFinite P := by
  induction h with
  | atomic h=>exact h
  | boolean q h ih=>exact finite_boolean_boundaries ih q
  | existsBlock q e a b f c g Q h ih=>exact coupled_oracle ih q e a b f c g Q
theorem TwoLive.not {S:Type} {P:S×ℝ→Prop} (h:TwoLive S P) : TwoLive S (fun z=>¬P z) :=
  TwoLive.boolean (J:=Unit) (P:=fun _=>P) (fun v=>¬v ()) (fun _=>h)
theorem TwoLive.forallBlock {S I J H:Type} [Fintype I] [Fintype J] [Fintype H] {R:H→S×ℝ→Prop}
    (q:S→I→ℝ) (e:J→Bool) (a b:J→ParamPoly I 2) (f:H→Bool) (c g:H→ParamPoly I 2)
    (Q:S→(J→Fin 3)→(H→Prop)→Prop) (old:∀i,TwoLive S (R i)) :
    TwoLive S (fun z=>∀t:ℝ,Q z.1 (Signs (planar e a b (q z.1)) (z.2,t)) (fun i=>R i (z.1,planar f c g (q z.1) i (z.2,t)))) := by
  classical
  simpa only [not_exists,not_not] using (TwoLive.existsBlock q e a b f c g (fun x s r=>¬Q x s r) old).not
end EAC.ResultI.Count.HP.Local.Real14.Pfaff.Block

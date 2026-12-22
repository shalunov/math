module
public import StrictBuiltBanks15
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP Count.HP.Uniform Count.HP.Geo
variable {n:ℕ} {J α:Type} {U:Set (α→ℂ)} {b:Bool}
theorem cell_form (P:Tropical.Cell (Space n)) {v:α→Space n} (hv:V b U v):Form b U (fun a=>v a∈P.carrier):=by
  classical
  obtain ⟨m,A,bias,test⟩:=cell_constraints P
  refine (Form.all (fun a i=> A i (v a)≤bias i) (fun j=>tle ?_ (c (bias j)))).congr fun a=>(test _).symm
  simp_rw [←eval_weights]
  simpa only [T,Complex.ofReal_sum,Complex.ofReal_mul] using
    (Expr.sum Finset.univ (fun a l=>(weights (A j) l:ℂ)*(v a l:ℂ)) (fun l=>(Expr.const _).mul (hv l)))
theorem stable_finite [Fintype J] (P:J→ℝ→Prop) (pf:∀i,unaryTest (P i))
    (any:∀ᶠt in atTop,∃j,P j t):∃i,∀ᶠt in atTop,P i t:=by
  by_contra bad
  have neg:∀ᶠ t in atTop,∀j,¬P j t:=eventually_all.mpr fun j=>(tail_decision (P:=P j) (pf j)).resolve_left (fun h=>bad ⟨j,h⟩)
  obtain ⟨t,⟨j,hit⟩,no⟩:=(any.and neg).exists
  exact no j hit
/-- A single fixed actual closed retained cell works on a full tail, including
when the corrected path lies on a shared boundary at every parameter. -/
theorem stable_cell [Fintype J] (P:J→Tropical.Cell (Space n)) (Good:J→Prop)
    (G:ℝ→Space n) (cg:unaryCurve G) (rho:ℝ→Space n) (code:rho=ᶠ[atTop]G)
    (hit:∀ᶠt:ℝ in atTop,∃y,(∃j,Good j ∧ y∈(P j).carrier) ∧Real.log t • y=rho t):
    ∃i,Good i ∧∀ᶠt in atTop,(Real.log t)⁻¹ • rho t∈(P i).carrier:=by
  classical
  let TestAt (j:J) (t:ℝ):=Good j ∧(Real.log t)⁻¹ • G t∈(P j).carrier
  have hf (j):unaryTest (TestAt j):=by
    intro α U x t hx ht
    by_cases good:Good j
    · apply (Ruled.plug_curve (f:=fun _:Fin 0→ℝ=>G) cg hx ht (fun a v=>(Real.log (t a))⁻¹ • v∈(P j).carrier) ?_).congr
      · intro a;exact ⟨fun h=>⟨good,h⟩,fun h=>h.2⟩
      · apply cell_form;intro l
        simpa only [Pi.smul_apply,smul_eq_mul,one_div] using ttimes (Uniform.div (c 1) (tlog (old ht n))) (freshV true U n l)
    · exact (Form.eq (Expr.const 0) (Expr.const 0)).neg.congr fun a=>by simp [TestAt,good]
  have any:∀ᶠ t in atTop,∃j,TestAt j t:=by
    filter_upwards [hit,code,eventually_gt_atTop (1:ℝ)] with t hh e pos
    obtain ⟨y,⟨j,good,mem⟩,ey⟩:=hh
    exact ⟨j,good,by rw [←e,←ey,inv_smul_smul₀ (Real.log_pos pos).ne'];exact mem⟩
  obtain ⟨j,all⟩:=stable_finite TestAt hf any
  exact ⟨j,all.exists.choose_spec.1,(all.and code).mono fun t h=>h.2.symm ▸ h.1.2⟩
end EAC.ResultI.Phase15
end

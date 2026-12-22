module
public import AlgebraicProjection14
public import NestedFlow14
@[expose] public section
noncomputable section
open Set Filter Topology
namespace EAC.ResultI.Count.HP.Local.Real14.Pfaff
open Path.RealSigns
variable {S : Type}
def FlowRep (f : S×ℝ→ℝ) :=
  ∃ (n:ℕ) (c a:Fin n→ScalarCode S),∀x t,f (x,t)=flow c a x t
theorem scalar_flow (f : ScalarCode S) : FlowRep (fun z=>f.run z.1 z.2) := by
  refine ⟨1,fun _=>f,fun _=>.par (fun _=>0),?_⟩
  intro x t;simp [flow,ScalarCode.run]
theorem flow_add {f g : S×ℝ→ℝ} (hf : FlowRep f) (hg : FlowRep g) : FlowRep (fun z=>f z+g z) := by
  obtain ⟨n,c,a,h⟩ := hf;obtain ⟨m,d,b,k⟩ := hg
  refine ⟨n+m,Fin.append c d,Fin.append a b,?_⟩
  intro x t
  simp only [h,k,flow,Fin.sum_univ_add,Fin.append_left,Fin.append_right]
theorem flow_mul {f g : S×ℝ→ℝ} (hf : FlowRep f) (hg : FlowRep g) : FlowRep (fun z=>f z*g z) := by
  obtain ⟨n,c,a,h⟩ := hf;obtain ⟨m,d,b,k⟩ := hg
  let e := Fintype.equivFin (Fin n × Fin m)
  let cc := fun u:Fin n×Fin m=>(c u.1).mul (d u.2)
  let aa := fun u:Fin n×Fin m=>(a u.1).add (b u.2)
  refine ⟨_,cc ∘ e.symm,aa ∘ e.symm,?_⟩
  intro x t
  change f (x,t)*g (x,t)=_
  rw [h,k];unfold flow
  rw [←e.sum_comp (fun i=>((cc ∘ e.symm) i).run x t*Real.exp (((aa ∘ e.symm) i).run x t))]
  simp only [Function.comp_apply,e.symm_apply_apply,Fintype.sum_prod_type,cc,aa,ScalarCode.run,Real.exp_add,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _;apply Finset.sum_congr rfl;intro j _;ring
def flowRing (S : Type) : Params (S×ℝ) where
  test := FlowRep
  const a := scalar_flow (.par fun _=>a)
  add := flow_add
  mul := flow_mul
theorem flow_control (S : Type) : ControlledRing (flowRing S) := by
  rintro f ⟨n,c,a,h⟩
  obtain ⟨K,H⟩ := flow_uniform n c a
  refine ⟨fun x=>?_,K,fun x=>?_⟩
  · simp_rw [h];exact continuousOn_univ.mp (flow_analytic c a x).continuousOn
  simp_rw [h];exact H x
/-- Arbitrary real/complex polynomial quantifiers, including unbounded
alternations, together with mixed exponential–arctangent terms in the
external scalar coordinate and arbitrary parameter-only coefficients. -/
theorem flow_formula {P : S×ℝ→Prop} {U : Set (S×ℝ→ℂ)}
    (hU : Path.RealSigns.Inputs U (flowRing S) id) (h : Form false U P) :
    BoundaryFinite P ∧ ∃K,∀x,interior {t|P (x,t)}=∅ → Size (fun t=>P (x,t)) K := by
  have H := algebraic_projection (flow_control S) hU h
  exact ⟨H,boundary_size H⟩
end EAC.ResultI.Count.HP.Local.Real14.Pfaff

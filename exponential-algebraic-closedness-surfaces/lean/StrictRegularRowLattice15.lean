module
public import StrictWeightedContactFreeze15
public import WeightedPoleChange15
@[expose] public section
noncomputable section
open Set Filter Topology Matrix Module
open scoped Classical
namespace EAC.ResultI.StrictCone.Freeze15.Rows
variable {d n:ℕ}
def punched (x:Vec (d+1)) : Filter (Vec (d+1)):=𝓝[{z|z 0≠0}] x
abbrev G (x:Vec (d+1)):=Germ (punched x) ℂ
def hol (x:Vec (d+1)):Submodule ℚ (G x) where
  carrier:={a|∃f:Vec (d+1)→ℂ,AnalyticAt ℂ f x ∧ (Germ.coeRingHom (punched x)) f=a}
  zero_mem':=⟨_,analyticAt_const,rfl⟩
  add_mem':=by rintro _ _ ⟨f,af,rfl⟩ ⟨g,ag,rfl⟩;exact ⟨_,af.add ag,rfl⟩
  smul_mem':=by rintro c _ ⟨f,af,rfl⟩;exact ⟨fun z=>(c:ℂ)*f z,analyticAt_const.fun_mul af,by
    change Germ.ofFun (fun z=>(c:ℂ)*f z)=c • (f:G x)
    rw [←Germ.coe_smul];congr 1;funext i;change _=c • f i;simp [Algebra.smul_def]⟩

def rowFun (X:Vec (d+1)→Vec n):Row n→ₗ[ℤ](Vec (d+1)→ℂ):=
  ∑i,(LinearMap.proj (R:=ℤ) (φ:=fun _:Fin n=>ℤ) i).smulRight (fun z=>X z i)
theorem rowFun_eq (X:Vec (d+1)→Vec n) (r:Row n):rowFun X r=(fun z=>lin r (X z)):=by
  funext z;simp [rowFun,LinearMap.sum_apply,Finset.sum_apply,lin,zsmul_eq_mul]

def test (X:Vec (d+1)→Vec n) (x:Vec (d+1)):Row n→ₗ[ℤ]((G x) ⧸ hol x):=
  ((hol x).mkQ.restrictScalars ℤ).comp (((Germ.coeRingHom (punched x):_→+*G x).toAddMonoidHom.toIntLinearMap).comp (rowFun X))

def RegularRow (X:Vec (d+1)→Vec n) (x:Vec (d+1)) (r:Row n):Prop:=
  ∃f:Vec (d+1)→ℂ,AnalyticAt ℂ f x ∧ ∀ᶠ z in 𝓝 x,z 0≠0→f z=lin r (X z)
theorem test_zero (X:Vec (d+1)→Vec n) (x:Vec (d+1)) (r:Row n):test X x r=0 ↔ RegularRow X x r:=by
  change (Submodule.Quotient.mk ((Germ.coeRingHom _) (rowFun X r)):G x ⧸ hol x)=0 ↔ _
  rw [Submodule.Quotient.mk_eq_zero,rowFun_eq]
  change (∃f:Vec (d+1)→ℂ,AnalyticAt ℂ f x ∧ (f:Germ (punched x) ℂ)=((fun z=>lin r (X z)):Vec (d+1)→ℂ)) ↔ _
  simp only [Germ.coe_eq,EventuallyEq,punched,eventually_nhdsWithin_iff,mem_setOf_eq,RegularRow]

/-- Paired unimodular change adapted to exactly ALL holomorphically
regular integral rows at the common center of the physical sheet.
All other combinations have a nonzero class in the rational space
of punctured germs modulo jointly holomorphic extensions. -/
theorem adapted (X:Vec (d+1)→Vec n) (x:Vec (d+1)):
    ∃U D:Rows n n,∃I:Set (Fin n),U*D=1 ∧ D*U=1 ∧
       ∀r:Row n,RegularRow X x (r ᵥ* U) ↔ ∀j∉I,r j=0:=by
  letI : IsTorsionFree ℤ ((G x) ⧸ hol x):=IsTorsionFree.of_smul_eq_zero (fun a b e=>by
    rw [←Int.cast_smul_eq_zsmul ℚ] at e;rcases smul_eq_zero.mp e with z|z
    · left;exact_mod_cast z
    · exact Or.inr z)
  obtain ⟨B,I,bi⟩:=Weighted15.integer_adapted_basis (test X x)
  obtain ⟨D,ud,du⟩:=Weighted15.row_basis_matrix B
  refine ⟨Weighted15.basisRows B,D,I,ud,du,fun r=>?_⟩
  rw [←test_zero,bi];simp only [Weighted15.basis_row_coeff]
end EAC.ResultI.StrictCone.Freeze15.Rows
end

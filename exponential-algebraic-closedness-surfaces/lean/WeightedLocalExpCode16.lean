module
public import StrictPhysicalCode15
public import WeightedFiltrationChoice16
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
@[expose] public section
noncomputable section
open Set AddMonoidAlgebra Finset
open scoped Classical
namespace EAC.ResultI.Weighted15.Wronskian16
variable {ι J K:Type} [Fintype ι] [Fintype J] [DecidableEq ι] [DecidableEq J] [Field K] {b:ℕ}

open EAC Count Count.HP Phase15
variable {X:Type}{U:Set (X→ℂ)}{p m n:ℕ}
theorem chart_formula {A:Set (Vec m×Vec n)}(ac:ComplexCode A)(z:X→Vec m)(v:X→Vec n)
    (zc:∀i,Expr true U (fun x=>z x i))(vc:∀i,Expr true U (fun x=>v x i)):
    Form true U fun x=>(z x,v x)∈A:=by
  let V:Set (X→ℂ):=Set.range (fun i x=>z x i)∪Set.range (fun i x=>v x i)
  have h:Form false V (fun x=>(z x,v x)∈A):=ac (fun i=>Expr.var (Or.inl ⟨i,rfl⟩)) (fun i=>Expr.var (Or.inr ⟨i,rfl⟩))
  apply h.subst_input (by simp) id;intro f hf
  rcases hf with ⟨i,rfl⟩|⟨i,rfl⟩
  · exact zc i
  · exact vc i

/-- A single log chart encodes *any fixed* bound on the imaginary increment
by taking a fixed positive power. The unbounded central exponential is just a parameter. -/
def expSlot (N:ℕ)(d a y:ℂ):Prop:=∃v:ℂ,v≠0 ∧ Complex.log v=d/N ∧ y=a*v^N
theorem expSlot_iff {N:ℕ}(np:0<N)(d a y:ℂ)
    (lo: -Real.pi<(d/(N:ℂ)).im)(hi:(d/(N:ℂ)).im≤Real.pi):
    expSlot N d a y ↔ y=a*Complex.exp d:=by
  have nz:(N:ℂ)≠0:=by exact_mod_cast np.ne'
  have e:Complex.exp (d/(N:ℂ))^N=Complex.exp d:=by rw [←Complex.exp_nat_mul];congr 1;field_simp
  constructor
  · rintro ⟨v,vn,vl,rfl⟩
    have hh:v=Complex.exp (d/N):=vl ▸ (Complex.exp_log vn).symm
    rw [hh,e]
  · rintro rfl;exact ⟨_,Complex.exp_ne_zero _,Complex.log_exp lo hi,congrArg (a*·) e.symm⟩
theorem expSlot_form (N:ℕ){d a y:X→ℂ}(df:Expr true U d)(af:Expr true U a)(yf:Expr true U y):
    Form true U (fun x=>expSlot N (d x) (a x) (y x)):=by
  have iso:Form true U (fun x=>∃u:Vec 1,u 0≠0 ∧ Complex.log (u 0)=d x/N ∧ y x=a x*(u 0)^N):=by
    apply complex_ex
    let e:Expr true (extra U 1) (fun t=>t.2.1 0):=.var (Or.inr ⟨.inl 0,rfl⟩)
    exact ((Form.eq e (.const 0)).neg).conj ((Form.eq (.log rfl e) ((ec_old df _).div (.const _))).conj
      (Form.eq (ec_old yf _) ((ec_old af _).mul (expr_pow e N))))
  exact iso.congr (fun x=>⟨fun ⟨u,h⟩=>⟨u 0,h⟩,fun ⟨u,h⟩=>⟨fun _=>u,h⟩⟩)
end EAC.ResultI.Weighted15.Wronskian16
end

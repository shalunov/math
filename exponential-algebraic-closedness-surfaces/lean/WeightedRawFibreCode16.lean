module
public import WeightedIsolatedOrders16
public import WeightedLocalExpCode16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Count.HP.Local EAC.ResultI.Phase15
open EAC.ResultI.Weighted15.Wronskian16
namespace Raw16
variable {p m n b k N:ℕ}
abbrev Vars (p m n b:ℕ):=Fin p ⊕ Fin m ⊕ Fin n ⊕ Fin b
def env (q:Vec p)(z:Vec m)(h:Vec n)(y:Vec b):Vars p m n b→ℂ:=Sum.elim q (Sum.elim z (Sum.elim h y))
def shift (H:Fin b→Fin n→ℤ)(c:Fin b→Fin p)(q:Vec p)(h:Vec n)(i:Fin b):ℂ:=
  (∑j,(H i j:ℂ)*h j)-q (c i)
def raw (A:Set (Vec m×Vec n))(N:ℕ)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)
    (P:Fin k→MvPolynomial (Vars p m n b) ℂ)(q:CR p)(v:CR m):Prop:=
  ∃h:Vec n,∃y:Vec b,(decode v,h)∈A ∧ (∀i,expSlot N (shift H c (decode q) h i) (decode q (a i)) (y i)) ∧
  ∀j,MvPolynomial.eval (env (decode q) (decode v) h y) (P j)=0
theorem raw_coded (A:Set (Vec m×Vec n))(ac:ComplexCode A)(N:ℕ)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)
    (P:Fin k→MvPolynomial (Vars p m n b) ℂ):codedFibres (raw A N H c a P):=by
  intro X U q v qc vc
  apply complex_ex (P:=fun x h=>∃y:Vec b,(decode (v x),h)∈A ∧ (∀i,expSlot N (shift H c (decode (q x)) h i) (decode (q x) (a i)) (y i)) ∧
    ∀j,MvPolynomial.eval (env (decode (q x)) (decode (v x)) h y) (P j)=0)
  apply complex_ex (P:=fun (x:X×Point n) (y:Vec b)=>(decode (v x.1),x.2.1)∈A ∧ (∀i,expSlot N (shift H c (decode (q x.1)) x.2.1 i) (decode (q x.1) (a i)) (y i)) ∧
    ∀j,MvPolynomial.eval (env (decode (q x.1)) (decode (v x.1)) x.2.1 y) (P j)=0)
  let V:=extra (extra U n) b
  have hQ (i:Fin p):Expr true V (fun x=>decode (q x.1.1) i):=ec_old (ec_old (code_form qc i) n) b
  have hZ (i:Fin m):Expr true V (fun x=>decode (v x.1.1) i):=ec_old (ec_old (code_form vc i) n) b
  have hH (i:Fin n):Expr true V (fun x=>x.1.2.1 i):=ec_old (show Expr true (extra U n) (fun t=>t.2.1 i) from Expr.var (Or.inr ⟨.inl i,rfl⟩)) b
  have hY (i:Fin b):Expr true V (fun x=>x.2.1 i):=Expr.var (Or.inr ⟨.inl i,rfl⟩)
  apply (chart_formula ac _ _ hZ hH).conj
  apply Form.conj
  · apply Form.all _;intro i;apply expSlot_form _ _ (hQ _) (hY i)
    have sum:=Expr.sum Finset.univ _ (fun j=>(Expr.const (H i j:ℂ)).mul (hH j))
    simpa only [shift,neg_one_mul,sub_eq_add_neg] using sum.add ((Expr.const (-1)).mul (hQ (c i)))
  · apply Form.all _;intro j;apply Form.eq _ (.const 0)
    apply Expr.poly (poly_eval (P j))
    rintro (i|i|i|i)
    · exact hQ i
    · exact hZ i
    · exact hH i
    · exact hY i
end Raw16
end EACJensen16
end

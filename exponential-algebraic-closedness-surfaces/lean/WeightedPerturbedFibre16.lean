module
public import WeightedActualRawFibre16
@[expose] public section
noncomputable section
open Filter MeromorphicAt MeasureTheory MeromorphicOn Metric Real Set Topology
open scoped Classical
namespace EACJensen16
variable {c:ℂ} {f:ℂ→ℂ} {r R:ℝ}

open EAC EAC.ResultI EAC.ResultI.Count EAC.ResultI.Count.HP EAC.ResultI.Count.HP.Local EAC.ResultI.Phase15
open EAC.ResultI.Weighted15.Wronskian16 MvPolynomial
namespace Raw16
variable {p m n b k N:ℕ}
def upVar : Vars p m n b→Vars (p+1) m n b:=Sum.map Fin.succ id
def cutBundle (F:Fin k→MvPolynomial (Vars p m n b) ℂ)(G:MvPolynomial (Vars p m n b) ℂ):
    Fin (k+1)→MvPolynomial (Vars (p+1) m n b) ℂ:=
  Fin.cons (rename upVar G-X (Sum.inl 0)) (fun i=>rename upVar (F i))
def value (f:Vec m→Vec n)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)(q:Vec p)(v:Vec m)
    (G:MvPolynomial (Vars p m n b) ℂ):ℂ:=
  eval (env q v (f v) (fun i=>q (a i)*Complex.exp (shift H c q (f v) i))) G
theorem perturbed (f:Vec m→Vec n)(v:Vec m)(H:Fin b→Fin n→ℤ)(c a:Fin b→Fin p)
    (F:Fin k→MvPolynomial (Vars p m n b) ℂ)(G:MvPolynomial (Vars p m n b) ℂ)(q:Vec p)(s:ℂ):
    physical f H (Fin.succ∘c) (Fin.succ∘a) (cutBundle F G) (Fin.cons s q) v ↔
      (∀i,value f H c a q v (F i)=0) ∧ value f H c a q v G=s:=by
  let y:=fun i=>q (a i)*Complex.exp (shift H c q (f v) i)
  have sh (i):shift H (Fin.succ∘c) (Fin.cons s q) (f v) i=shift H c q (f v) i:=by simp [shift]
  have ee:env (Fin.cons s q) v (f v) y ∘ upVar=env q v (f v) y:=by
    funext u;rcases u with i|i <;> simp [upVar,env]
  have read (T:MvPolynomial (Vars p m n b) ℂ):eval (env (Fin.cons s q) v (f v) y) (rename upVar T)=value f H c a q v T:=by rw [eval_rename,ee];rfl
  unfold physical
  simp only [Function.comp_apply,Fin.cons_succ,sh]
  change (∀i,eval (env (Fin.cons s q) v (f v) y) (cutBundle F G i)=0)↔_
  simp only [Fin.forall_fin_succ,cutBundle,Fin.cons_zero,Fin.cons_succ,eval_sub,eval_X,read,sub_eq_zero]
  change (value f H c a q v G=s ∧ ∀i,value f H c a q v (F i)=0)↔_
  exact and_comm
theorem encoded_decode (x:CR m):encode (decode x)=x:=by
  funext i;cases i using Fin.addCases with
  | left j=>simp [encode,Phase15.decode]
  | right j=>rw [show encode (Phase15.decode x) (Fin.natAdd m j)=(Phase15.decode x j).im from Fin.append_right ..];simp [Phase15.decode]
theorem encode_cont:Continuous (encode (m:=m)):=by
  apply continuous_pi;intro i;cases i using Fin.addCases with
  | left j=>simp only [encode,Fin.append_left];fun_prop
  | right j=>simp only [encode,Fin.append_right];fun_prop
end Raw16
end EACJensen16
end

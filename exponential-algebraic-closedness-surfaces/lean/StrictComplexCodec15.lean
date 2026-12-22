module
public import StrictEncodedSheets15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Polynomial
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count Count.HP Count.HP.Geo Count.HP.Uniform Count.HP.Uniform.SurfaceCount StrictCone Normal14
variable {d n m:ℕ} {α:Type} {U:Set (α→ℂ)} {b:Bool}
abbrev CR (m:ℕ):=Space (m+m)
def decode (u:CR m) (i:Fin m):ℂ:=u (Fin.castAdd m i)+(u (Fin.natAdd m i):ℂ)*Complex.I
def encode (z:Vec m):CR m:=Fin.append (fun i=>(z i).re) (fun i=>(z i).im)
@[simp] theorem decoded (z:Vec m):decode (encode z)=z:=by
  funext i;simp only [decode,encode,Fin.append_left,Fin.append_right,Complex.re_add_im]
theorem code_cont : Continuous (decode (m:=m)):=by apply continuous_pi;intro i;unfold decode;fun_prop
theorem code_form {u:α→CR m} (hu:V b U u) (i:Fin m):Expr b U (fun a=>decode (u a) i):=
  (hu (Fin.castAdd _ i)).add ((hu (Fin.natAdd _ i)).mul (.const Complex.I))
theorem im_form {f:α→ℂ} (h:Expr b U f):Expr b U (fun a=>(Complex.im (f a):ℂ)):=by
  simpa [Complex.mul_re] using (h.mul (.const (-Complex.I))).re
theorem encode_form {f:α→Vec m} (hf:∀i,Expr b U (fun a=>f a i)):
    V b U (fun a=>encode (f a)):=by
  intro i;cases i using Fin.addCases with
  | left i=>simpa only [encode,Fin.append_left] using (hf i).re
  | right i=>simpa only [encode,Fin.append_right] using im_form (hf i)
theorem height_form (P:Polynomial (BP d)) {z:α→Vec d} {v:α→ℂ} (hz:∀j,Expr b U (fun t=>z t j))
    (hv:Expr b U v):Expr b U (fun t=>height P (z t,v t)):=by
  let Q:BP (d+1):=(MvPolynomial.finSuccEquiv ℂ d).symm P
  have eq (a:α):height P (z a,v a)=MvPolynomial.eval (Fin.cons (v a) (z a)) Q:=by
    rw [←split_height,show MvPolynomial.finSuccEquiv ℂ d Q=P from (MvPolynomial.finSuccEquiv ℂ d).apply_symm_apply P]
  simp_rw [eq]
  apply Expr.poly (poly_eval Q)
  intro j;cases j using Fin.cases with
  | zero=>exact hv
  | succ i=>exact hz i
theorem norm_decode (u:CR m) (box:inBox u) (j:Fin m):‖decode u j‖≤2:=by
  unfold decode
  calc _ ≤ _ := norm_add_le _ _
       _ ≤ 2 := by simp only [norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs]; linarith [box (j.castAdd m),box (Fin.natAdd m j)]
end EAC.ResultI.Phase15
end

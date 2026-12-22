module
public import StrictPrincipalRows15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.Freeze15
variable {d n K:ℕ}
def shifted (t:ℂ) (b:Fin K→ℂ) (r:ℂ) (k:Fin K):ℂ:=
  (∑j:Fin K,if k≤j then t^(j.val-k.val)*b j else 0)+t^(K-k.val)*r
theorem shift_factor (t:ℂ) (b:Fin K→ℂ) (r:ℂ) (k:Fin K) (below:∀j<k,b j=0):
    t^k.val*shifted t b r k=(∑j,t^j.val*b j)+t^K*r:=by
  unfold shifted;rw [mul_add,Finset.mul_sum,←mul_assoc,←pow_add,Nat.add_sub_of_le k.isLt.le]
  congr 1;apply Finset.sum_congr rfl;intro j _
  split_ifs with H
  · rw [←mul_assoc,←pow_add,Nat.add_sub_of_le H]
  · simp [below j (lt_of_not_ge H)]
theorem shift_zero (b:Fin K→ℂ) (r:ℂ) (k:Fin K):shifted 0 b r k=b k:=by
  unfold shifted;rw [zero_pow (by omega :K-k.val≠0),zero_mul,add_zero,Finset.sum_eq_single k]
  · simp
  · intro j _ jk;split_ifs with h
    · rw [zero_pow (by have p:k<j:=lt_of_le_of_ne h (Ne.symm jk);omega :j.val-k.val≠0),zero_mul]
    · rfl
  · simp

theorem local_row_unit {F:Vec (d+1)→Vec n} {v w:Vec d} (P:PrincipalRows F v K)
    (q:Row n) (k:Fin K)
    (an:∀j,AnalyticAt ℂ (rowFun q (P.cf j)) w) (ar:AnalyticAt ℂ (rowFun q P.rem) (boundaryInclusion d w))
    (eqn:∀ᶠ z in 𝓝 (boundaryInclusion d w),z 0≠0→z 0^K*lin q (F z)=(∑j,z 0^j.val*rowFun q (P.cf j) (tailMap d z))+z 0^K*rowFun q P.rem z)
    (below:∀j<k,rowFun q (P.cf j)=ᶠ[𝓝 w] fun _=>0)
    (peak:rowFun q (P.cf k) w≠0):
    ∃u,OrderUnit (fun z=>lin q (F z)) (boundaryInclusion d w) (-((K-k.val:ℕ):ℤ)) u:=by
  let x:=boundaryInclusion d w
  let u (z:Vec (d+1)):=shifted (z 0) (fun j=>rowFun q (P.cf j) (tailMap d z)) (rowFun q P.rem z) k
  have za:AnalyticAt ℂ (fun z:Vec (d+1)=>z 0) x:=(ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (d+1)=>ℂ) 0).analyticAt _
  have ua:AnalyticAt ℂ u x:=by
    unfold u shifted
    apply AnalyticAt.fun_add _ ((za.fun_pow _).fun_mul ar)
    apply Finset.analyticAt_fun_sum;intro j _
    split_ifs
    · have aj:AnalyticAt ℂ (rowFun q (P.cf j) ∘ tailMap d) x:= (an j).comp (g:=rowFun q (P.cf j)) (f:=tailMap d) ((tailMap d).analyticAt _)
      exact (za.fun_pow _).fun_mul aj
    · exact analyticAt_const
  have front:u x=rowFun q (P.cf k) w:=by
    dsimp only [u,x];rw [boundaryInclusion_head,shift_zero];rfl
  refine ⟨u,ua,front.trans_ne peak,?_⟩
  have lower:∀ᶠ y in 𝓝 w,∀j:Fin K,j<k → rowFun q (P.cf j) y=0:=by
    apply eventually_all.mpr;intro j
    by_cases h:j<k
    · exact (below j h).mono (fun y hy _=>hy)
    · exact .of_forall (fun _ hk=>False.elim (h hk))
  have T:Tendsto (tailMap d) (𝓝 x) (𝓝 w):=(tailMap d).continuous.continuousAt.tendsto
  filter_upwards [T.eventually lower,eqn] with z low eq nz
  have ident: z 0 ^ k.val * u z=z 0^K*lin q (F z):=(shift_factor (z 0) _ _ k low).trans (eq nz).symm
  have fac:z 0^K=z 0^k.val*z 0^(K-k.val):=by rw [←pow_add,Nat.add_sub_of_le k.isLt.le]
  rw [fac,mul_assoc] at ident
  have eq:=mul_left_cancel₀ (pow_ne_zero _ nz) ident
  rw [zpow_neg,zpow_natCast,eq,inv_mul_cancel_left₀ (pow_ne_zero _ nz)]
end EAC.ResultI.Phase15
end

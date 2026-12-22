module
public import StrictReturnedGraph15
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.Freeze15 Return14
variable {n m:ℕ} {V:Set (Point n)}
def fastSheet (w:WeightedContact V) (A:Rows m n) (v:ℂ×Vec 2):Vec m:=
  addMap (A*w.H) (fun i=>v.1^(w.b-scaleWeights w i)*w.s v i)

theorem fast_hol (w:WeightedContact V) (A:Rows m n) (y:Vec 2) (hy:y∈w.O):
    AnalyticAt ℂ (fastSheet w A) (0,y):=by
  have t:AnalyticAt ℂ (fun v:ℂ×Vec 2=>v.1) ((0:ℂ),y):=analyticAt_fst
  apply AnalyticAt.pi;intro i
  unfold fastSheet addMap lin
  apply Finset.analyticAt_fun_sum;intro j _
  exact analyticAt_const.fun_mul ((t.fun_pow _).fun_mul (((ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin n=>ℂ) j).analyticAt _).comp (w.hol y hy)))

theorem fast_eq (w:WeightedContact V) (A:Rows m n) (t:ℂ) (nt:t≠0) (y:Vec 2):
    addMap A (restored w t y)=(t^w.b)⁻¹ • fastSheet w A (t,y):=by
  unfold restored fastSheet;rw [←add_comp]
  funext i
  simp only [addMap,lin,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _
  have le:scaleWeights w j≤w.b:=by unfold scaleWeights;split <;> first|exact w.gap.le|rfl
  have fac:t^w.b=t^(w.b-scaleWeights w j)*t^(scaleWeights w j):=by rw [←pow_add,Nat.sub_add_cancel le]
  rw [fac];field_simp

/-- Uniform graph return for EVERY integral projection of the original actual weighted
physical sheet, on compact complex parameter windows of its top pole scale. No extra
scaled derivative, continuity of J, analytic continuation or finite pole premises. -/
theorem weighted_graph_return (w:WeightedContact V) (A:Rows m n) (y:Vec 2) (hy:y∈w.O)
    (t:ℕ→ℂ) (b:ℕ→Vec 2) (ts:Tendsto t atTop (𝓝 0)) (nz:∀ᶠ j in atTop,t j≠0) (bs:Tendsto b atTop (𝓝 y))
    (θ:Tor m) (ph:Tendsto (fun j=>angle (fun i=>(addMap A (restored w (t j) (b j)) i).im)) atTop (𝓝 θ))
    (K:Set (Vec 2)) (cp:IsCompact K):
    TendstoUniformlyOn (fun j z=>expo (addMap A (restored w (t j) (b j+t j^w.b • z))-realTranslation (addMap A (restored w (t j) (b j)))))
      (fun z i=>scale θ i*Complex.exp (baseJac (fastSheet w A) (0,y) z i)) atTop K:=by
  have es:Tendsto (fun j=>t j^w.b) atTop (𝓝 0):=by simpa only [zero_pow (by have:=w.pos;have:=w.gap;omega :w.b≠0)] using ts.pow w.b
  exact scaled_graph_return (fastSheet w A) y (fast_hol w A y hy) t (fun j=>t j^w.b) b ts es (nz.mono (fun j hj=>pow_ne_zero _ hj)) bs
    (fun v=>addMap A (restored w v.1 v.2)) (.of_forall (fun v j eq ne=>by rcases v with ⟨s,y⟩;dsimp only at eq ⊢;subst s;exact fast_eq w A (t j) (by intro bad;exact ne (by rw [bad,zero_pow (by have:=w.pos;have:=w.gap;omega :w.b≠0)])) _))
    θ ph K cp
end EAC.ResultI.Phase15
end

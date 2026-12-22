module
public import StrictCountableImaginary15
@[expose] public section
noncomputable section
open Set Filter Topology Metric
namespace EAC.ResultI.Phase15
open StrictCone StrictCone.Freeze15
variable {d n:ℕ}
def tailMap (d:ℕ):Vec (d+1)→L[ℂ]Vec d:=ContinuousLinearMap.pi (fun i=>ContinuousLinearMap.proj i.succ)
theorem clip_eq {z:Vec (d+1)} (z0:z 0=0):boundaryInclusion d (tailMap d z)=z:=by
  ext i;cases i using Fin.cases with
  | zero=>simpa using z0.symm
  | succ j=>rfl

theorem split_axis (v:Vec d) (f:Vec (d+1)→ℂ) (an:AnalyticAt ℂ f (boundaryInclusion d v)):
    ∃g:Vec (d+1)→ℂ,AnalyticAt ℂ g (boundaryInclusion d v) ∧
      ∀ᶠ z in 𝓝 (boundaryInclusion d v), f z=f (boundaryInclusion d (tailMap d z))+z 0*g z := by
  let b:=boundaryInclusion d
  let t:=tailMap d
  let g:=fun z=>f z-f (b (t z))
  have aa:AnalyticAt ℂ f ((b.comp t) (b v)):=an
  have H:AnalyticAt ℂ g (b v):=an.fun_sub (aa.comp ((b.comp t).analyticAt _))
  obtain ⟨u,a,e⟩:=Atlas15.divide_axis_at g (b v) 0 H (by simp [b]) (.of_forall fun z z0=>by simp [g,b,t,clip_eq z0])
  refine ⟨u,a,e.mono (fun z hz=>?_ )⟩
  change f z-f _=_ at hz
  dsimp [b,t] at hz
  linear_combination hz

theorem finite_axis_expansion (K:ℕ) (v:Vec d) (f:Vec (d+1)→ℂ) (an:AnalyticAt ℂ f (boundaryInclusion d v)):
    ∃a:Fin K→Vec d→ℂ,∃u:Vec (d+1)→ℂ,(∀j,AnalyticAt ℂ (a j) v) ∧AnalyticAt ℂ u (boundaryInclusion d v) ∧
      ∀ᶠ z in 𝓝 (boundaryInclusion d v), f z=(∑j,z 0^j.val*a j (tailMap d z))+z 0^K*u z := by
  induction K generalizing f with
  | zero=>exact ⟨Fin.elim0,f,fun i=>i.elim0,an,by simp⟩
  | succ K ih=>
    obtain ⟨g,ag,sg⟩:=split_axis v f an
    obtain ⟨a,u,aa,au,eq⟩:=ih g ag
    refine ⟨Fin.cons (f ∘ boundaryInclusion d) a,u,?_,au,?_⟩
    · intro i;cases i using Fin.cases with
      | zero=>exact an.comp ((boundaryInclusion d).analyticAt _)
      | succ j=>exact aa j
    filter_upwards [sg,eq] with z ez eg
    rw [ez,eg,Fin.sum_univ_succ]
    simp only [Fin.val_zero,pow_zero,one_mul,Fin.cons_zero,Fin.cons_succ,Fin.val_succ,pow_succ,Function.comp_apply]
    simp_rw [mul_right_comm (z 0^_) (z 0) _,←Finset.sum_mul]
    ring

theorem common_numerator (v:Vec d) (F:Vec (d+1)→Vec n)
    (pole:∀i,FinitePole (fun z=>F z i) (boundaryInclusion d v)):
    ∃K:ℕ,∃A:Fin n→Vec (d+1)→ℂ,(∀i,AnalyticAt ℂ (A i) (boundaryInclusion d v)) ∧
      ∀ᶠ z in 𝓝 (boundaryInclusion d v),z 0≠0→∀i,z 0^K*F z i=A i z:=by
  choose k u au hu using pole
  let K:=∑i,k i
  have le (i:Fin n):k i≤K:=Finset.single_le_sum (f:=k) (fun _ _=>Nat.zero_le _) (Finset.mem_univ i)
  have axis:AnalyticAt ℂ (fun z:Vec (d+1)=>z 0) (boundaryInclusion d v):=(ContinuousLinearMap.proj (R:=ℂ) (φ:=fun _:Fin (d+1)=>ℂ) 0).analyticAt _
  refine ⟨K,fun i z=>z 0^(K-k i)*u i z,fun i=>(axis.fun_pow _).fun_mul (au i),?_⟩
  filter_upwards [eventually_all.mpr hu] with z hz nz i
  rw [←hz i nz,←mul_assoc,←pow_add,Nat.sub_add_cancel (le i)]
end EAC.ResultI.Phase15
end

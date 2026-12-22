module
public import StrictSimultaneousPhase15
@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics Matrix
open scoped Asymptotics
namespace EAC.ResultI.Phase15
variable {n N a:ℕ}
def residualRows (n a:ℕ):Rows (n+a+1) n:=Fin.cons 0 (Fin.append (fun j:Fin n=>Pi.single j 1) 0)
def blockRes (q:Row (n+a+1)):Row n:=fun i=>q (i.castAdd a).succ
def blockAct (q:Row (n+a+1)):Row a:=fun i=>q (Fin.natAdd n i).succ
def pulse (p:Vec n) (g:Vec a):Vec (n+a+1):=Fin.cons 0 (Fin.append (fun i=>-((p i).re:ℂ)) (fun i=>-g i))
def apex (r:Fin a→ℝ):Fin (n+a+1)→ℝ:=Fin.cons 0 (Fin.append 0 r)
theorem vec_res (q:Row (n+a+1)):vecMul q (residualRows n a)=blockRes q:=by
  funext i
  simp [residualRows,blockRes,vecMul,dotProduct,Fin.sum_univ_succ,Fin.sum_univ_add,Pi.single_apply,mul_ite]
theorem apex_eval (q:Row (n+a+1)) (r:Fin a→ℝ):scalarPhase q (apex (n:=n) r)=scalarPhase (blockAct q) r:=by
  simp [scalarPhase,apex,blockAct,Fin.sum_univ_succ,Fin.sum_univ_add]

theorem pulse_re (q:Row (n+a+1)) (p:Vec n) (g:Vec a) (zero:blockAct q=0):
    (lin q (pulse p g)).re= -(lin (vecMul q (residualRows n a)) p).re:=by
  have z (i:Fin a):q (Fin.natAdd n i).succ=0:=congrFun zero i
  simp [lin,pulse,vec_res,blockRes,Fin.sum_univ_succ,Fin.sum_univ_add,z,Complex.mul_re,Finset.sum_neg_distrib]

theorem slow_kills_lead (Y:ℝ→Vec N) {q:Row N} (small:q∈slowRows Y) (j:ℕ) (r:Fin N→ℝ)
    (leading:∀i,Tendsto (fun t:ℝ=>(Y t i).re/t^(j+1)) atTop (𝓝 (r i))):scalarPhase q r=0:=by
  change (fun t=>(lin q (Y t)).re)=O[atTop] Real.log at small
  have little:(fun t=>(lin q (Y t)).re)=o[atTop](fun t:ℝ=>t^(j+1)):=by
    simpa only [Real.rpow_natCast] using small.trans_isLittleO (isLittleO_log_rpow_atTop (by positivity :0<((j+1:ℕ):ℝ)))
  have lead:=tendsto_finsetSum Finset.univ (fun i _=>(leading i).const_mul (q i:ℝ))
  apply tendsto_nhds_unique _ little.tendsto_div_nhds_zero
  simpa only [lin,scalarPhase,Complex.re_sum,Complex.mul_re,Complex.intCast_re,Complex.intCast_im,zero_mul,sub_zero,
    Finset.sum_div,mul_div_assoc] using lead

/-- No annihilator-of-survivors premise: growth on the actual leading ray forces every
log-slow weight to kill the FULL active lattice when that ray is rationally generic. -/
theorem active_zero (Y:ℝ→Vec (n+a+1)) {q:Row (n+a+1)} (small:q∈slowRows Y) (j:ℕ) (r:Fin a→ℝ)
    (leading:∀i,Tendsto (fun t:ℝ=>(Y t i).re/t^(j+1)) atTop (𝓝 (apex (n:=n) r i)))
    (generic:∀u:Row a,scalarPhase u r=0→u=0):blockAct q=0:=by
  apply generic
  rw [←apex_eval q r]
  exact slow_kills_lead Y small j _ leading
end EAC.ResultI.Phase15
end

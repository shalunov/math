module
public import StrictSurvivorLog15
public import NativeChartInput14
@[expose] public section
noncomputable section
open Set Filter Topology Asymptotics Module
open scoped Asymptotics
namespace EAC.ResultI.Phase15
open Count.HP.Uniform
variable {n:ℕ} {I:Type}

def slowRows (F:ℝ→Vec n):Submodule ℤ (Row n) where
  carrier:={h | (fun t=>(lin h (F t)).re)=O[atTop] Real.log}
  zero_mem':=by simpa [lin] using (isBigO_zero (E':=ℝ) Real.log atTop)
  add_mem':=by
    intro h k hh hk
    have v:(fun t=>(lin (h+k) (F t)).re)=(fun t=>(lin h (F t)).re+(lin k (F t)).re):=by
      funext t;simp [lin,add_mul,Finset.sum_add_distrib]
    change IsBigO _ _ _;rw [v];exact IsBigO.add hh hk
  smul_mem':=by
    intro a h hh
    have v:(fun t=>(lin (a • h) (F t)).re)=(fun t=>(a:ℝ)*(lin h (F t)).re):=by
      funext t
      have e:lin (a • h) (F t)=(a:ℂ)*lin h (F t):=by
        simp [lin,Pi.smul_apply,Finset.mul_sum,mul_assoc]
      rw [e];simp
    change IsBigO _ _ _;rw [v];exact IsBigO.const_mul_left hh (a:ℝ)

def torEval (z:Tor n):Row n→+UnitAddCircle where
  toFun q:=∑i,q i • z i
  map_zero':=by simp
  map_add' q r:=by simp [add_zsmul,Finset.sum_add_distrib]

/-- Choose an actual integer basis of the slow row group. Matching this quotient implies
matching every surviving weight difference, even if the originally listed rows are
dependent or nonprimitive. No arbitrary phase coordinates or unproved lattice split. -/
theorem slow_phase_reach [Fintype I] (F:ℝ→Vec n) (G:(I→ℝ)→ℝ→Count.HP.Space n)
    (hf:Curve true G) (x:I→ℝ) (imag:∀t i,G x t i=(F t i).im)
    (pole:∀q:Row n,q≠0→∃j:ℕ,∃c:ℂ,c≠0 ∧Tendsto (fun t:ℝ=>lin q (F t)/(t:ℂ)^(j+1)) atTop (𝓝 c))
    (target:Tor n) :
    ∃R:ℕ→ℝ,Tendsto R atTop atTop ∧∃θ:Tor n,
      (∀q∈slowRows F,torEval θ q=torEval target q) ∧
      Tendsto (fun j=>angle (fun i=>(F (R j) i).im)) atTop (𝓝 θ) := by
  let L:=slowRows F
  let B:=Module.finBasis ℤ L
  let A:Rows (finrank ℤ L) n:=fun i=>(B i).val
  have ev (q:Row (finrank ℤ L)):(∑i,q i • B i:L).val=Matrix.vecMul q A:=by
    ext i;simp [A,Matrix.vecMul,dotProduct,zsmul_eq_mul,Finset.sum_apply]
  have inj (q:Row (finrank ℤ L)) (nz:q≠0):Matrix.vecMul q A≠0:=by
    intro dead;apply nz;funext i
    apply (Fintype.linearIndependent_iff.mp B.linearIndependent q ?_) i
    exact Subtype.ext ((ev q).trans dead)
  have small (q:Row (finrank ℤ L)):(fun t=>(lin (Matrix.vecMul q A) (F t)).re)=O[atTop] Real.log:=by
    change Matrix.vecMul q A ∈ L;rw [←ev];exact Subtype.property _
  obtain ⟨R,rt,θ,eq,pl⟩:=actual_phase_reach (of_unary Count.HP.Path.native_unary) F G hf x imag A inj pole small target
  refine ⟨R,rt,θ,fun q hq=>?_,pl⟩
  let v:L:=⟨q,hq⟩
  have rep:(∑i,B.repr v i • (B i).val)=q:=by
    change (∑i,B.repr v i • (B i).val)=v.val
    calc
      _ = L.subtype (∑i, B.repr v i • B i) := by rw [map_sum];rfl
      _ = _ := congrArg L.subtype (B.sum_repr v)
  rw [←rep,map_sum,map_sum]
  apply Finset.sum_congr rfl;intro i _
  rw [map_zsmul,map_zsmul]
  exact congrArg (B.repr v i • ·) (congrFun eq i)
end EAC.ResultI.Phase15
end

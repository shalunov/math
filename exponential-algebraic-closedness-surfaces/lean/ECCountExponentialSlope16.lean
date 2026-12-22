module
public import ECCountEtaleChain16
@[expose] public section
noncomputable section
open Set Filter Topology
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open StrictCone
variable {I:Type}[Fintype I]{k:ℕ}
def expRead (ν:I→Row k)(b:I→ℂ)(x:Fin k→ℂ):ℂ:=∑i,b i*Complex.exp (lin (ν i) x)
theorem torus_exp (u:Row k)(x:Fin k→ℂ):toricMon u (fun j=>Complex.exp (x j))=Complex.exp (lin u x):=chi_expo u x
theorem exp_read_deriv (ν:I→Row k)(b:I→ℂ→ℂ)(x:Fin k→ℂ→ℂ)(db:I→ℂ)(dx:Fin k→ℂ)(s:ℂ)
    (bh:∀i,HasDerivAt (b i) (db i) s)(xh:∀j,HasDerivAt (x j) (dx j) s):
    HasDerivAt (fun t=>expRead ν (fun i=>b i t) (fun j=>x j t))
      ((∑i,toricMon (ν i) (fun j=>Complex.exp (x j s))*db i)+∑j,torusSlope (fun i=>b i s) ν (fun j=>Complex.exp (x j s)) j * dx j) s:=by
  let Y(j):=Complex.exp (x j s)
  have e(i):HasDerivAt (fun t=>lin (ν i) (fun j=>x j t)) (∑j,((ν i j):ℂ)*dx j) s:=by
    apply HasDerivAt.fun_sum;intro j _;exact (xh j).const_mul _
  have h(i):HasDerivAt (fun t=>b i t*Complex.exp (lin (ν i) (fun j=>x j t)))
    (db i*toricMon (ν i) Y + b i s*(toricMon (ν i) Y*(∑j,(ν i j:ℂ)*dx j))) s:=by
    rw [show toricMon (ν i) Y=Complex.exp (lin (ν i) (fun j=>x j s)) from torus_exp ..]
    exact (bh i).fun_mul (e i).cexp
  convert HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>h i) using 1
  · rfl
  rw [Finset.sum_add_distrib];congr 1
  · apply Finset.sum_congr rfl;intro i _;rw [mul_comm]
  · simp_rw [Finset.mul_sum];rw [Finset.sum_comm];apply Finset.sum_congr rfl;intro i _
    unfold torusSlope;rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro j _;dsimp only [Y];ring
end EAC.ResultI.Weighted15.Block16
end

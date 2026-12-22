module
public import WeightedOriginalJetFrame16
public import Mathlib.RingTheory.Localization.Algebra
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Clock
variable {S K E:Type}[CommRing S][IsDomain S][Field K][Field E]
open Wronskian16 Matrix
variable {I F:Type}[Field F][Algebra F K][Algebra ℂ E](σ:I→S→+*E){g:S→+*K}
    (P:∀a:K,Display g a)(inj:Function.Injective g)(δ:Derivation F K K)(D:I→Derivation ℂ E E)(speed:I→E)
    (correct:∀z,CorrectAt σ P δ D speed z)
include inj correct
theorem moving_jets (W γ r:K)(Y:I→E)
    (log:∀ᶠi in goodFilter σ,D i (Y i)=Y i*D i (spec σ P i r))(m:ℕ):
    ∀ᶠi in goodFilter σ,D i (spec σ P i W)=1→
      (spec σ P i (δ W) • D i :Derivation ℂ E E)^[m] (spec σ P i γ*Y i)=
        Y i*spec σ P i (jet δ (δ r) γ m):=by
  classical
  let A i:=D i (Y i)=Y i*D i (spec σ P i r)
  let Z i:=if A i then Y i else 0
  have zz(i):D i (Z i)=Z i *D i (spec σ P i r):=by by_cases h:A i <;>simp only [Z,h,ite_true,ite_false,map_zero,zero_mul];exact h
  filter_upwards [real_term_jets σ P inj δ D speed correct W γ (δ r) Z zz rfl m,log] with i h hi free
  have ze:Z i=Y i:=if_pos hi
  simpa only [ze] using h free

theorem moving_rows {N:ℕ}(W:K)(γ r:Fin N→K)(Y:Fin N→I→E)
    (log:∀j,∀ᶠi in goodFilter σ,D i (Y j i)=Y j i*D i (spec σ P i (r j))):
    ∀ᶠi in goodFilter σ,D i (spec σ P i W)=1→
      let X:=∑j,spec σ P i (γ j)*Y j i
      let A:Matrix (Fin N) (Fin N) E:=fun j k=>spec σ P i (jet δ (δ (r j)) (γ j) k.val)
      let T:Matrix (Fin N) (Fin N) E:=fun l k=>spec σ P i (convertJet δ W k.val l.val)
      (fun j=>Y j i) ᵥ* A=(fun l:Fin N=>(D i)^[l.val] X) ᵥ* T:=by
  classical
  have jy:=Filter.eventually_all.mpr fun j:Fin N=>Filter.eventually_all.mpr fun k:Fin N=>
    moving_jets σ P inj δ D speed correct W (γ j) (r j) (Y j) (log j) k.val
  have cj:=Filter.eventually_all.mpr fun k:Fin N=>Filter.eventually_all.mpr fun j:Fin N=>
    convert_readout σ P inj δ D speed correct W k.val j.val
  filter_upwards [jy,cj] with i hz ct free
  intro X A T;ext k
  let d:=spec σ P i (δ W) • D i
  have di(p:ℕ):d^[p] X=∑j,d^[p] (spec σ P i (γ j)*Y j i):=by
    induction p with
    | zero=>rfl
    | succ p ih=>simp only [Function.iterate_succ_apply',ih,map_sum]
  have left:((fun j=>Y j i) ᵥ* A) k=d^[k.val] X:=by
    change ∑j,Y j i*A j k=d^[k.val] X;rw [di];apply Finset.sum_congr rfl;intro j _;exact (hz j k free).symm
  change ∑j,Y j i*A j k=∑l,(D i)^[l.val] X*T l k
  rw [show ∑j,Y j i*A j k=d^[k.val] X from left,speed_jets]
  rw [Fin.sum_univ_eq_sum_range (fun j=>(D i)^[j] X*spec σ P i (convertJet δ W k.val j)) N]
  calc _=∑j∈Finset.range N,speedT (D i) (spec σ P i (δ W)) k.val j*(D i)^[j] X:=by
          apply Finset.sum_subset (Finset.range_mono k.isLt);intro j hj no
          rw [speed_vanish _ _ (by simp only [Finset.mem_range,not_lt] at no;omega),zero_mul]
       _=_:=by apply Finset.sum_congr rfl;intro j hj;rw [ct k ⟨j,Finset.mem_range.mp hj⟩ free,mul_comm]
end EAC.ResultI.Weighted15.Leaf16.Spread
end

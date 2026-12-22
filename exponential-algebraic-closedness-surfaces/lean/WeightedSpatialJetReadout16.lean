module
public import WeightedAllPhysicalJets16
public import Mathlib.RingTheory.Localization.Algebra
@[expose] public section
noncomputable section
open Set Filter Topology Polynomial Algebra
open scoped Classical nonZeroDivisors
namespace EAC.ResultI.Weighted15.Leaf16.Spread
open Clock
variable {S K E:Type}[CommRing S][IsDomain S][Field K][Field E]
open Wronskian16
variable {I F:Type}[Field F][Algebra F K][Algebra ℂ E](σ:I→S→+*E){g:S→+*K}
    (P:∀a:K,Display g a)(inj:Function.Injective g)(δ:Derivation F K K)(D:I→Derivation ℂ E E)(speed:I→E)
    (correct:∀z,CorrectAt σ P δ D speed z)
def readGerm : K→+*Germ (goodFilter σ) E where
  toFun a:=Germ.ofFun fun i=>spec σ P i a
  map_zero':=Germ.coe_eq.mpr (spec_zero σ P inj)
  map_one':=Germ.coe_eq.mpr (spec_one σ P inj)
  map_add' a b:=Germ.coe_eq.mpr (spec_add σ P inj a b)
  map_mul' a b:=Germ.coe_eq.mpr (spec_mul σ P inj a b)
include inj
theorem det_read {N:ℕ}(A:Matrix (Fin N) (Fin N) K):
    ∀ᶠi in goodFilter σ,spec σ P i A.det=Matrix.det (fun v j=>spec σ P i (A v j)):=by
  let F:Matrix (Fin N) (Fin N) (I→E):=fun v j i=>spec σ P i (A v j)
  let h:(I→E)→+*Germ (goodFilter σ) E:={toFun:=Germ.ofFun,map_zero':=rfl,map_one':=rfl,map_add':=by intros;rfl,map_mul':=by intros;rfl}
  let l:=readGerm σ P inj
  have pt:F.det=fun i=>Matrix.det (fun v j=>spec σ P i (A v j)):=by funext i;exact (Pi.evalRingHom _ i).map_det F
  change (fun i=>spec σ P i A.det)=ᶠ[goodFilter σ] (fun i=>Matrix.det (fun v j=>spec σ P i (A v j)))
  rw [←pt];apply Germ.coe_eq.mp
  exact (l.map_det A).trans (h.map_det F).symm
include correct
theorem free_speed (W:K):∀ᶠi in goodFilter σ,D i (spec σ P i W)=1→speed i≠0 ∧ spec σ P i (δ W)=(speed i)⁻¹:=by
  filter_upwards [correct W] with i h free;rw [free] at h
  have nn:speed i≠0:=fun no=>by rw [no,zero_mul] at h;exact one_ne_zero h
  refine ⟨nn,?_⟩;apply (mul_right_inj' nn).mp;rw [mul_inv_cancel₀ nn,h]

theorem real_term_jets {i0:K}(W γ r:K)(Y:I→E)(exp_rule:∀i,D i (Y i)=Y i * D i (spec σ P i i0))
    (rg:r=δ i0)(m:ℕ):
    ∀ᶠi in goodFilter σ,D i (spec σ P i W)=1→
      (spec σ P i (δ W) • D i :Derivation ℂ E E)^[m] (spec σ P i γ*Y i)=
        Y i*spec σ P i (jet δ r γ m):=by
  induction m with
  | zero=>exact .of_forall fun i _=>mul_comm ..
  | succ m ih=>
    let z:=jet δ r γ m
    filter_upwards [ih,free_speed σ P inj δ D speed correct W,correct z,correct i0,spec_add σ P inj (δ z) (r*z),spec_mul σ P inj r z] with i hi hs hz hr plus mul free
    obtain ⟨nz,ee⟩:=hs free
    rw [Function.iterate_succ_apply',hi free,Derivation.smul_apply,Derivation.leibniz]
    change spec σ P i (δ W)*(Y i*D i (spec σ P i z)+spec σ P i z*D i (Y i))=Y i*spec σ P i (δ z+r*z)
    rw [ee,exp_rule,hz,hr,plus,mul,rg];field_simp <;> ring

end EAC.ResultI.Weighted15.Leaf16.Spread
end

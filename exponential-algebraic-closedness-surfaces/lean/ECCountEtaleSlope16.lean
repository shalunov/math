module
public import ECCountEtaleChain16
@[expose] public section
noncomputable section
open Set Algebra MvPolynomial Filter Topology
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Forms
variable {R E:Type}[CommRing R][Algebra ℂ R][Field E][Algebra ℂ E]{d:ℕ}
structure ImplicitSlot (z:Fin d→R)(a:R) where
  Q:MvPolynomial (Fin (d+1)) ℂ
  zero:aeval (Fin.cons a z) Q=0
  live:aeval (Fin.cons a z) (pderiv 0 Q)≠0
namespace ImplicitSlot
variable {z:Fin d→R}{a:R}(D:ImplicitSlot z a)
def coeff (i:Fin (d+1)):R:=aeval (Fin.cons a z) (pderiv i D.Q)
def slope (φ:R→ₐ[ℂ]E)(i:Fin d):E:=-(φ (D.coeff i.succ))/(φ (D.coeff 0))
theorem coeff_apply (φ:R→ₐ[ℂ]E)(i:Fin (d+1)):
    φ (D.coeff i)=aeval (Fin.cons (φ a) (fun i=>φ (z i))) (pderiv i D.Q):=by
  unfold coeff;rw [comp_aeval_apply];congr 2;funext j;cases j using Fin.cases <;>rfl
theorem rational_slope (φ:R→ₐ[ℂ]E)(live:φ (D.coeff 0)≠0)(δ:Test E):
    δ (φ a)=∑j,D.slope φ j*δ (φ (z j)):=by
  have zero:=congrArg φ D.zero
  rw [comp_aeval_apply,map_zero] at zero
  have dd:=congrArg δ zero
  rw [map_zero,universal_jet,polyJet,Fin.sum_univ_succ] at dd
  have cp (i):aeval (fun j=>φ ((Fin.cons a z:Fin (d+1)→R) j)) (pderiv i D.Q)=φ (D.coeff i):=by unfold coeff;rw [comp_aeval_apply]
  simp only [cp,Fin.cons_zero,Fin.cons_succ] at dd
  apply mul_left_cancel₀ live
  rw [Finset.mul_sum]
  have sc(j):φ (D.coeff 0)*(D.slope φ j*δ (φ (z j)))=-(φ (D.coeff j.succ)*δ (φ (z j))):=by unfold slope;field_simp
  simp only [sc,Finset.sum_neg_distrib];linear_combination dd
theorem slope_from_curve (φ:R→ₐ[ℂ]ℂ)(c:Fin (d+1)→ℂ→ℂ)(v:Fin (d+1)→ℂ)(y:ℂ)
    (read:∀i,c i y=φ ((Fin.cons a z:Fin (d+1)→R) i))(der:∀i,HasDerivAt (c i) (v i) y)
    (eq:(fun t=>eval (fun i=>c i t) D.Q)=ᶠ[nhds y] (fun _=>0))(live:φ (D.coeff 0)≠0):
    v 0=∑j,D.slope φ j*v j.succ:=by
  have h:HasDerivAt (fun _:ℂ=>0) (polyJet (fun i=>c i y) v D.Q) y:=(analytic_jet c v der D.Q).congr_of_eventuallyEq eq.symm
  have zero:=h.unique (hasDerivAt_const y (0:ℂ))
  have cp(i):aeval (fun j=>c j y) (pderiv i D.Q)=φ (D.coeff i):=by unfold coeff;rw [comp_aeval_apply];simp only [read]
  rw [polyJet,Fin.sum_univ_succ] at zero;simp only [cp] at zero
  apply mul_left_cancel₀ live;rw [Finset.mul_sum]
  have sc(j):φ (D.coeff 0)*(D.slope φ j*v j.succ)=-(φ (D.coeff j.succ)*v j.succ):=by unfold slope;field_simp
  simp only [sc,Finset.sum_neg_distrib];linear_combination zero
end ImplicitSlot
end EAC.ResultI.Weighted15.Block16
end

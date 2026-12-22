module
public import StrictFirstPointwiseJets16
public import StrictFirstEvaluatedPair16
@[expose] public section
noncomputable section
set_option maxHeartbeats 800000
open Set Filter Topology Algebra Polynomial AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k:ℕ}{V:Set (Point n)}{w:WeightedContact V}[(coordIdeal (addClosure V)).IsPrime]{c:ℂ}
variable {K:Type}[Field K]{g:Ring w→+*K}(Q:∀a:K,Display (S:=Ring w) g a)(inj:Function.Injective g)(B:Rows k n)
def centerChar (j:Family w c)(B:Rows k n):Multiplicative (Row k)→*ℂ where
  toFun r:=Complex.exp (j.2.η 0 (regRow _ (rowBlock B r.toAdd)))
  map_one':=by change Complex.exp (j.2.η 0 (regRow _ (rowBlock B 0)))=1;simp only [map_zero,Complex.exp_zero]
  map_mul' u v:=by change Complex.exp (j.2.η 0 (regRow _ (rowBlock B (u.toAdd+v.toAdd))))=_;rw [map_add,map_add,map_add,Complex.exp_add]
include inj
theorem evaluated_columns (G H:LaurentRing K k){I:Type}[Fintype I](X A C:I→LaurentRing K k)(idn:∀i,X i=A i*G+C i*H):
    ∃h:Ring w,h≠0 ∧∀p:Family w c,p.2.η 0 h≠0→p.2.value (g:=g) Q B G 0=0→
      ∀i,p.2.value (g:=g) Q B (X i) 0=p.2.value (g:=g) Q B (C i) 0*p.2.value (g:=g) Q B H 0:=by
  let σ:Family w c→Ring w→+*ℂ:=centerMap w c
  let tags:Family w c→Multiplicative (Row k)→*ℂ:=fun j=>centerChar j B
  let eng:=@generic_columns (Ring w) K ℂ (Family w c) inferInstance inferInstance inferInstance inferInstance k σ g Q inj tags G H I inferInstance X A C
  obtain ⟨h,hn,good⟩:=eng idn
  exact ⟨h,hn,fun p hp ze i=>good p hp ze i⟩
end EAC.ResultI.Weighted15.Leaf16.First
end

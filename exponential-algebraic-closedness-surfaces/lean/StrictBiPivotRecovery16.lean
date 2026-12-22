module
public import StrictBiRecoveredField16
public import ProjectiveChartBirational15
@[expose] public section
noncomputable section
open Set MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.BiProjective16
open Return14 StrictInitial
variable {n m:ℕ}

theorem recover_pivots (S:Set (Vec n))(pr:ClosedPrime S)(B:Rows m n)(a:Fin n)(b:Fin m)
    (lt:(live S B a.succ b.succ).Nonempty):
    let Y:=model S B a.succ b.succ
    let A:=CoordRing Y;let s:=variableAt Y (fastSlot 0);let q:=variableAt Y (slowSlot 0)
    let u:=fun i:Fin n=>variableAt Y (fastSlot i.succ);let v:=fun i:Fin m=>variableAt Y (slowSlot i.succ)
    letI:(coordIdeal S).IsPrime:=coordPrime S pr
    let R:=CoordRing S;let F:=FractionRing R
    ∃f:A→ₐ[ℂ]F,∃fi:Function.Injective f,
      letI:IsDomain A:=fi.isDomain f.toRingHom
      u a=1 ∧ v b=1 ∧ s≠0 ∧
      ∃g:R→ₐ[ℂ]FractionRing A,Function.Injective g ∧
      (∀i,g (variableAt S i)=algebraMap A _ (u i)/algebraMap A _ s) ∧
      (∀i,blockV B (g∘variableAt S) i=algebraMap A _ (v i)/algebraMap A _ q):=by
  let Y:=model S B a.succ b.succ;let A:=CoordRing Y
  letI:(coordIdeal S).IsPrime:=coordPrime S pr
  let R:=CoordRing S;let F:=FractionRing R;let c:=IsScalarTower.toAlgHom ℂ R F
  have ci:Function.Injective c:=IsFractionRing.injective _ _
  obtain ⟨f,fi,fu,fv⟩:=chart_injects S pr B a.succ b.succ lt
  refine ⟨f,fi,?_⟩
  letI:IsDomain A:=fi.isDomain f.toRingHom
  obtain ⟨z,hz⟩:=lt;obtain ⟨zs,za,zb⟩:=(live_iff ..).mp hz
  let ω:=atPoint S z zs
  have ev:ω∘variableAt S=z:=funext (atPoint_var S z zs)
  have sa:variableAt S a≠0:=fun h=>za ((atPoint_var S z zs a).symm.trans ((congrArg ω h).trans (map_zero _)))
  have sb:blockV B (variableAt S) b≠0:=by
    intro h;apply zb;change addMap B z b=0
    have eq:=blockV_map ω.toRingHom B (variableAt S) b
    change ω (blockV B (variableAt S) b)=blockV B (ω∘variableAt S) b at eq
    rwa [h,map_zero,ev,eq_comm] at eq
  have cb:blockV B (c∘variableAt S) b≠0:=by
    intro h;apply sb;apply ci
    exact (blockV_map c.toRingHom B _ _).trans (h.trans (map_zero _).symm)
  exact recover_source S B a b c ci f fi _ _ (fun i=>variableAt Y (fastSlot i.succ)) (fun i=>variableAt Y (slowSlot i.succ)) (fun h=>sa (ci (h.trans (map_zero _).symm))) cb (fu 0) (fv 0) (fun i=>fu i.succ) (fun i=>fv i.succ)
end EAC.ResultI.Weighted15.BiProjective16
end

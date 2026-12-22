module
public import ECCountClockRead16
public import ECCountPhysicalGuardRead16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra
open scoped Classical
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Clock Leaf16.Spread
variable {K:Type}[Field K][Algebra ℂ K]{n k m:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}
theorem actual_integral_read (A:Rows k n)(C:Rows m n)(B:DifferentialLeaf (OldRing q A))(f:LaurentOver (OldRing q A) m):
    let z:=fun i=>rowSlot q A (C i)
    ∃d:Polynomial (OldRing q A),d≠0 ∧∀(p:OldArc (addRead q A) (mulRead q A))(s:ℂ)(v:Vec n),p.poly d s≠0→
      (∀i,p.η s (z i)=lin (C i) v)→ OldArc.valF B z (integralClock B f) p s=
        oldLaurent A (p.η s) (monMap C (expo v)) (mon_torus C (expo_torus v)) f:=by
  intro z
  obtain ⟨d,nz,ok⟩:=integral_read (x:=addRead q A) (y:=mulRead q A) B z f
  refine ⟨d,nz,?_⟩
  intro p s v active read
  rw [ok p s active]
  have eq:expo (fun j=>p.η s (z j))=monMap C (expo v):=by
    funext j;change Complex.exp (p.η s (z j))=chi (C j) (expo v);rw [read,chi_expo]
  rw [eq]
  let φ:=oldLaurent A (p.η s) (monMap C (expo v)) (mon_torus C (expo_torus v))
  have e:=congrArg φ (sum_coeff_single f)
  change φ (∑i∈f.coeff.support,single i (f.coeff i))=φ f at e
  rw [map_sum] at e
  rw [←e]
  exact Finset.sum_congr rfl (fun i hi=>(oldLaurent_single A (p.η s) _ _ i (f.coeff i)).symm)
end EAC.ResultI.Weighted15.Block16
end

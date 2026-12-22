module
public import ECCountFixedSignedBank16
public import StrictResidualDiscMass16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1200000
open Set Algebra MvPolynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Divisor16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab Leaf16 Block16 StrictCone StrictCone.Freeze15 EACJensen16.OldGrowth
variable {n k b m:ℕ}{K:Type}[Field K][Algebra ℂ K]{q:(Point n→ℂ)→ₐ[ℂ]K}
def SignedCover (H:Rows b n)(A:Rows k n):Prop:=∀i,∃j l:Fin b,H j=A i∧H l=-(A i)
namespace encOn
variable {H:Rows b n}{A:Rows k n}{B:Rows m n}
theorem char (ha:SignedCover H A)(j:Fin k):encOn H (fun _ x=>chi (A j) (expo x)):=by
  obtain ⟨i,_,eq,_⟩:=ha j;simpa only [chi_expo,eq] using expon (H:=H) i
theorem oldSlotRead (ha:SignedCover H A)(j:Slots n k):encOn H (fun _ x=>signals (graph x) (labels A j)):=by
  rcases j with (i|i)|(d|d)
  · exact original i
  · exact char ha i
  · exact rowArg d
  · have eq(x:Vec n):chi (rowProd d A) (expo x)=chi d (monMap A (expo x)):=congrFun (mon_comp (fun _:Fin 1=>d) A (expo_torus x)) 0
    change encOn H (fun _ x=>chi (rowProd d A) (expo x));simp only [eq];exact linear_char A ha d
theorem ambient (ha:SignedCover H A)(p:Presentation n k):encOn H (fun z x=>ambientRead A p (z 0) x):=by
  induction p using Polynomial.induction_on' with
  | add p q hp hq=>simpa only [ambientRead,Polynomial.eval₂_add] using hp.plus hq
  | monomial d a=>
    simpa only [ambientRead,Polynomial.eval₂_monomial,Function.comp_def] using
      (mv (fun j _ x=>signals (graph x) (labels A j)) (oldSlotRead ha) a).times ((par (H:=H) 0).power d)
theorem cut (ha:SignedCover H A)(hb:SignedCover H B)(p:LaurentOver (baseRing q A) m):
    encOn H (fun _ x=>physicalCut A B p (graph x)):=by
  apply sum p.coeff.support (fun d _ x=>MvPolynomial.eval (EAC.joint A (graph x)) (slotPoly A (p.coeff d))*chi d (monMap B (expo x)))
  intro d _;apply times _ (linear_char B hb d)
  apply mv (fun j _ x=>EAC.joint A (graph x) j);rintro (i|i)
  · exact original i
  · exact char ha i
theorem residual (ha:SignedCover H A)(hb:SignedCover H B)(L:DifferentialLeaf (OldRing q A))
    (P:LaurentRing (Clock.T L.L) m)(D:ResidualPresentation A L P):
    encOn H (fun z x=>D.atPoint B (z 0) x):=by
  apply sum P.coeff.support (fun d z x=>ambientRead A (D.coeff d) (z 0) x * Complex.exp (lin d (addMap B x)))
  intro d _;apply times (ambient ha _) _
  have eq(x:Vec n):monMap B (expo x)=expo (addMap B x):=congrArg Prod.snd (graph_map B x)
  simpa only [eq,chi_expo] using linear_char (H:=H) B hb d
end encOn
theorem signed_left (A:Rows k n)(B:Rows m n):SignedCover (Fin.append (bothRows A) (bothRows B)) A:=by
  intro i;obtain ⟨j,l,p,q⟩:=encOn.covered_old A i
  exact ⟨Fin.castAdd _ j,Fin.castAdd _ l,(Fin.append_left ..).trans p,(Fin.append_left ..).trans q⟩
theorem signed_right (A:Rows k n)(B:Rows m n):SignedCover (Fin.append (bothRows A) (bothRows B)) B:=by
  intro i;obtain ⟨j,l,p,q⟩:=encOn.covered_old B i
  exact ⟨Fin.natAdd _ j,Fin.natAdd _ l,(Fin.append_right ..).trans p,(Fin.append_right ..).trans q⟩
end EAC.ResultI.Weighted15.Divisor16
end

module
public import ECCountCommonDenom16
public import ECCountFaithfulForms16
@[expose] public section
noncomputable section
open Set Algebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path Count.HP.Path.Forms Count.HP.Path.Relative Count.HP.Path.Relative.Slab
open Leaf16 Return14 Normal14 StrictCone Freeze15
variable {K:Type}[Field K][Algebra ℂ K]{n k:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
abbrev slowIndex (A:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k):=
  ↥(includeCoeffs q (noneRows n) k f).coeff.support
def slowInputs (V:Set (Point n))(A:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k):
    slowIndex A f⊕Fin k→CoordRing (addClosure V) :=
  Sum.elim (fun i=>asBase V (f.coeff i)) (fun j=>asRow V (A j))
theorem true_principal_minor (hq:Generic V q)(sf:Surface V)(st:Strict V)(w:WeightedContact V)(base:w.onBase)
    (A:Rows k n)(ai:Indep A)(sat:Sat A)(kp:0<k)(kn:k<n)(lo:AtLeast V (EAC.joint A) (k+1))(hi:¬AtLeast V (EAC.joint A) (k+2))
    {F:LaurentRing (slowField q (noneRows n)) k}(L:PhysicalGenerator hq sf.1.1 (noneRows n) A F)
    (pf:Prime F)(ker:∀T,relativeEval hq sf.1.1 (noneRows n) A T=0↔F∣T):
    let g:=addToOld hq A
    let inp:=slowInputs V A L.eqn
    let z:=planeLinear w (addClosure V)
    ∃D:∀i,ImplicitSlot z (inp i),∃h:Fin 2, g (ImplicitSlot.denom D)≠0 ∧
      numeratorSlope g inp D (fun i:slowIndex A L.eqn=>oldMon q A i) Subtype.val h≠0:=by
  intro g inp z
  let pr:=Pivot15.additive_prime sf.1.2.1
  letI:(coordIdeal (addClosure V)).IsPrime:=coordPrime _ pr
  choose Q zero live using fun i=>actual_transverse_polys sf w base (inp i)
  let D(i):ImplicitSlot z (inp i):=⟨Q i,zero i,live i⟩
  let I:=slowIndex A L.eqn
  let b(i:I):=g (inp (.inl i))
  let m(i:I):=oldMon q A i
  obtain ⟨φ,fi,yn,forms⟩:=faithful_forms hq sf st A ai sat kp kn lo hi
  let e:=φ.comp g
  let y(j):=φ (mulRead q A j)
  have gi:=addToOld_injective hq A
  have ei:Function.Injective e:=fi.comp gi
  have nd(t):e ((D t).coeff 0)≠0:=fun z=>((D t).live) (ei (z.trans (map_zero _).symm))
  have mon(i:I):φ (m i)=toricMon (i:Row k) y:=oldMon_at hq sf.1.1 A _ φ yn
  have xs(j):e (inp (.inr j))=φ (addRead q A j):=congrArg φ (row_generic hq A (A j))
  obtain ⟨root,j,tj⟩:=printed_old_normal hq sf.1.1 A L pf ker
  change (∑i,b i*m i)=0 at root
  have rz:(∑i,φ (b i)*toricMon (i:Row k) y)=0:=by
    have zz:=congrArg φ root;simpa only [map_sum,map_mul,map_zero,mon] using! zz
  have nz:torusSlope (fun i:I=>φ (b i)) Subtype.val y j≠0:=by
    have nn:φ (linearNormal b m Subtype.val j)≠0:=fun z=>tj (fi (z.trans (map_zero _).symm))
    simpa only [linearNormal,torusSlope,map_sum,map_intCast,map_mul,mon] using nn
  obtain ⟨h,nh⟩:=logarithmic_conormal (fun i:I=>φ (b i)) Subtype.val (fun j=>e (inp (.inr j))) y (fun j=>e (z j)) yn rz
    (fun i=>(D (.inl i)).slope e) (fun j=>(D (.inr j)).slope e)
    (fun δ i=>(D (.inl i)).rational_slope e (nd _) δ) (fun δ j=>(D (.inr j)).rational_slope e (nd _) δ)
    (by simpa only [xs] using forms) ⟨j,nz⟩
  have nd0:g (ImplicitSlot.denom D)≠0:=fun e=>ImplicitSlot.denom_live D (gi (e.trans (map_zero _).symm))
  refine ⟨D,h,nd0,fun zero=>?_⟩
  have ev:=numerator_read g inp D m Subtype.val φ nd y mon h
  rw [zero,map_zero] at ev
  exact (mul_ne_zero (fun z=>nd0 (fi (z.trans (map_zero _).symm))) nh) ev.symm
end EAC.ResultI.Weighted15.Block16
end

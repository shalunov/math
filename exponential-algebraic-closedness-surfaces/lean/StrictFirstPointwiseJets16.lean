module
public import StrictFirstUnscaledJets16
public import WeightedTameNumericJet16
@[expose] public section
noncomputable section
set_option maxHeartbeats 650000
open Set Filter Topology Algebra Polynomial Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k:ℕ}{V:Set (Point n)}{w:WeightedContact V}[(coordIdeal (addClosure V)).IsPrime]{c:ℂ}
variable {K:Type}[Field K]{g:Ring w→+*K}(P:∀a:K,Display (S:=Ring w) g a)(B:Rows k n)(Q:LaurentRing K k)
def centerMap (w:WeightedContact V)(c:ℂ)(i:Family w c):Ring w→+*ℂ:=(i.2.η 0).toRingHom
def sigmaPlane (w:WeightedContact V)(c:ℂ)(i:Family w c):Ring w→+*Mero.M:=(germMap w c i).toRingHom
def planeTags (w:WeightedContact V)(c:ℂ)(B:Rows k n)(i:Family w c):Multiplicative (Row k)→*Mero.M:=arcChar i.2 B
theorem centers_le:goodFilter (S:=Ring w) (E:=ℂ) (centerMap w c) ≤goodFilter (S:=Ring w) (E:=Mero.M) (sigmaPlane w c):=by
  intro U hu;obtain ⟨h,hn,good⟩:=hu;refine ⟨h,hn,fun j ne=>good j fun bad=>ne ?_⟩
  change (j.2.η 0) h=0
  apply arc_center (S:=Ring w) j.2.η j.2.hol
  rw [map_zero]
  exact bad
theorem center_rows {N:ℕ}(J:Fin N≃↥Q.coeff.support)(M:Matrix (Fin N) (Fin N) K)
    (eq:∀ᶠj in goodFilter (S:=Ring w) (E:=Mero.M) (sigmaPlane w c),∀i:Fin N,
      Mero.D^[i.val] (sLaurent (S:=Ring w) (K:=K) (E:=Mero.M) (g:=g) (sigmaPlane w c) P (planeTags w c B) Q j)=
        ∑r:Fin N,(P (M r i)).read (sigmaPlane w c j)*planeTags w c B j (.ofAdd (J r).val)):
    ∀ᶠj in goodFilter (S:=Ring w) (E:=ℂ) (centerMap w c),
      AnalyticAt ℂ (j.2.value (g:=g) P B Q) 0 ∧
      (fun r:Fin N=>Complex.exp (j.2.η 0 (regRow _ (rowBlock B (J r).val)))) ᵥ* (readMat (S:=Ring w) (K:=K) (E:=ℂ) (g:=g) (centerMap w c) P j M)=
        fun i:Fin N=>iteratedDeriv i.val (j.2.value (g:=g) P B Q) 0:=by
  have a:=Filter.eventually_all.mpr fun r:Fin N=>Filter.eventually_all.mpr fun i:Fin N=>regular_read (S:=Ring w) (K:=K) (E:=ℂ) (centerMap w c) (P (M r i))
  have b:=Filter.eventually_all.mpr fun r:↥Q.coeff.support=>regular_read (S:=Ring w) (K:=K) (E:=ℂ) (centerMap w c) (P (Q.coeff r.val))
  filter_upwards [eq.filter_mono centers_le,a,b] with j read ha hb
  have an:=j.2.hol_value P B Q (fun r hr=>hb ⟨r,hr⟩)
  refine ⟨an,?_⟩;ext i
  have lhs:=HasAt.jets an (j.2.raw_value P B Q) i.val
  have term (r:Fin N):HasAt (planeTags w c B j (.ofAdd (J r).val)) (Complex.exp (j.2.η 0 (regRow _ (rowBlock B (J r).val)))):=
    ⟨_,(j.2.hol _).cexp,rfl,rfl⟩
  have rhs:=HasAt.sum Finset.univ _ _ (fun (r:Fin N) _=>(j.2.at_coeff (P (M r i)) (ha r i)).mul (term r))
  change HasAt (Mero.D^[i.val] (sLaurent (S:=Ring w) (K:=K) (E:=Mero.M) (g:=g) (sigmaPlane w c) P (planeTags w c B) Q j)) _ at lhs
  rw [read i] at lhs
  simpa only [vecMul, dotProduct,readMat, Spread.spec,centerMap,mul_comm] using rhs.unique lhs
end EAC.ResultI.Weighted15.Leaf16.First
end



module
public import StrictFirstExponentialRead16
public import StrictFirstGeometricDerivative16
public import StrictFirstSymbolicWronskian16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1100000
open Set Filter Topology Algebra Polynomial Matrix
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread Wronskian16 Count.HP.Path.Relative.Slab
variable {n k:ℕ}{V:Set (Point n)}
abbrev sigmaMap (w:WeightedContact V)(c:ℂ)(j:Family w c):Ring w→+*Mero.M:=(germMap w c j).toRingHom
abbrev tagMap (w:WeightedContact V)(c:ℂ)(B:Rows k n)(j:Family w c):Multiplicative (Row k)→*Mero.M:=arcChar j.2 B
abbrev axes (w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime] :=physicalMap (CoordRing (addClosure V)) ∘ paramPoly w (addClosure V)
abbrev originalArg (S:Set (Vec n))[(coordIdeal S).IsPrime](B:Rows k n):Row k→+TF (CoordRing S):=(sliceRow S).comp (rowBlock B)
abbrev readL (w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](c:ℂ)(B:Rows k n):=
  sLaurent (S:=Ring w) (K:=TF (CoordRing (addClosure V))) (E:=Mero.M) (g:=(physicalMap (CoordRing (addClosure V))).toRingHom) (sigmaMap w c) (sourceDisplay (CoordRing (addClosure V))) (tagMap w c B)
abbrev Qread (w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime]:=sourceDisplay (CoordRing (addClosure V))
abbrev Jfield (V:Set (Point n))[(coordIdeal (addClosure V)).IsPrime]:=TF (CoordRing (addClosure V))
abbrev filt (w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](c:ℂ):=goodFilter (S:=Ring w) (E:=Mero.M) (sigmaMap w c)
variable (w:WeightedContact V)[(coordIdeal (addClosure V)).IsPrime](c:ℂ)(B:Rows k n)
theorem log_read (r:Row k):∀ᶠ j in filt w c,Mero.D (tagMap w c B j (.ofAdd r))=
    tagMap w c B j (.ofAdd r)*Mero.D (spec (sigmaMap w c) (Qread w) j (originalArg (addClosure V) B r)):=by
  let σ:=sigmaMap w c; let P:=Qread w
  let g:=regRow (addClosure V) (rowBlock B r)
  have eq:physicalMap _ g=originalArg (addClosure V) B r:=source_row _ _
  filter_upwards [spec_reg σ P (physicalMap_inj _) g] with j e
  exact (arcExp_diff j.2.η j.2.hol g).trans (congrArg (fun a=>tagMap w c B j (.ofAdd r)*Mero.D a) (e.symm.trans (congrArg (spec σ P j) eq)))
theorem slice_free:∀ᶠ j in filt w c,Mero.D (spec (sigmaMap w c) (Qread w) j (axes w 2))=1:=by
  filter_upwards [spec_reg (sigmaMap w c) (Qread w) (physicalMap_inj _) (paramPoly w _ 2)] with j rr
  exact (congrArg Mero.D rr).trans ((j.2.axis 2).trans (map_one (algebraMap ℂ Mero.M)))
theorem center_cut {H:Family w c→Prop}(ok:∀ᶠj in filt w c,H j):∃h:Ring w,h≠0 ∧∀j:Family w c,j.2.η 0 h≠0→H j:=by
  obtain ⟨h,nz,good⟩:=(cut_iff (S:=Ring w) (E:=Mero.M) (sigmaMap w c)).mp ok
  refine ⟨h,nz,fun j ne=>good j fun bad=>ne ?_⟩
  change (j.2.η 0) h=0
  apply arc_center (S:=Ring w) j.2.η j.2.hol
  rw [map_zero]
  exact bad
end EAC.ResultI.Weighted15.Leaf16.First
end




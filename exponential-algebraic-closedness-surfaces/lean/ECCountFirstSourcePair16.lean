module
public import ECCountFirstPhysicalPlaces16
public import StrictFirstGenuineBank16
@[expose] public section
noncomputable section
set_option maxHeartbeats 125000
open Set Filter Topology Algebra Polynomial AddMonoidAlgebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Phase15 Count.HP.Path.Relative Count.HP.Path.Relative.Slab Return14 Normal14 StrictCone StrictCone.Freeze15 Leaf16 Leaf16.Clock Leaf16.First Leaf16.Spread EACJensen16.OldGrowth
variable {K:Type}[Field K][Algebra ℂ K]{k n:ℕ}{q:(Point n→ℂ)→ₐ[ℂ]K}{V:Set (Point n)}
theorem first_source_pair (hq:Generic V q)[(coordIdeal (addClosure V)).IsPrime](w:WeightedContact V)
    (e:CF (CoordRing (addClosure V))≃ₐ[ℂ]slowField q (noneRows n))
    (read:∀a:CoordRing (addClosure V),e (fracIn a)=(addToOld hq (noneRows n) a).val)
    (B:Rows k n)(f:LaurentOver (baseRing q (noneRows n)) k)(M:Presentation n k):
    let G:=changedClock e.symm k (clockMap (includeCoeffs q (noneRows n) k f))
    let H:=changedClock e.symm k (clockLaurent ((firstLift q B M).map (includeCoeffs q (noneRows n) k)))
    ∃h:Ring w,h≠0∧∀{z:Vec 3}{c:ℂ}(j:PlaneArc w c z),j.η 0 h≠0→
      j.value (Qread w) B G 0=physicalCut (noneRows n) B f (graph (jointPhysical w z)) ∧
      j.value (Qread w) B H 0=ambientRead B M (z 0) (jointPhysical w z):=by
  intro G H
  obtain ⟨a,na,ra⟩:=read_mapped w B (regularTerms hq k f)
  obtain ⟨b,nb,rb⟩:=read_mapped w B (regularClock hq k (firstLift q B M))
  refine ⟨a*b,mul_ne_zero na nb,?_⟩
  intro z c j nh;rw [map_mul] at nh
  have J:=j.physical.self_of_nhds;rw [line_zero] at J
  obtain ⟨mem,eq⟩:=J
  let x:=jointPhysical w z
  let ω:=originalBaseAt hq x mem
  have rd(i:Fin n):ω (ringSlot q (noneRows n) (.inl i))=x i:=originalBaseAt_slot hq x mem i
  have evalF:targetMap (noneRows n) ω (monMap B (expo x)) (mon_torus B (expo_torus x)) f=physicalCut (noneRows n) B f (graph x):=by
    apply physicalCut_read (noneRows n) B f ω (graph x) (expo_torus x)
    rintro (i|i);exact rd i;exact i.elim0
  have va:=ra j (left_ne_zero_of_mul nh)
  have vb:=rb j (right_ne_zero_of_mul nh)
  have pg:=congrArg (fun F:LaurentRing (Jfield V) k=>j.value (Qread w) B F 0) (changed_terms hq e read f)
  have ph:=congrArg (fun F:LaurentRing (Jfield V) k=>j.value (Qread w) B F 0) (changed_clock_terms hq e read (firstLift q B M))
  let val(c:Ring w→ₐ[ℂ]ℂ)(P:LaurentOver (Ring w) k):ℂ:=placeLeg c B x P
  have va' :=congrArg (fun c=>val c (regularTerms hq k f)) eq
  have vb' :=congrArg (fun c=>val c (regularClock hq k (firstLift q B M))) eq
  exact ⟨pg.trans (va.trans (va'.trans ((reg_value hq w B x mem (z 0) f).trans evalF))),
    ph.trans (vb.trans (vb'.trans ((reg_clock_value hq w B x mem (z 0) (firstLift q B M)).trans (firstLift_physical B M x ω rd (z 0)))))⟩
end EAC.ResultI.Weighted15.Block16
end

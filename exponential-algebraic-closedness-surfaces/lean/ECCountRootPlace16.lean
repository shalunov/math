module
public import WeightedNestedOriginal16
public import WeightedLeafProducts16
@[expose] public section
noncomputable section
open Set Algebra AddMonoidAlgebra
open scoped Classical IntermediateField.algebraAdjoinAdjoin
namespace EAC.ResultI.Weighted15.Block16
open Count.HP.Path.Relative Count.HP.Path.Relative.Slab
variable {K:Type} [Field K] [Algebra ℂ K] {n k m:ℕ} {V:Set (Point n)} {q:(Point n→ℂ)→ₐ[ℂ]K}

def ringSlot (q:(Point n→ℂ)→ₐ[ℂ]K)(A:Rows k n)(i:Fin n⊕Fin k):baseRing q A:=
  ⟨slowTuple q A i,Algebra.subset_adjoin ⟨i,rfl⟩⟩

def sourceMap (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(C:Rows m n):
    LaurentOver (baseRing q A) m→ₐ[ℂ]totalField q:=
  ((relativeEval hq hc A C).restrictScalars ℂ).comp
    (mapAlgHom (RowZ m) (IsScalarTower.toAlgHom ℂ (baseRing q A) (slowField q A)))

def targetMap (A:Rows k n)(ω:baseRing q A→ₐ[ℂ]ℂ)(y:Vec m)(hy:Torus y):
    LaurentOver (baseRing q A) m→ₐ[ℂ]ℂ:=
  (Leaf16.leg y hy).comp (mapAlgHom (RowZ m) ω)

theorem evaluate_cut (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(C:Rows m n)
    (ω:baseRing q A→ₐ[ℂ]ℂ)(y:Vec m)(hy:Torus y)(f:LaurentOver (baseRing q A) m)
    (gen:(fiberIdeal hq hc A C).map (mapRingHom (RowZ m) ω.toRingHom)=
      Ideal.span {mapRingHom _ ω.toRingHom f})
    (root:targetMap A ω y hy f=0):
    ∃φ:(sourceMap hq hc A C).range→ₐ[ℂ]ℂ,
      ∀a,φ ((sourceMap hq hc A C).rangeRestrict a)=targetMap A ω y hy a:=by
  let α:=sourceMap hq hc A C
  let β:=targetMap A ω y hy
  have ker:RingHom.ker α.rangeRestrict.toRingHom≤RingHom.ker β.toRingHom:=by
    intro a ha
    have h:α a=0:=congrArg Subtype.val (show α.rangeRestrict a=0 from ha)
    have mem:mapRingHom (RowZ m) ω.toRingHom a ∈ Ideal.span {mapRingHom _ ω.toRingHom f}:=by
      rw [←gen]
      exact Ideal.mem_map_of_mem _ (show a∈fiberIdeal hq hc A C from h)
    have sub:Ideal.span {mapRingHom (RowZ m) ω.toRingHom f}≤RingHom.ker (Leaf16.leg (L:=ℂ) y hy).toRingHom:=
      Ideal.span_le.mpr (by intro v hv;rcases hv with rfl;exact root)
    exact sub mem
  exact ⟨AlgHom.liftOfSurjective α.rangeRestrict α.rangeRestrict_surjective β ker,
    fun a=>AlgHom.liftOfSurjective_apply ..⟩

theorem source_base (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(C:Rows m n)(v:baseRing q A):
    sourceMap hq hc A C (single 0 v)=v.val:=by
  change relativeEval hq hc A C (mapRingHom (RowZ m) _ (single 0 v))=_
  rw [mapRingHom_single,relativeEval,lift_single]
  simp [rowEvaluation,Algebra.smul_def]

theorem source_row (hq:Generic V q)(hc:ClosedG V)(A:Rows k n)(C:Rows m n)(j:Fin m):
    sourceMap hq hc A C (single (standardUnit j) 1)=genericMon q (C j):=by
  change relativeEval hq hc A C (mapRingHom (RowZ m) _ (single (standardUnit j) 1))=_
  rw [mapRingHom_single,map_one]
  exact Leaf16.leg_one _ _ _

theorem target_base (A:Rows k n)(ω:baseRing q A→ₐ[ℂ]ℂ)(y:Vec m)(hy:Torus y)(v:baseRing q A):
    targetMap A ω y hy (single 0 v)=ω v:=by
  change Leaf16.leg y hy (mapRingHom (RowZ m) _ (single 0 v))=_
  rw [mapRingHom_single]
  exact (Leaf16.leg (L:=ℂ) y hy).commutes (ω v)

theorem target_row (A:Rows k n)(ω:baseRing q A→ₐ[ℂ]ℂ)(y:Vec m)(hy:Torus y)(j:Fin m):
    targetMap A ω y hy (single (standardUnit j) 1)=y j:=by
  change Leaf16.leg y hy (mapRingHom (RowZ m) _ (single (standardUnit j) 1))=_
  rw [mapRingHom_single,map_one]
  exact Leaf16.leg_one .. 
end EAC.ResultI.Weighted15.Block16
end


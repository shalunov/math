module
public import StrictFirstPhysicalTangent16
@[expose] public section
noncomputable section
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000
open Set Filter Topology Algebra Polynomial
open scoped Classical
namespace EAC.ResultI.Weighted15.Leaf16.First
open Phase15 Return14 Normal14 StrictCone Freeze15 Spread
variable {n:ℕ}{V:Set (Point n)}
abbrev Family (w:WeightedContact V)(c:ℂ):=Σ z:Vec 3,PlaneArc w c z
def germMap (w:WeightedContact V)(c:ℂ)(j:Family w c):Ring w→ₐ[ℂ] Mero.M:=arcHom (S:=Ring w) j.2.η j.2.hol
theorem geometric_derivative (sf:Surface V)(w:WeightedContact V)(base:w.onBase)(c:ℂ):
    let S:=addClosure V
    letI:(coordIdeal S).IsPrime:=coordPrime S (Pivot15.additive_prime sf.1.2.1)
    let A:=CoordRing S
    let v:=physicalMap A ∘ paramPoly w S
    let σ:=fun j=>(germMap w c j).toRingHom
    ∀(δ:Derivation (pencilField v c) (TF A) (TF A)),δ (v 2)=1→
    ∀x,CorrectAt σ (sourceDisplay A) δ (fun _=>Mero.D) (fun _=>1) x:=by
  let S:=addClosure V
  letI:(coordIdeal S).IsPrime:=coordPrime S (Pivot15.additive_prime sf.1.2.1)
  let A:=CoordRing S
  let v:=physicalMap A ∘ paramPoly w S
  let σ:=fun j=>(germMap w c j).toRingHom
  change ∀(δ:Derivation (pencilField v c) (TF A) (TF A)),δ (v 2)=1→∀x, CorrectAt σ (sourceDisplay A) δ (fun _=>Mero.D) (fun _=>1) x
  intro δ unit x
  letI:CharZero (TF A):=charZero_of_injective_algebraMap (algebraMap ℂ (TF A)).injective
  let P:=sourceDisplay A
  obtain ⟨constants,axis⟩:=field_tangent v c δ unit
  have inj:=physicalMap_inj A
  have scalar(a:ℂ):∀ᶠj in goodFilter (S:=Polynomial A) (E:=Mero.M) σ,spec σ P j (algebraMap ℂ (TF A) a)=algebraMap ℂ Mero.M a:=by
    have h:=spec_reg σ P inj (algebraMap ℂ (Ring w) a)
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe,AlgHom.commutes] at h
    rw [←(physicalMap A).commutes a]
    exact h.mono fun j hj=>hj.trans ((germMap w c j).commutes a)
  apply spread_on_basis σ P inj δ _ _ v (physical_basis sf w base) _ _ x
  · intro a
    filter_upwards [scalar a,spec_zero σ P inj] with j hj hz
    change Mero.D (spec σ P j (algebraMap ℂ (TF A) a))=1*spec σ P j (δ (algebraMap ℂ (TF A) a))
    exact (congrArg Mero.D hj).trans ((Mero.D.map_algebraMap a).trans (by rw [constants,hz,mul_zero]))
  · intro i
    filter_upwards [spec_reg σ P inj (paramPoly w S i),scalar (tangent c i)] with j hj hh
    change Mero.D (spec σ P j (physicalMap A (paramPoly w S i)))=1*spec σ P j (δ (v i))
    refine (congrArg Mero.D hj).trans ((j.2.axis i).trans ?_)
    rw [axis,hh,one_mul]
end EAC.ResultI.Weighted15.Leaf16.First
end





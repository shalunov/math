import CohenProducts1634

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section
namespace IU1634.Internal
open IUActualGroundForcing ZFSet
universe u
variable {M : ZFSet.{u}}

open MixedBV.Ground MixedBV.Ground.Relative
/- Internal version of the LMSW first two stages. No use of a
ground-independent set of ordinals or of all external countable maps. -/
variable {l a c t : ZFSet.{u}}

structure FirstStages (M a c t : ZFSet.{u}) where
  prep : InternalForcing M
  reals : InternalForcing M
  full : InternalForcing M
  m2 : IsCohen M t a prep
  add : IsCohen M (prod c omega) omega reals
  m3 : IsProduct prep reals full
  σ : ZFSet.{u}
  τ : ZFSet.{u}
  leftName : ZFSet.{u}
  rightName : ZFSet.{u}
  old : GenericFunction prep t σ
  fresh : GenericFunction reals (prod c omega) τ
  first : ProjectRead prep full t m3.left leftName
  second : ProjectRead reals full (prod c omega) m3.right rightName
  bank : RealBank full c rightName

theorem m3_exists (H : Ground M l) {b} (v : Levels M l a b c t) :
    Nonempty (FirstStages M a c t) := by
  have u := H.space
  have z := H.bits
  have hc := u.prod v.third.1 H.nat
  have hi := cardinal_closed u v.first.1 v.first.2.1.1 v.first.2.1.2.1
  have first := cohen_actual u v.high.1 v.first.1 z
  have next := cohen_actual u hc H.nat z
  obtain ⟨R,r⟩ := product_exists (Cohen u v.high.1 v.first.1 z) (Cohen u hc H.nat z) u
  obtain ⟨σ,hσ⟩ := IsCohen.realize H.axioms first v.first.1 hi v.high.1 z
  obtain ⟨τ,hτ⟩ := IsCohen.realize H.axioms next H.nat omega_closed hc z
  obtain ⟨X,hX⟩ := project_left H.axioms first v.first.1 hi v.high.1 z r
  obtain ⟨Y,hY⟩ := project_right H.axioms next H.nat omega_closed hc z r
  have gb := (H.axioms.basic.checkFragment R).toGroundBase
  exact ⟨⟨_,_,R,first,next,r,σ,τ,X,Y,hσ,hτ,hX,hY,
    projected_bank H.axioms next H.nat v.third.1 r.right (fun _ g => (r.project gb g).2) hY⟩⟩

theorem first_stages_read (H : Ground M l) (D : FirstStages M a c t)
    {G : Set D.full.Conditions} (g : Generic D.full G) :
    Generic D.prep (D.m3.left G) ∧ Generic D.reals (D.m3.right G) ∧
    val D.full G D.leftName = val D.prep (D.m3.left G) D.σ ∧
    val D.full G D.rightName = val D.reals (D.m3.right G) D.τ ∧
    IsFunc t digits (val D.full G D.leftName) ∧
    IsFunc (prod c omega) digits (val D.full G D.rightName) ∧
    Bank (extension D.full G) c (val D.full G D.rightName) := by
  obtain ⟨p,q⟩ := D.m3.project (H.axioms.basic.checkFragment D.full).toGroundBase g
  exact ⟨p,q,coincide D.first D.old g p,coincide D.second D.fresh g q,
    (D.first.2.2 g).2.1,(D.second.2.2 g).2.1,D.bank g⟩

end IU1634.Internal

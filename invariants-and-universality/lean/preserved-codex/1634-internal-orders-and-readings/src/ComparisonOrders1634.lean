import TraceExclusion1634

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

/- Both Cohen alternatives use the very same Add order and its
realization. The graph alternative is over the same locked block. -/
variable {l a b c t O H : ZFSet.{u}}

structure Plain (M a b c : ZFSet.{u}) where
  locked : InternalForcing M
  add : InternalForcing M
  full : InternalForcing M
  q : IsLocked M c b a locked
  reals : IsCohen M (prod b omega) omega add
  last : IsProduct add locked full
  initial : Nonempty locked.Conditions
  first : ZFSet.{u}
  σ : ZFSet.{u}
  name : GenericFunction add (prod b omega) first
  read : ProjectRead add full (prod b omega) last.left σ
  bank : RealBank full b σ

structure Comparison (D : Plain M a b c) (O H : ZFSet.{u}) where
  graph : InternalForcing M
  full : InternalForcing M
  stage : IsStage D.locked c b a O H graph
  initial : Nonempty graph.Conditions
  ending : IsProduct graph D.add full
  host : ZFSet.{u}
  copy : ZFSet.{u}
  σ : ZFSet.{u}
  middle : ActualHost graph b host
  finalHost : SameHost graph full b host copy
  read : ProjectRead D.add full (prod b omega) ending.right σ
  bank : RealBank full b σ

theorem plain_exists (B : Ground M l) (v : Levels M l a b c t) :
    Nonempty (Plain M a b c) := by
  have u := B.space
  have w := u.prod v.second.1 B.nat
  have rb := cohen_actual u w B.nat B.bits
  have z := B.transitive B.nat omega_zero
  obtain ⟨Q,q⟩ := locked_exists u v.third.1 v.second.1 v.first.1
  have za := (cardinal_closed u v.first.1 v.first.2.1.1 v.first.2.1.2.1).1
  have zb := v.second.2.1.2.1.1.1 a v.second.2.1.1 _ za
  have k := locked_blank Q q zb za z
  obtain ⟨R,r⟩ := product_exists (Cohen u w B.nat B.bits) Q u
  obtain ⟨α,ha⟩ := IsCohen.realize B.axioms rb B.nat omega_closed w B.bits
  obtain ⟨σ,hs⟩ := project_left B.axioms rb B.nat omega_closed w B.bits r
  have gb := (B.axioms.basic.checkFragment R).toGroundBase
  exact ⟨⟨Q,_,R,q,rb,r,⟨⟨_,k⟩⟩,α,σ,ha,hs,
    projected_bank B.axioms rb B.nat v.second.1 r.left (fun _ g => (r.project gb g).1) hs⟩⟩

theorem comparison_exists (B : Ground M l) (v : Levels M l a b c t) (D : Plain M a b c)
    (ho : O ∈ M) (hh : H ∈ M) : Nonempty (Comparison D O H) := by
  have u := B.space
  have z := B.transitive B.nat omega_zero
  have za := (cardinal_closed u v.first.1 v.first.2.1.1 v.first.2.1.2.1).1
  obtain ⟨P,k⟩ := stage_order u D.locked v.third.1 v.second.1 v.first.1 z ho hh
  obtain ⟨p⟩ := D.initial
  obtain ⟨R,r⟩ := product_exists P D.add u
  obtain ⟨σ,hs⟩ := project_right B.axioms D.reals B.nat omega_closed (u.prod v.second.1 B.nat) B.bits r
  obtain ⟨x,hx⟩ := stage_host B.axioms k v.second.1
  obtain ⟨y,hy⟩ := hx.lift B.axioms v.second.1 r.above
  have gb := (B.axioms.basic.checkFragment R).toGroundBase
  exact ⟨⟨P,R,k,⟨⟨_,stage_blank k za z p⟩⟩,r,x,y,σ,hx,hy,hs,
    projected_bank B.axioms D.reals B.nat v.second.1 r.right (fun _ g => (r.project gb g).2) hs⟩⟩

theorem same_reals (B : GroundZF M) {D : Plain M a b c} (C : Comparison D O H)
    {G : Set D.full.Conditions} {K : Set C.full.Conditions}
    (g : Generic D.full G) (k : Generic C.full K) (e : D.last.left G = C.ending.right K) :
    val D.full G D.σ = val C.full K C.σ := by
  have v := (D.last.project (B.basic.checkFragment D.full).toGroundBase g).1
  have u := (C.ending.project (B.basic.checkFragment C.full).toGroundBase k).2
  rw [coincide D.read D.name g v,coincide C.read D.name k u,e]


end IU1634.Internal

import IU1772StationsRead
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Chain (M N n t U T j F : ZFSet.{u}) (args : List ZFSet.{u}) :=
  IsFunc t U F ∧ Increasing F ∧ Continuous t F ∧ Hulls.History t U F ∧ Successors N t F ∧
  ∀ i ∈ t, ∀ y, pair i y ∈ F →
    ElementaryIn y U ∧ Hulls.Contains y args ∧ Below N y n ∧
      ∃ z ∈ t, Face t y z ∧ (∀ w ∈ t, TraceAt N t F i w ↔ w = z) ∧
        (¬LimitIndex i → part i U F ∈ y ∧ i ⊆ y ∧ pair j z ∈ T ∧ Cof M z n ∧ Cof N z n)

theorem read_chain (W : Space N) (um : U ∈ N) (ot : OrdinalSet t)
    (d : Adequate N n U R X) {args : List ZFSet.{u}} (params : Hulls.Contains X args)
    (row : ∀ z ∈ t, pair j z ∈ T → Cof M z n ∧ Cof N z n)
    (p : Governed t U F (Station N n t U R X T j)) : Chain M N n t U T j F args := by
  obtain ⟨s,l⟩ := successor_read W um ot p
  refine ⟨p.1,fun _ _ _ _ a b => growth p a b,continuous_read p,l,s,?_⟩
  intro i it y iy
  obtain ⟨yu,b,k,h,z,zt,q,r⟩ := p.2 _ it _ iy
  have m := W.down um (pair_mem_prod.mp (p.1.1 iy)).2
  refine ⟨d.2.2.2.2.2.2.2 _ yu k,fun _ w => k.1 (params _ w),b,z,zt,q,?_,?_⟩
  · intro w wt
    constructor
    · rintro ⟨a,_,ia,f⟩
      have eq := (p.1.2 i it).unique ia iy
      subst a
      exact ZFSet.ext fun x =>
        ⟨fun g => (q _ (ot.1 _ wt _ g)).mpr ((f _ (ot.1 _ wt _ g)).mp g),
         fun g => (f _ (ot.1 _ zt _ g)).mpr ((q _ (ot.1 _ zt _ g)).mp g)⟩
    rintro rfl
    exact ⟨y,m,iy,q⟩
  intro m
  obtain ⟨_,fy,is',_⟩ := h.2.resolve_left (fun k => m k.1)
  have a := r.resolve_left m
  exact ⟨fy,is',a,row _ zt a⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Stations
end

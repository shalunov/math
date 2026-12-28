import IU1772UniformitySatisfaction
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def Quality (N O C n t U X T j F : ZFSet.{u}) :=
  Governed t U F (Station N n t U ∅ X T j) ∧
  ∀ i ∈ t, ∀ y ∈ U, pair i y ∈ F → T ∈ y ∧ Internal N O C U y

theorem qualifies (W : Space N) (o : Digits O) (om : O ∈ N) (lang : Language N O C)
    (um : U ∈ N) (l : Governed t U F (Station N n t U R A T j)) (d : Adequate N n U R A)
    (s : X ⊆ A) (p : T ∈ A) : Quality N O C n t U X T j F := by
  refine ⟨⟨l.1,?_⟩,?_⟩
  · intro i it y e
    obtain ⟨u,b,m,q⟩ := l.2 i it y e
    exact ⟨u,b,⟨fun _ k => m.1 (s k),fun _ h => (notMem_empty _ h).elim⟩,q⟩
  intro i it y yu e
  obtain ⟨u,_,m,_⟩ := l.2 i it y e
  exact ⟨m.1 p,(internal_iff W o om um (W.down um yu) lang).mpr (d.2.2.2.2.2.2.2 y u m)⟩

theorem quality_chain (W : Space N) (o : Digits O) (om : O ∈ N) (lang : Language N O C)
    (um : U ∈ N) (ot : OrdinalSet t) (row : ∀ z ∈ t, pair j z ∈ T → Cof M z n ∧ Cof N z n)
    {args : List ZFSet.{u}} (args_iff : ∀ Y, Hulls.Contains Y args ↔ X ⊆ Y ∧ T ∈ Y)
    (p : Quality N O C n t U X T j F) : Chain M N n t U T j F args := by
  obtain ⟨g,good⟩ := p
  obtain ⟨s,l⟩ := successor_read W um ot g
  refine ⟨g.1,fun _ _ _ _ a b => growth g a b,continuous_read g,l,s,?_⟩
  intro i it y iy
  have yu := (pair_mem_prod.mp (g.1.1 iy)).2
  have ym := W.down um yu
  obtain ⟨_,b,m,h,z,zt,q,r⟩ := g.2 _ it _ iy
  obtain ⟨k,d⟩ := good _ it _ yu iy
  refine ⟨(internal_iff W o om um ym lang).mp d,(args_iff y).mpr ⟨m.1,k⟩,b,z,zt,q,?_,?_⟩
  · intro w wt
    constructor
    · rintro ⟨a,_,ia,f⟩
      have eq := (g.1.2 i it).unique ia iy
      subst a
      exact ZFSet.ext fun x =>
        ⟨fun v => (q _ (ot.1 _ wt _ v)).mpr ((f _ (ot.1 _ wt _ v)).mp v),
         fun v => (f _ (ot.1 _ zt _ v)).mpr ((q _ (ot.1 _ zt _ v)).mp v)⟩
    rintro rfl
    exact ⟨y,ym,iy,q⟩
  intro e
  obtain ⟨_,fy,is',_⟩ := h.2.resolve_left (fun k => e k.1)
  have a := r.resolve_left e
  exact ⟨fy,is',a,row _ zt a⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Uniformity
end

import IU1772PrefixGeneric
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {d l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable (d₁ : Iteration P n t e R B₀ V Γ)
include d₁

theorem reduction {im : i ∈ M} (jm : j ∈ M) (s : i ⊆ e)
    (oi : OrdinalSet i) (oj : OrdinalSet j) (sub : j ⊆ i)
    (h : pair a f ∈ (stage d₁ im).carrier) :
    Reduction (stage d₁ jm) (stage d₁ im) (pair a (trim j t f)) (pair a f) := by
  have p := restrict_stage d₁ s jm oj sub h
  have q := promote d₁ (im := im) s sub p
  have ha := (pair_mem_prod.mp (bounded d₁ h)).1
  refine ⟨p,(stage_order d₁ h q).mpr ⟨P.refl ⟨_,ha⟩,fun _ u => (mem_inter.mp u).1⟩,?_,?_⟩
  · intro r hr le
    obtain ⟨b,_,g,_,rfl⟩ := mem_prod.mp (bounded d₁ hr)
    obtain ⟨l,u⟩ := (stage_order d₁ h (promote d₁ s sub hr)).mp le
    have v := ((stage_iff d₁ jm (fun _ k => s (sub k))).mp hr).2.2.1
    exact (stage_order d₁ p hr).mpr ⟨l,fun _ k => mem_inter.mpr ⟨u k,v k⟩⟩
  · intro r hr le
    obtain ⟨b,_,g,_,rfl⟩ := mem_prod.mp (bounded d₁ hr)
    obtain ⟨l,u⟩ := (stage_order d₁ hr p).mp le
    obtain ⟨v,k,_⟩ := lift d₁ s oi sub h hr l u
    have hb := (pair_mem_prod.mp (bounded d₁ hr)).1
    exact ⟨_,v,k,(stage_order d₁ v (promote d₁ s sub hr)).mpr
      ⟨P.refl ⟨_,hb⟩,fun _ k => mem_union.mpr (.inr k)⟩⟩

theorem generic {im : i ∈ M} (jm : j ∈ M) (s : i ⊆ e)
    (oi : OrdinalSet i) (oj : OrdinalSet j) (sub : j ⊆ i)
    {G : Set (stage d₁ im).Conditions} (gen : Generic (stage d₁ im) G) :
    Generic (stage d₁ jm) (trace (stage d₁ jm) (stage d₁ im) G) := by
  have inc : (stage d₁ jm).carrier ⊆ (stage d₁ im).carrier := by
    intro p h
    obtain ⟨a,_,f,_,rfl⟩ := mem_prod.mp (bounded d₁ h)
    exact promote d₁ s sub h
  refine complete_generic d₁.space _ _ inc ?_ ?_ gen
  · intro p h
    obtain ⟨a,x,b,y,rfl,l⟩ := mem_pairSep.mp h
    exact rel_pair.mpr ⟨inc x,inc y,l⟩
  · intro p h
    obtain ⟨a,_,f,_,rfl⟩ := mem_prod.mp (bounded d₁ h)
    exact ⟨_,reduction d₁ jm s oi oj sub h⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Prefix
end

import IU1772NumbersRows
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}

theorem transfer (B : GroundZF M) (g : Generic P G) (V : Space N) (sub : M ⊆ N)
    (gs : filterSet P G ∈ N) (am : A ∈ M) (xg : X ∈ extension P G) (s : X ⊆ A) : X ∈ N := by
  obtain ⟨K,m,k,l⟩ := reading P B g am xg
  obtain ⟨Y,u,y,r⟩ := reader_exists V (sub am) gs (sub m)
  suffices X = Y from this.symm ▸ u
  refine Relative.Reads.unique s y ?_ r
  intro a h
  rw [l _ h]
  constructor
  · rintro ⟨p,z,v⟩
    exact ⟨_,(mem_filterSet P G p).mpr z,v⟩
  · rintro ⟨p,z,v⟩
    have w := (pair_mem_prod.mp (k v)).2
    exact ⟨⟨p,w⟩,(mem_filterSet P G ⟨p,w⟩).mp z,v⟩

variable (W : Space M) (P Q : InternalForcing M)
    (d : Iteration (together W P Q) n t e R B₀ V Γ) (im : i ∈ M)
local notation "Q₁" => Prefix.stage d im
local notation "F₁" => Fusion.Quotient.graph M (InternalForcing.carrier Q₁) (InternalForcing.carrier P)
variable {H : Set (Prefix.stage d im).Conditions}
local notation "Ga" => baseFilter (together W P Q) Q₁ H
local notation "Gp" => front W P Q Ga
theorem front_mem (B : GroundZF M) (g : Generic Q₁ H) : filterSet P Gp ∈ extension Q₁ H := by
  have sub := ground_subset_extension Q₁ (B.basic.checkFragment Q₁) g
  have z := filterSet_mem_extension Q₁ (B.basic.checkFragment Q₁) g
  have m := collect_mem (generic_space B g) (sub P.carrier_mem) z
    (sub (graph_mem W (Q₁).carrier_mem P.carrier_mem))
  suffices filterSet P Gp = collect P.carrier (filterSet Q₁ H) F₁ from this.symm ▸ m
  ext x
  rw [filterSet,mem_range,collect_iff]
  constructor
  · rintro ⟨⟨p,b,l,a,⟨q,h,f,k⟩,r⟩,rfl⟩
    exact ⟨p.property,_,(mem_filterSet Q₁ H q).mpr h,
      (projects_iff W P Q d im (p := p) (q := q)).mpr ⟨b,l,f,by rw [k,r]⟩⟩
  rintro ⟨s,y,v,z⟩
  obtain ⟨q,rfl⟩ := mem_range.mp v
  let p : P.Conditions := ⟨x,s⟩
  exact ⟨⟨p,over_front W P Q d im q.property (p := p) z⟩,rfl⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Numbers
end

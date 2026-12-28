import IU1772QuotientMeet
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Quotient
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (P Q : InternalForcing M) (B : GroundZF M) (fm : F ∈ M)
    {G : Set P.Conditions} (g : Generic P G) {H : Set Q.Conditions}
local notation "D₀" => slice P Q B fm g
local notation "H₀" => rest P Q B fm g H
local notation "back₀" => back P Q B fm g
local notation "ord₀" => order P Q B fm g
local notation "mem₀" => member P Q B fm g
theorem factor (gen : Generic Q H) (proj : Projects P Q F H G) :
    Generic D₀ H₀ ∧ (∀ x, val D₀ H₀ x = val Q H x) ∧
      ∀ A ∈ M, Thin.Reads D₀ H₀ (extension Q H) A := by
  have hf (p : Q.Conditions) (hp : p ∈ H) : p.val ∈ (D₀).carrier :=
    (mem₀).mpr ⟨p.property,proj.1 p hp⟩
  refine ⟨?_,?_,?_⟩
  · constructor
    · obtain ⟨q,l⟩ := gen.nonempty
      exact ⟨⟨_,hf q l⟩,l⟩
    · intro p q l u
      obtain ⟨r,k,a,b⟩ := gen.directed (show back₀ p ∈ H from l) (show back₀ q ∈ H from u)
      exact ⟨⟨_,hf r k⟩,k,(ord₀).mpr a,(ord₀).mpr b⟩
    · intro p q l u
      exact gen.upward (show back₀ p ∈ H from l) ((ord₀).mp u)
    exact fun {_} m _ => meets P Q B fm g gen proj m
  · exact val_restrict (P := D₀) (Q := Q) (G := H₀) (H := H)
      (fun p l => ⟨back₀ p,l,rfl⟩) (fun q l => ⟨⟨_,hf q l⟩,l,rfl⟩)
  intro A am X xm
  obtain ⟨Y,ym,_,l⟩ := reading Q B gen am xm
  refine ⟨_,ground_subset_extension P (B.basic.checkFragment P) g ym,?_⟩
  intro x h
  rw [l x h]
  exact ⟨fun ⟨p,k,w⟩ => ⟨⟨_,hf p k⟩,k,w⟩,fun ⟨q,k,w⟩ => ⟨back₀ q,k,w⟩⟩

theorem regular (gen : Generic Q H) (proj : Projects P Q F H G)
    (rt : Regular (extension P G) t) (tm : t ∈ M) (nt : n ∈ t) (dn : D ∈ n)
    (ix : Indexed (extension P G) Q.carrier) (cc : ChainCondition D₀ t) :
    Regular (extension Q H) t := by
  obtain ⟨r,_,read⟩ := factor P Q B fm g gen proj
  have W := generic_space B g
  have m := ground_subset_extension P (B.basic.checkFragment P) g tm
  have v := ground_subset_extension Q (B.basic.checkFragment Q) gen tm
  have id := Indexed.sub W ix (D₀).carrier_mem (fun _ k => ((mem₀).mp k).1)
  have b := bounds_of_cc W (high_index W m rt nt dn) rt nt dn id cc
  exact remains_regular W (generic_space B gen) m v rt nt dn b r
    (read _ ((ground_space P B).prod tm tm))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Quotient
end

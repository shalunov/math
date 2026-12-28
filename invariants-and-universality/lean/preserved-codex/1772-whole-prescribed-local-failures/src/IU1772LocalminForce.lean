import IU1772LocalminOne
import IU1772Relative
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Localmin
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P : InternalForcing M} {G : Set P.Conditions}

theorem for_one (B : GroundZF M) (ht : t ∈ M) (g : Generic P G)
    {H : Code P} (u : Universal (extension P G) t (H.get G)) :
    let b := singleton_mem (ground_space P B) (empty_mem (ground_space P B) ht)
    let T := Code.old B P ht
    let I := Code.old B P b
    Minimum (extension P G) .unrestricted t {∅} ∧
    CodedMinimum B G .unrestricted T I ∧
    ∃ p ∈ G, Force P p (Code.args T I) (minCode (ground_space P B) .unrestricted) := by
  intro b T I
  have sub := ground_subset_extension P (B.basic.checkFragment P) g
  have m := minimum_one (generic_space B g) (sub ht) (H.mem G) (sub b) unit u
  have q : Minimum (extension P G) .unrestricted (T.get G) (I.get G) := by
    rw [Code.old_get B ht g,Code.old_get B b g]
    exact m
  exact ⟨m,(coded_minimum B g _ T I).mp q,(forced_minimum B g _ T I).mp q⟩

theorem read_all {G : Set P.Conditions} (H : Code P)
    (s : Simple t (H.get G))
    (r : ∀ A : Code P, Simple t (A.get G) →
      ∃ Z : Code P, Relative.Induced (extension P G) t (A.get G) t (H.get G) (Z.get G)) :
    Universal (extension P G) t (H.get G) := by
  refine ⟨s,?_⟩
  intro X xm h
  obtain ⟨A,rfl⟩ := code_exists xm
  obtain ⟨Z,p⟩ := r A h
  exact ⟨_,Z.mem G,p⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Localmin
end

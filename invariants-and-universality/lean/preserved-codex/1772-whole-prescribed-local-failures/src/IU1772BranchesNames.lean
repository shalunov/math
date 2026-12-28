import IU1772BranchesValue
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 900000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Branches
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable {P : InternalForcing M} {G : Set P.Conditions}
variable {v : Nat → ZFSet.{u}} {φ : Sentence} (W : Space M) (B : GroundZF M)
include B in
theorem rows (col : CollectionZF M) (tm : t ∈ M) (hv : Names P v) (φ : Sentence) :
    ∃ F : Code P, IndexedName W P.carrier P.orderCode v φ t F.raw ∧
    ∀ G : Set P.Conditions, Generic P G → ∀ X ∈ extension P G, ∀ U,
      IsFunc t U X →
      (∀ i ∈ t, ∀ z ∈ extension P G,
        Holds (extension P G) (push z (push i (readArgs P G v))) φ ↔
          ∃ y ∈ U, z = pair i y ∧ z ∈ X) → F.get G = X := by
  obtain ⟨F,m,h⟩ := indexed_exists W B col tm hv φ
  exact ⟨indexed W B m h,h,fun _ g _ a _ k r => value W B tm hv m h g a k r⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Branches
end

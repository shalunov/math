import IU1772CaptureLocate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 6000000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Capture
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem unique (Q : InternalForcing M) {G : Set Q.Conditions} (o : OrdinalSet t)
    (a : Decodes Q t K G A) (b : Decodes Q t K G X) : A = X := by
  have l {x y} (hx : x ∈ t) (hy : y ∈ t) (s : x ∈ y) :
      pair x y ∈ A ↔ pair x y ∈ X :=
    (a.2 x hx y hy s).trans (b.2 x hx y hy s).symm
  have v {x y} (hx : x ∈ t) (hy : y ∈ t) : pair x y ∈ A ↔ pair x y ∈ X := by
    rcases o.2.2 _ hx _ hy with s|rfl|s
    · exact l hx hy s
    · exact iff_of_false (a.1.2 _ hx).1 (b.1.2 _ hx).1
    · exact ((a.1.2 _ hx).2 _ hy).trans ((l hy hx s).trans ((b.1.2 _ hx).2 _ hy).symm)
  apply ZFSet.ext
  intro z
  constructor
  · intro p
    obtain ⟨_,h,_,k,rfl⟩ := a.1.1 _ p
    exact (v h k).mp p
  · intro p
    obtain ⟨_,h,_,k,rfl⟩ := b.1.1 _ p
    exact (v h k).mpr p

end MixedBV.Ground.Relative.Native.Signed.Fusion.Capture
end

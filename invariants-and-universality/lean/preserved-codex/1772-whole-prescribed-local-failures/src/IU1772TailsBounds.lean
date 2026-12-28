import IU1772TailsCoordinates
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tails
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def Lower (M I F U A R i x : ZFSet.{u}) :=
  pair i x ∈ A ∧ ∀ k ∈ I, ∀ p ∈ M, pair k p ∈ F →
    ∀ y ∈ U, pair i y ∈ p → AtLe R i x y

variable (b₀ : Bank M D U A R) (hi : i ∈ D)
include b₀ in
theorem lower_mem (im : I ∈ M) (fm : F ∈ M) :
    pairSep (Lower M I F U A R) D U ∈ M := by
  have W := b₀.space
  have v := (((two b₀.allowed b₀.leBank).cons b₀.res).cons fm).cons im
  exact relation W b₀.dom b₀.res v _ ((Test.edge W Slot.new.up Slot.new
    (parameter v 3).up.up).and (Test.every W (parameter v 0).up.up
      (((Test.edge W Slot.new.up Slot.new (parameter v 1).up.up.up.up).imp
        (Test.every W (parameter v 2).up.up.up.up
          ((Test.edge W Slot.new.up.up.up.up Slot.new Slot.new.up).imp
            (atTest W (parameter v 4).up.up.up.up.up Slot.new.up.up.up.up
              Slot.new.up.up.up Slot.new)))).all)))

theorem lower_iff (v : El I → b₀.forcing.Conditions)
    (ev : ∀ k : El I, ∀ z, pair k.val z ∈ F ↔ z = (v k).val)
    (x : (b₀.site hi).Conditions) :
    Lower M I F U A R i x.val ↔ ∀ k, (b₀.site hi).le x (b₀.read hi (v k)) := by
  constructor
  · intro l k
    exact (b₀.site_le hi).mpr (l.2 _ k.property _ (b₀.space.down b₀.forcing.carrier_mem
      (v k).property) ((ev k _).mpr rfl) _ (fiber_iff.mp (b₀.read hi (v k)).property).1
      (b₀.read_edge hi (v k)))
  intro l
  refine ⟨(fiber_iff.mp x.property).2,?_⟩
  intro a ha p _ m y _ k
  let u : El I := ⟨a,ha⟩
  rw [(ev u _).mp m] at k
  rw [((b₀.carrier_read.mp (v u).property).2.1.2 _ hi).unique k (b₀.read_edge hi (v u))]
  exact (b₀.site_le hi).mp (l u)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tails
end

import IU1772RectanglesCofinal
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Rectangles
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
variable (b₀ : Bank M D U A R) (hi : i ∈ D) (im : i ∈ M) (s : i ⊆ D)
    (sm : insert i i ∈ M) (inc : insert i i ⊆ D) (P : InternalForcing M)
    {G : Set b₀.forcing.Conditions}
local notation "Q₀" => Bank.left b₀ sm inc
local notation "H₀" => Bank.left b₀ im s
local notation "Gq" => Bank.project b₀ sm inc '' G
local notation "Gh" => Bank.project b₀ im s '' G
local notation "Gp" => MixedBank.projection b₀ hi P j G
variable (B : GroundZF M)
include B in
theorem site_filter (g : Generic b₀.forcing G) (jm : j ∈ M) :
    filterSet P Gp ∈ extension b₀.forcing G := by
  let Z := pairSep (fun p q => pair i (pair j p) ∈ q) P.carrier b₀.forcing.carrier
  have v := two (b₀.space.down b₀.dom hi) jm
  have m : Z ∈ M := relation b₀.space P.carrier_mem b₀.forcing.carrier_mem v _
    (markTest b₀.space (parameter v 0).up.up (parameter v 1).up.up Slot.new.up Slot.new)
  obtain ⟨x,r⟩ := reify b₀.forcing B P.carrier_mem m rel_sub
  suffices x.get G = filterSet P Gp from this ▸ x.mem G
  apply ZFSet.ext
  intro y
  rw [r g]
  constructor
  · rintro ⟨p,u,k⟩
    obtain ⟨t,_,e⟩ := rel_pair.mp k
    exact (mem_filterSet P _ ⟨y,t⟩).mpr ((projection_iff b₀ hi P).mpr ⟨p,u,e⟩)
  intro k
  rw [filterSet,mem_range] at k
  obtain ⟨z,rfl⟩ := k
  obtain ⟨p,u,e⟩ := (projection_iff b₀ hi P).mp z.property
  exact ⟨p,u,rel_pair.mpr ⟨z.val.property,p.property,e⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Rectangles
end

import IU1772CompactExact
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def lowCarrier (C Z : ZFSet.{u}) := ZFSet.sep (fun a => Under a Z) C

variable (W : Space N) (Q : InternalForcing N) (zm : Z ∈ N)
local notation "C₁" => InternalForcing.carrier Q
local notation "O₁" => InternalForcing.orderCode Q
local notation "C₂" => lowCarrier C₁ Z

def lowOrder (W : Space N) (Q : InternalForcing N) (zm : Z ∈ N) : InternalForcing N := by
  have tr : Transitive N := fun _ h _ k => W.down h k
  have m : lowCarrier Q.carrier Z ∈ N := sep_mem W Q.carrier_mem (two zm zm) _
    (underTest tr input (parameter (two zm zm) 0))
  have sub : lowCarrier Q.carrier Z ⊆ Q.carrier := fun _ l => (mem_sep.mp l).1
  exact internal W m (fun p q => pair p q ∈ Q.orderCode)
    (relation W m m (two Q.order_mem zm) _ (Test.edge W Slot.new.up Slot.new
      (parameter (two Q.order_mem zm) 0).up.up))
    (fun _ k => Q.refl ⟨_,sub k⟩)
    (fun _ k _ l _ u => Q.trans (p := ⟨_,sub k⟩) (q := ⟨_,sub l⟩) (r := ⟨_,sub u⟩))

local notation "L₀" => lowOrder W Q zm
theorem low_mem (p : ZFSet.{u}) : p ∈ (L₀).carrier ↔ p ∈ C₁ ∧ Under p Z := by
  change p ∈ ZFSet.sep (fun a => Under a Z) C₁ ↔ _
  exact mem_sep

theorem low_le (p q : (L₀).Conditions) :
    (L₀).le p q ↔ pair p.val q.val ∈ O₁ :=
  rel_pair.trans ((and_iff_right p.property).trans (and_iff_right q.property))

def old (p : (L₀).Conditions) : Q.Conditions := ⟨p.val,((low_mem W Q zm _).mp p.property).1⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Compact
end

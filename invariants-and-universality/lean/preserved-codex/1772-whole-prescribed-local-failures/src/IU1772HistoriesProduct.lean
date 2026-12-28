import IU1772HistoriesHost
import IU1772HistoriesWidth
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Histories
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable (d₀ : Data M D L V T E J X Y) (om : O ∈ M) (o : Digits O)
local notation "φ" => StationCode.code (Data.space d₀) om o
local notation "Allowed" => Data.choices M D L V T E X Y
local notation "Ord₀" => Data.ordering M D L V T E X Y
local notation "Res" => reservoir X Y
local notation "Fam" => Family (Data.space d₀) φ (D \ S) L V T E Res Allowed Ord₀ O A
local notation "Pool" => SiteFamily.pool X Y Ξ
local notation "V₁" => rangeSet D Res Pool
local notation "Y₁" => domain M D Res Allowed S F Pool
local notation "Z₁" => order M D Res Ord₀ S F Pool
variable (B : GroundZF M)
variable (am : A ∈ M) (ol : O ⊆ L)
    (lang : ∀ N : ZFSet.{u}, Space N → M ⊆ N → Language N O A)

include B am ol lang in
theorem away_successors (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) (z : CollectionZF M) :
    let N := extension b₀.forcing G
    ∀ r ∈ N, Infinite N r → ¬ RangeAt D T r →
      (∃ H ∈ N, Universal N r H) ∧ Minimum N .unrestricted r {∅} := by
  intro N r rm ir avoid
  have W := d₀.space
  have U := generic_space B g
  have inc := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  obtain ⟨p,_,arith,_⟩ := full_preservation d₀ om o B am ol lang h b₀ sr f g z
  have rg := no_new_ordinals (height b₀.forcing B z) rm ir.1.1
  have ig : Infinite M r := ⟨(p.1 _ rg).mpr ir.1,ir.2⟩
  have sq := lift_injection inc (infinite_square W h om o rg ig)
  have t := p.jump W inc h.bound d₀.table.tau
  have nr := narrow U rm ir sq o (exception_free U rm ir arith t avoid d₀.scale.1.1)
  obtain ⟨x,xm,_,ix,_,_,b⟩ := (ground_heads d₀ om o B h b₀ sr f).1
  have hp := indexed_below W (self_index W xm ix) b₀.forcing.carrier_mem b
  obtain ⟨Y,py⟩ := U.power rm
  obtain ⟨C,pc⟩ := U.power (U.prod py.1 rm)
  have idx := names_index B h hp g p rg ig py pc
  obtain ⟨H,hm,u⟩ := universal U rm ir sq py pc idx nr
  exact ⟨⟨_,hm,u⟩,minimum_one U rm hm (singleton_mem U (empty_mem U rm)) unit u⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Histories
end

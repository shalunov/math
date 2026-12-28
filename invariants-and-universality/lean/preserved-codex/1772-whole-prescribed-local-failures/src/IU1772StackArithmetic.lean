import IU1772StackFault
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps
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
include B in
theorem arithmetic_iff (h : Hyp M D L) (b₀ : Bank M D V₁ Y₁ Z₁)
    (sr : Pow M (prod L (prod L L)) Ξ) (f : Fam F)
    {G : Set b₀.forcing.Conditions} (g : Generic b₀.forcing G) (z : CollectionZF M) :
    let N := extension b₀.forcing G
    ArithmeticPart N D V ↔ Preserves M N := by
  intro N
  have inc := ground_subset_extension b₀.forcing (B.basic.checkFragment b₀.forcing) g
  constructor
  · intro a
    apply (regular_iff d₀ om o B h b₀ sr f g).mpr
    intro r rm rr
    rcases reg_or_drop (generic_space B g) (inc rm) rr.1.1 with l|⟨I,v⟩
    · exact l
    obtain ⟨i,hi,n,t,e,l,_,rfl,_⟩ := drop_exact d₀ om o B h b₀ sr f g rm rr v
    have inf := (hit d₀ om o B h b₀ sr f g (r := n) ⟨i,hi,l.2.2.2.1⟩).2.1
    exact necessary d₀ om o hi l B h b₀ sr f g (a _ (inc (d₀.space.down d₀.bound l.1)) inf)
  intro p r rm ir
  by_cases k : RangeAt D V r
  · obtain ⟨_,_,_,t,tm,e,em,nt,te,_,v⟩ := hit d₀ om o B h b₀ sr f g k
    exact ⟨t,inc tm,(p.next d₀.space.down tm).mp nt,fun _ =>
      ⟨e,inc em,(p.next d₀.space.down em).mp te,v.1⟩,fun u => (u k).elim⟩
  obtain ⟨s,sm,_,_,nx,w⟩ := away d₀ om o B h b₀ sr f g z rm ir k
  exact ⟨s,inc sm,nx,fun x => (k x).elim,fun _ => w⟩

theorem display_arithmetic (p : Display N D V J) : ArithmeticPart N D V := by
  obtain ⟨_,_,_,all⟩ := p
  intro r rm ir
  obtain ⟨s,sm,nx,v,w,_⟩ := (all _ rm).1 ir
  exact ⟨s,sm,nx,v,w⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Stack
end

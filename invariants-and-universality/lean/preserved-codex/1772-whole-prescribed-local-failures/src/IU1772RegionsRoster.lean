import IU1772RegionsOrdinals
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Regions
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

def recoveries (P : InternalForcing M) (X Y F K : ZFSet.{u}) :=
  pairSep (fun a p => Field a fun x y => derive P.carrier P.orderCode Y F K x y p)
    (prod X Y) P.carrier

variable {P : InternalForcing M} {G : Set P.Conditions}
theorem recoveries_pair : pair (pair x y) p ∈ recoveries P X Y F K ↔
    (x ∈ X ∧ y ∈ Y) ∧ p ∈ P.carrier ∧ derive P.carrier P.orderCode Y F K x y p := by
  simp only [recoveries,rel_pair,pair_mem_prod,field_pair]

theorem recoveries_mem (W : Space M) (xm : X ∈ M) (ym : Y ∈ M) (fm : F ∈ M) (km : K ∈ M) :
    recoveries P X Y F K ∈ M := by
  let v := (((two P.carrier_mem P.order_mem).cons ym).cons fm).cons km
  exact relation W (W.prod xm ym) P.carrier_mem v _
    (fieldTest (fun _ l _ q => W.down l q) Slot.new.up
      (fun (a : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) x y =>
        derive P.carrier P.orderCode Y F K x y a.1)
      (deriveTest W (parameter v 3).up.up.up.up (parameter v 4).up.up.up.up
        (parameter v 2).up.up.up.up (parameter v 1).up.up.up.up (parameter v 0).up.up.up.up
        Slot.new.up Slot.new Slot.new.up.up))

def Confined (P : InternalForcing M) (e X K R : ZFSet.{u}) :=
  ∀ x ∈ X, ∀ p : P.Conditions, pair x p.val ∈ K → ∀ j ∈ e, Flips.Active j p.val → j ∈ R

theorem recoveries_support :
    Confined P e (prod X Y) (recoveries P X Y F K) (region e P.carrier X K) := by
  intro a l p h j je k
  obtain ⟨x,hx,y,_,rfl⟩ := mem_prod.mp l
  exact active_region je p.property hx (recoveries_pair.mp h).2.2.1 k

theorem recoveries_seen (h : x ∈ X) (k : y ∈ Y) :
    Flips.Seen P G (recoveries P X Y F K) (pair x y) ↔ Occurs P G Y F K x y :=
  exists_congr fun (p : P.Conditions) => and_congr_right fun _ =>
    recoveries_pair.trans ((and_iff_right ⟨h,k⟩).trans (and_iff_right p.property))

variable (d₀ : Data M D L V T E J X Y) (hi : i ∈ D) (lbl : Labels L V T E i n t e)
local notation "P₀" => Bank.site (Data.bank d₀) hi
local notation "U₀" => upper d₀ lbl
variable {G : Set (Bank.site (Data.bank d₀) hi).Conditions} (gen : Generic (Bank.site (Data.bank d₀) hi) G)
local notation "G₀" => upperFilter P₀ U₀ G
local notation "N₀" => extension U₀ G₀
local notation "N₁" => extension P₀ G
variable (B : GroundZF M)
local notation "gu₀" => upper_generic d₀ hi lbl gen
local notation "Q₀" => Thin.quotient P₀ U₀ B gu₀
local notation "H₀" => Thin.residual P₀ U₀ B gu₀ G
local notation "ori" => Thin.original P₀ U₀ B gu₀
local notation "F₀" => filterSet U₀ G₀

include gen B in
theorem upper_next (h : Hyp M D L) (c : Capacity M n t e) : Next N₀ n t := by
  have tm := c.lower.tm
  have r := c.upper.reg
  have sub := ground_subset_extension U₀ (B.basic.checkFragment U₀) gu₀
  have sh := no_short B tm r.1.1 (top_index d₀ lbl h) (top_closed d₀ lbl h hi) gu₀
  exact true_next B gu₀ (d₀.true_labels hi lbl).2.2.1
    (same_regular (generic_space B gu₀) sub sh tm r).1
end MixedBV.Ground.Relative.Native.Signed.Fusion.Regions
end

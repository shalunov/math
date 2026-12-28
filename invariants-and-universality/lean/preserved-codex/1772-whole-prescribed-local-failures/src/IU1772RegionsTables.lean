import IU1772RegionsRoster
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
theorem bound (c : Capacity M n t e) (ac : Indexing N₀)
    (rm : r ∈ M) (sq : Below M (prod r r) r) (nr : Below M n r)
    (xm : A ∈ M) (xr : Below M A r) (km : K ∈ N₀)
    (small : ∀ a ∈ A, Below N₀ (payload (Q₀).carrier K a) n) :
    region e (Q₀).carrier A K ∈ N₀ ∧ Below N₀ (region e (Q₀).carrier A K) r := by
  have W := generic_space B gu₀
  have sub := ground_subset_extension U₀ (B.basic.checkFragment U₀) gu₀
  have v := lift_injection sub nr
  have m := (Q₀).carrier_mem
  have x := sub xm
  have u := sub rm
  have b := sub c.upper.tm
  exact ⟨region_mem W b m x km,
    region_bound W ac b m u (lift_injection sub sq) x (lift_injection sub xr) km
      (fun _ k => compose_injections W (payload_mem' W m km (W.down x k)) (sub c.lower.idx.1)
        u (small _ k) v) (conditions d₀ hi lbl gen B c v u)⟩

theorem bits (h : Hyp M D L) (c : Capacity M n t e) (ac : Indexing N₀)
    (xm : A ∈ M) (xt : Below M A t) (fm : F ∈ N₁) :
    ∃ K ∈ N₀, ∃ R ∈ N₀, Below N₀ R t ∧ Confined Q₀ e A K R ∧
      ∀ x ∈ A, x ∈ F ↔ Flips.Seen Q₀ H₀ K x := by
  have W := generic_space B gu₀
  have sub := ground_subset_extension U₀ (B.basic.checkFragment U₀) gu₀
  have nt := upper_next d₀ hi lbl gen B h c
  have cc := (fiber_cc d₀ hi lbl gen B h).1
  obtain ⟨Z,m,y⟩ := presentation d₀ hi lbl gen B xm _ fm
  obtain ⟨K,km,b,_,r⟩ := compress_cells W ac (sub c.lower.tm) nt cc (sub xm) m
  have a := identity_below d₀.space c.lower.idx.1 (c.upper.reg.1.1.1 _ c.lower.nt)
  obtain ⟨u,w⟩ := bound d₀ hi lbl gen B c ac c.lower.tm c.upper.sq a xm xt km b
  exact ⟨_,km,_,u,w,fun _ k p l _ je act => active_region je p.property k l act,
    fun _ k => (y _ k).trans (r _ (residual_generic d₀ hi lbl gen B) _ k).symm⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Regions
end

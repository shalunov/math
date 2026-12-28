import IU1772RegionsTables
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
theorem probes (h : Hyp M D L) (c : Capacity M n t e) (ac : Indexing N₀)
    (xm : A ∈ M) (xn : Below M A n) (ym : U ∈ M) (fm : F ∈ N₁) :
    ∃ K ∈ N₀, ∃ R ∈ N₀, Below N₀ R n ∧ Confined Q₀ e (prod A U) K R ∧
      ∀ x ∈ A, (∀ y ∈ U, Flips.Seen Q₀ H₀ K (pair x y) → pair x y ∈ F) ∧
        ((∃ y ∈ U, pair x y ∈ F) → ∃ y ∈ U, Flips.Seen Q₀ H₀ K (pair x y)) := by
  have W := generic_space B gu₀
  have sub := ground_subset_extension U₀ (B.basic.checkFragment U₀) gu₀
  have nt := upper_next d₀ hi lbl gen B h c
  have cc := (fiber_cc d₀ hi lbl gen B h).1
  have g := residual_generic d₀ hi lbl gen B
  obtain ⟨Z,m,y⟩ := presentation d₀ hi lbl gen B (d₀.space.prod xm ym) _ fm
  obtain ⟨K,km,b,r⟩ := compress_values W ac (sub c.lower.tm) nt cc (sub xm) (sub ym) m g
  have nm := c.lower.idx.1
  obtain ⟨u,w⟩ := bound d₀ hi lbl gen B c ac nm c.lower.sq
    (identity_below d₀.space nm (fun _ l => l)) xm xn km b
  refine ⟨_,recoveries_mem (P := Q₀) W (sub xm) (sub ym) m km,_,u,w,recoveries_support,?_⟩
  intro x k
  constructor
  · intro z l p
    exact (y _ (pair_mem_prod.mpr ⟨k,l⟩)).mpr (recover_value g ((recoveries_seen k l).mp p))
  rintro ⟨z,l,p⟩
  obtain ⟨v,d,a⟩ := r _ k ⟨_,l,(y _ (pair_mem_prod.mpr ⟨k,l⟩)).mp p⟩
  exact ⟨_,d,(recoveries_seen k d).mpr a⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Regions
end

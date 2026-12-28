import IU1772DecodingDescent
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Decoding
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words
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
theorem conflict (h : Hyp M D L) (c : Capacity M n t e) (je : j ∈ e) (j₀ : Eligible n F₀ j)
    (cm : C ∈ M) (om : O ∈ M) (ac : a ∈ C) (xt : x ∈ t)
    (km : K ∈ N₀) (lm : Z ∈ N₀)
    (r : Confined Q₀ e (prod (prod t t) C) K R)
    (v : Confined Q₀ e (prod (prod n C) t) Z U) (jr : j ∉ R) (ju : j ∉ U)
    (host : ∀ w ∈ prod (prod t t) C, w ∈ H ↔ Flips.Seen Q₀ H₀ K w)
    (probe : ∀ w ∈ prod n C, ∀ y ∈ t, pair w y ∈ F ↔ Flips.Seen Q₀ H₀ Z (pair w y))
    (law : ∀ z ∈ n, Word Q₀ H₀ j z ↔ ∃ r ∈ C, pair r a ∈ O ∧ Joint C O t H F x z r) :
    False := by
  have W := generic_space B gu₀
  have sub := ground_subset_extension U₀ (B.basic.checkFragment U₀) gu₀
  have m := answer_mem Q₀ W (sub cm) (sub om) km lm (sub c.lower.tm)
    (sub (d₀.space.down c.lower.tm xt)) (sub (d₀.space.down cm ac)) (sub c.lower.idx.1)
  have st := answer_stable (O := O) (c := a) r v xt je jr ju
    (fun _ p w => active_write d₀ hi lbl gen B p w)
  apply omitted_row d₀ hi lbl gen B h c je j₀ m st
  intro z zn
  rw [law _ zn,answer_seen (residual_generic d₀ hi lbl gen B) zn]
  constructor
  · rintro ⟨r,m,b,p,k,q,u,y,l,d,f,a,w⟩
    have i₁ := pair_mem_prod.mpr (And.intro (pair_mem_prod.mpr (And.intro xt l)) k)
    exact ⟨_,m,b,_,k,_,u,_,l,d,f,(host _ i₁).mp a,(probe _ (pair_mem_prod.mpr ⟨zn,u⟩) _ l).mp w⟩
  rintro ⟨r,m,b,p,k,q,u,y,l,d,f,a,w⟩
  have i₁ := pair_mem_prod.mpr (And.intro (pair_mem_prod.mpr (And.intro xt l)) k)
  exact ⟨_,m,b,_,k,_,u,_,l,d,f,(host _ i₁).mpr a,(probe _ (pair_mem_prod.mpr ⟨zn,u⟩) _ l).mpr w⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Decoding
end

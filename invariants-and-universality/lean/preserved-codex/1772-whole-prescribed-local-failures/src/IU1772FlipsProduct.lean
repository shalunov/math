import IU1772FlipsPlenty
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Flips
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families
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
theorem omitted_row (h : Hyp M D L) (c : Capacity M n t e) (je : j ∈ e)
    (j₀ : Eligible n F₀ j) (km : K ∈ N₀) (st : Insensitive Q₀ K n j) :
    ¬ ∀ z ∈ n, Word Q₀ H₀ j z ↔ Seen Q₀ H₀ K z := by
  intro eq
  have W := generic_space B gu₀
  have sub := ground_subset_extension U₀ (B.basic.checkFragment U₀) gu₀
  have nm := sub c.lower.idx.1
  have wm := column_mem W (Q₀).carrier_mem nm (W.down (sub c.upper.tm) je)
  have g := Thin.residual_generic d₀ hi lbl gen B
  obtain ⟨p,_,l⟩ := no_clash W g wm km nm (fun z zn => (column_seen zn).trans (eq z zn))
  obtain ⟨k,ke,ne,out,k₀⟩ := partner d₀ hi lbl gen B c p je
  obtain ⟨z,zn,np,q,qp,wj,wk⟩ := plant d₀ hi lbl gen B h c p je ke j₀ k₀ ne out
  have more : ¬ Neg (Q₀).carrier (Q₀).orderCode K z q.val :=
    fun d => l q qp ⟨z,zn,.inl ⟨pos d₀ hi lbl gen B zn wj,d⟩⟩
  obtain ⟨s,sq,hit⟩ := positive_extension (P := Q₀) (p := q) more
  have jm := writes_mono d₀ hi lbl gen B sq wj
  have kk := writes_mono d₀ hi lbl gen B sq wk
  obtain ⟨r,rn,rr⟩ := reverse_bit d₀ hi lbl gen B s je (c.upper.reg.1.1.1 _ c.lower.nt _ zn)
    jm kk ne
  exact l r (rr p ((Q₀).trans sq qp) np)
    ⟨z,zn,.inr ⟨st z zn s r rr hit,neg d₀ hi lbl gen B rn⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Flips
end

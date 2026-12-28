import IU1772FlipsPair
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

theorem plant (h : Hyp M D L) (c : Capacity M n t e) (p : (Q₀).Conditions)
    (je : j ∈ e) (ke : k ∈ e) (j₀ : Eligible n F₀ j) (k₀ : Eligible n F₀ k)
    (ne : j ≠ k) (out : ¬ Active k p.val) :
    ∃ z ∈ n, ¬ Writes j z p.val ∧ ∃ q : (Q₀).Conditions,
      (Q₀).le q p ∧ Writes j z q.val ∧ Writes k z q.val := by
  have W := d₀.space
  obtain ⟨dn,_,_,_⟩ := d₀.true_labels hi lbl
  obtain ⟨a,_,f,_,b,bm,g,gm,ep,_,v,l⟩ := rows d₀ hi lbl gen B p
  rw [ep,active_pack] at out
  obtain ⟨z,zn,fresh⟩ := fresh_point W h c bm gm v
  obtain ⟨a',f',⟨r,hr,er⟩,lock,jf,kf⟩ := paired_top d₀ hi lbl gen B j₀ k₀ zn p ep
  have zt := c.upper.reg.1.1.1 _ c.lower.nt _ zn
  obtain ⟨b',bM,g',gM,v',r₀,jg,kg,all⟩ := twins W dn hi c bm gm v je ke ne out zt fresh
  have m : pair a' f' ∈ (U₀).carrier := er ▸ r.property
  obtain ⟨aM,fM,top⟩ := (top_iff d₀ lbl).mp m
  have prep : Prep M n t e (pack a' f' b' g') :=
    rows_iff.mpr ⟨aM,fM,bM,gM,top,v',all f' (fun _ w => lock.2.1 (l w)) jf kf⟩
  have y : pack a' f' b' g' ∈ (Q₀).carrier :=
    (over_iff (P := P₀) (Q := U₀) (G := G₀)).mpr
      ⟨(d₀.site_iff hi lbl).mpr prep,r,hr,pair b' g',by rw [er]; rfl⟩
  let q : (Q₀).Conditions := ⟨_,y⟩
  have eq : q.val = pack a' f' b' g' := rfl
  refine ⟨z,zn,?_,q,(locks d₀ hi lbl gen B q p eq ep).mpr ⟨lock,r₀⟩,?_,?_⟩
  · rw [ep,writes_pack]
    exact fresh _
  · rw [eq,writes_pack]
    exact jg
  rw [eq,writes_pack]
  exact kg
end MixedBV.Ground.Relative.Native.Signed.Fusion.Flips
end

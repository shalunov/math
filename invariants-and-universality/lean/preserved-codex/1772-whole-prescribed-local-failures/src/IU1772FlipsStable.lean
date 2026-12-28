import IU1772FlipsMeet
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

def Insensitive (P : InternalForcing M) (K n j : ZFSet.{u}) :=
  ∀ z ∈ n, ∀ q r : P.Conditions,
    (∀ s : P.Conditions, P.le q s → ¬ Writes j z s.val → P.le r s) →
    Hit P.carrier P.orderCode K z q.val → Hit P.carrier P.orderCode K z r.val

def column (C n j : ZFSet.{u}) := pairSep (fun z p => Writes j z p) n C

theorem column_mem (V : Space M) (cm : C ∈ M) (nm : n ∈ M) (jm : j ∈ M) :
    column C n j ∈ M := by
  let v := two jm cm
  exact relation V nm cm v _ (writesTest V (parameter v 0).up.up Slot.new.up Slot.new)

def Word (P : InternalForcing M) (G : Set P.Conditions) (j z : ZFSet.{u}) :=
  ∃ p ∈ G, Writes j z p.val

theorem column_seen {P : InternalForcing M} {G : Set P.Conditions} (zn : z ∈ n) :
    Seen P G (column P.carrier n j) z ↔ Word P G j z :=
  exists_congr fun p => and_congr_right fun _ => rel_pair.trans
    ((and_iff_right zn).trans (and_iff_right p.property))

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

theorem pos {q : (Q₀).Conditions} (zn : z ∈ n) (wj : Writes j z q.val) :
    Hit (Q₀).carrier (Q₀).orderCode (column (Q₀).carrier n j) z q.val :=
  ⟨_,q.property,(Q₀).refl q,rel_pair.mpr ⟨zn,q.property,wj⟩⟩

theorem neg {r : (Q₀).Conditions} (w : ∀ q, (Q₀).le q r → ¬ Writes j z q.val) :
    Neg (Q₀).carrier (Q₀).orderCode (column (Q₀).carrier n j) z r.val := by
  rintro x hx l ⟨y,hy,m,k⟩
  exact w ⟨x,hx⟩ l (writes_mono d₀ hi lbl gen B (q := ⟨y,hy⟩)
    (p := ⟨x,hx⟩) m (rel_pair.mp k).2.2)

theorem positive_extension {P : InternalForcing M} {p : P.Conditions}
    (h : ¬ Neg P.carrier P.orderCode K z p.val) :
    ∃ q : P.Conditions, P.le q p ∧ Hit P.carrier P.orderCode K z q.val := by
  by_contra! r
  exact h (fun q h k => r ⟨q,h⟩ k)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Flips
end

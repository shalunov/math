import IU1772RegionsCells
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

def region (e C X K : ZFSet.{u}) :=
  collect e (collect C X K) (pairSep (fun p j => Flips.Active j p) C e)

theorem region_mem (W : Space N) (em : e ∈ N) (cm : C ∈ N) (xm : X ∈ N) (km : K ∈ N) :
    region e C X K ∈ N :=
  collect_mem W em (collect_mem W cm xm km)
    (relation W cm em (two cm em) _ (Flips.activeTest W Slot.new Slot.new.up))

theorem active_region (je : j ∈ e) (pc : p ∈ C) (hx : x ∈ X)
    (w : pair x p ∈ K) (a : Flips.Active j p) : j ∈ region e C X K :=
  collect_iff.mpr ⟨je,_,collect_iff.mpr ⟨pc,_,hx,w⟩,rel_pair.mpr ⟨pc,je,a⟩⟩

theorem region_bound (W : Space N) (ac : Indexing N) (em : e ∈ N) (cm : C ∈ N)
    (rm : r ∈ N) (sq : Below N (prod r r) r)
    (xm : X ∈ N) (xr : Below N X r) (km : K ∈ N)
    (small : ∀ x ∈ X, Below N (payload C K x) r)
    (conditions : ∀ p ∈ C, ∃ b ∈ N, Below N b r ∧ ∀ j, Flips.Active j p → j ∈ b) :
    Below N (region e C X K) r := by
  have m := relation W cm em (two cm em) (fun p j => Flips.Active j p) (Flips.activeTest W Slot.new Slot.new.up)
  have u := collect_mem W cm xm km
  refine combine W ac rm sq u (combine W ac rm sq xm xr cm km small) em m ?_
  intro p h
  obtain ⟨b,bm,l,k⟩ := conditions _ (collect_iff.mp h).1
  exact restrict_below W (payload_mem' W em m (W.down u h)) bm rm
    (fun _ y => k _ (rel_pair.mp (payload_iff.mp y).2).2.2) l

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
theorem conditions (c : Capacity M n t e) (nr : Below N₀ n r) (rm : r ∈ N₀) :
    ∀ p ∈ (Q₀).carrier, ∃ b ∈ N₀, Below N₀ b r ∧ ∀ j, Flips.Active j p → j ∈ b := by
  have W := d₀.space
  have sub := ground_subset_extension U₀ (B.basic.checkFragment U₀) gu₀
  have nm := c.lower.idx.1
  intro p hp
  have k : Prep M n t e p := Flips.rows d₀ hi lbl gen B ⟨p,hp⟩
  obtain ⟨_,_,_,_,b,bm,_,_,eq,_,v,_⟩ := k
  obtain ⟨a,an,_,d⟩ := v.2.2.1
  have am := W.down nm an
  have h := compose_injections W bm am nm d (identity_below W am (c.lower.reg.1.1.1 _ an))
  refine ⟨_,sub bm,compose_injections (generic_space B gu₀) (sub bm) (sub nm) rm
    (lift_injection sub h) nr,?_⟩
  rw [eq]
  exact fun _ u => active_pack.mp u

theorem active_write (p : (Q₀).Conditions) (w : Writes j z p.val) : Flips.Active j p.val := by
  obtain ⟨_,_,_,_,_,_,_,_,eq,_,v,_⟩ := Flips.rows d₀ hi lbl gen B p
  rw [eq,writes_pack] at w
  rw [eq,active_pack]
  exact (pair_mem_prod.mp (v.2.1 w)).1
end MixedBV.Ground.Relative.Native.Signed.Fusion.Regions
end

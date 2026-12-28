import IU1772BadgesBin
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Badges
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}

def inBand (x b : ZFSet.{u}) := Field x fun j _ => j = b

theorem inBand_iff : inBand (pair b y) j ↔ b = j := field_pair

def stack (X a : ZFSet.{u}) := ZFSet.sep (fun x => Field x fun b _ => Sub b a) X

theorem stack_iff : pair b y ∈ stack X a ↔ pair b y ∈ X ∧ b ⊆ a := by
  rw [stack,mem_sep,field_pair]
  rfl

variable {α : Type (u+1)} {ctx : Env N α}
variable {b' c' r' D' T' C' k' x' y' i' j' h' s' v' : α → ZFSet.{u}}

def inBandTest (W : Space N) (x : Slot ctx x') (b : Slot ctx b') :
    Test ctx (fun v => inBand (x' v) (b' v)) :=
  fieldTest (fun _ h _ g => W.down h g) x (fun v j _ => j = b' v) (Test.eq Slot.new.up b.up.up)

def stackTest (W : Space N) (X : Slot ctx C') (a : Slot ctx b') (x : Slot ctx x') :
    Test ctx (fun v => x' v ∈ stack (C' v) (b' v)) := by
  apply ((Test.mem x X).and (fieldTest (fun _ h _ g => W.down h g) x
    (fun v b _ => Sub b (b' v)) (Test.Sub W Slot.new.up a.up.up))).iff_of
  intro v _
  rw [stack,mem_sep]

theorem stack_mem (W : Space N) (xm : X ∈ N) (am : a ∈ N) : stack X a ∈ N := by
  have v := two am xm
  exact sep_mem W xm v _ (fieldTest (fun _ h _ g => W.down h g) input
    (fun _ b _ => Sub b a) (Test.Sub W Slot.new.up (parameter v 0).up.up))

structure Counted (N r k X : ZFSet.{u}) : Prop where
  xm : X ∈ N
  form : ∀ x ∈ X, ∃ b ∈ bands N r k, ∃ y, x = pair b y
  size : ∀ b ∈ bands N r k, Below N (payload X
    (pairSep (fun b x => inBand x b) (bands N r k) X) b) b

variable (d : Atlas N r O t k Δ T U I)
include d

theorem count_stack (h : Counted N r k X) (am : a ∈ N) (ta : t ⊆ a)
    (sq : Below N (prod a a) a) : Below N (stack X a) a := by
  have W := d.space
  have bm := bands_mem d.toCut
  have v := two am h.xm
  let B := ZFSet.sep (fun b => Sub b a) (bands N r k)
  have m : B ∈ N := sep_mem W bm v _ (Test.Sub W input (parameter v 0))
  have cm := cards_mem W d.rm
  have b : Below N B a := by
    refine restrict_below W m cm am ?_ (compose_injections W cm (tm d.toCut) am d.labels
      (identity_below W (tm d.toCut) ta))
    intro i l
    obtain ⟨_,w⟩ := (bands_iff d.sing.1.1.1).mp (mem_sep.mp l).1
    exact card_iff.mpr ⟨w.1,next_inf w.2.1 w.2.2.2⟩
  have sm := relation W bm h.xm v (fun b x => inBand x b)
    (inBandTest W Slot.new Slot.new.up)
  refine restrict_below W (stack_mem W h.xm am) (collect_mem W h.xm m sm) am ?_
    (Regions.combine W d.ac am sq m b h.xm sm ?_)
  · intro x l
    obtain ⟨hx,p⟩ := mem_sep.mp l
    obtain ⟨i,q,y,rfl⟩ := h.form _ hx
    exact collect_iff.mpr ⟨hx,i,mem_sep.mpr ⟨q,(field_pair (φ := fun b _ => Sub b a)).mp p⟩,
      rel_pair.mpr ⟨q,hx,inBand_iff.mpr rfl⟩⟩
  intro i l
  obtain ⟨p,q⟩ := mem_sep.mp l
  have im := W.down bm p
  exact compose_injections W (payload_mem' W h.xm sm im) im am (h.size _ p)
    (identity_below W im fun _ g => q _ g)

theorem count_all (h : Counted N r k X) : Below N X r := by
  have l := count_stack d h d.rm (d.sing.1.1.1.1 _ d.tr) d.square
  refine restrict_below d.space h.xm (stack_mem d.space h.xm d.rm) d.rm ?_ l
  intro x hx
  obtain ⟨b,w,y,rfl⟩ := h.form _ hx
  exact stack_iff.mpr ⟨hx,d.sing.1.1.1.1 _ (mem_sep.mp w).1⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Badges
end

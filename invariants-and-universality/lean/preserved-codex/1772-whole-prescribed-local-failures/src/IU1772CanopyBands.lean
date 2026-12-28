import IU1772CanopyClosure
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Canopy
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


def bands (N r k : ZFSet.{u}) := ZFSet.sep (fun b => ∃ a ∈ r, Band N r k a b) r

theorem bands_iff (o : OrdinalSet r) : b ∈ bands N r k ↔ ∃ a, Band N r k a b := by
  rw [bands,mem_sep]
  constructor
  · exact fun ⟨_,a,_,h⟩ => ⟨_,h⟩
  rintro ⟨a,h⟩
  exact ⟨h.1,a,(o.1 _ h.1 _ h.2.2.2.1),h⟩

variable {α : Type (u+1)} {ctx : Env N α} {r' k' a' b' c' D' T' : α → ZFSet.{u}}
def bandTest (W : Space N) (r : Slot ctx r') (k : Slot ctx k') (a : Slot ctx a') (b : Slot ctx b') :
    Test ctx (fun v => Band N (r' v) (k' v) (a' v) (b' v)) :=
  (Test.mem b r).and ((Test.Infinite W a).and ((Test.Sub W k a).and (Test.next W a b)))

def choiceTest (W : Space N) (D : Slot ctx D') (T : Slot ctx T') (a : Slot ctx a')
    (b : Slot ctx b') (c : Slot ctx c') :
    Test ctx (fun v => ChoiceAt (D' v) (T' v) (a' v) (b' v) (c' v)) :=
  ((Test.RangeAt W D T b).and (Test.eq c a)).or
    ((Test.RangeAt W D T b).not.and (Test.eq c b))

variable (d : PaletteBound.Cut N r O t k)
include d

theorem bands_mem : bands N r k ∈ N := by
  have W := d.space
  have v := two d.rm (km d)
  exact sep_mem W d.rm v _ (Test.someIn W (parameter v 0)
    (bandTest W (parameter v 0).up (parameter v 1).up Slot.new input.up))

theorem above_band (y : x ∈ r) : ∃ b ∈ bands N r k, x ∈ b := by
  obtain ⟨z,zr,xz,kz⟩ := bounded_pair d.toLimitBase y d.kr
  obtain ⟨a,ar,h,za⟩ := greater d.toLimitBase d.successors zr
  obtain ⟨b,br,j,_⟩ := d.successors _ ar h
  have o := h.1.1
  exact ⟨_,(bands_iff d.sing.1.1.1).mpr ⟨a,br,h,o.1 _ (o.1 _ za _ kz),j⟩,
    j.2.1.1.1 _ j.1 _ (o.1 _ za _ xz)⟩

theorem within_band (ar : a ∈ r) (ia : Infinite N a) (ka : k ∈ a) (xa : x ∈ a) :
    ∃ b ∈ bands N r k, b ⊆ a ∧ x ∈ b := by
  have W := d.space
  have o := d.sing.1.1.1
  have xr := o.1 _ ar _ xa
  have xm := W.down d.rm xr
  have ik := next_inf d.inf d.jump
  by_cases e : x ∈ k
  · obtain ⟨b,br,j,_⟩ := d.successors _ d.kr ik
    exact ⟨_,(bands_iff o).mpr ⟨_,br,ik,fun _ h => h,j⟩,next_below ia.1 j ka,j.2.1.1.1 _ j.1 _ e⟩
  have kx : k ⊆ x := by
    rcases o.2.2 _ d.kr _ xr with l|l|l
    · exact o.2.1 _ xr _ l
    · exact l ▸ (fun _ k => k : k ⊆ k)
    exact (e l).elim
  obtain ⟨u,ua,init,f,fm,i,_⟩ := cardinalize W (W.down d.rm ar) ia xm
    ⟨_,xa,identity_below W xm (fun _ g => g)⟩
  have ur := o.1 _ ar _ ua
  have um := W.down d.rm ur
  have ku : k ⊆ u := by
    rcases o.2.2 _ d.kr _ ur with l|l|l
    · exact o.2.1 _ ur _ l
    · exact l ▸ (fun _ k => k : k ⊆ k)
    exact (ik.1.2 _ l (restrict_below W (km d) xm um kx ⟨_,fm,i⟩)).elim
  have iu : Infinite N u := ⟨init,fun h =>
    d.inf.2 ⟨d.inf.1.1,h.2.2 _ (ku d.jump.1),fun _ w => h.2.2 _ (init.1.1 _ (ku d.jump.1) _ w)⟩⟩
  obtain ⟨b,br,j,_⟩ := d.successors _ ur iu
  refine ⟨_,(bands_iff o).mpr ⟨_,br,iu,fun _ h => ku h,j⟩,next_below ia.1 j ua,?_⟩
  rcases o.2.2 _ xr _ br with l|l|l
  · exact l
  · subst x
    exact (j.2.1.2 _ j.1 ⟨_,fm,i⟩).elim
  exact (j.2.1.2 _ j.1 (restrict_below W (W.down d.rm br) xm um (o.2.1 _ xr _ l)
    ⟨_,fm,i⟩)).elim

end MixedBV.Ground.Relative.Native.Signed.Fusion.Canopy
end

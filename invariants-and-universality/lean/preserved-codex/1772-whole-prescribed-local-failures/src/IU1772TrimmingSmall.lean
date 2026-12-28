import IU1772TrimmingMedium
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Trimming
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

def HasRaw (N u y : ZFSet.{u}) :=
  ∃ a ∈ N, ∃ q ∈ N, ∃ j ∈ N, u = copy a y q j

theorem has_read (e : HasRaw N (copy b x s i) y) : x = y := by
  obtain ⟨_,_,_,_,_,_,w⟩ := e
  exact (copy_eq.mp w).2.1

variable {α : Type (u+1)} {ctx : Env N α}
variable {b' c' r' D' T' C' k' x' y' i' j' h' s' X' Y' L' K' B' J' R' E' m' n' l' o' G' F' a' A' H' I' f' u' p' q' z' w' v' e' d' : α → ZFSet.{u}}

def hasRawTest (W : Space N) (u : Slot ctx u') (y : Slot ctx y') :
    Test ctx (fun v => HasRaw N (u' v) (y' v)) :=
  (Test.ex (Test.ex (Test.ex (copyTest W Slot.new.up.up y.up.up.up Slot.new.up Slot.new u.up.up.up))))

variable (d : Build N r O t k Δ T U I X H J Y P E)
include d

theorem low_unique (up : copy b x s i ∈ P) (v₁ : Info N x b v) (cut : CutAt N r k Δ T b c)
    (vc : v ∈ c) (e : u ∈ payload P E (copy b x s i)) (g : z ∈ payload P E (copy b x s i))
    (p : HasRaw N u y) (q : HasRaw N z y) : u = z := by
  have vb := (sides d.toAtlas cut).2.2 vc
  obtain ⟨u',l⟩ := payload_iff.mp e
  obtain ⟨z',m⟩ := payload_iff.mp g
  obtain ⟨a,y₁,q₁,j,rfl⟩ := unpack_copy d u'
  obtain ⟨a',y₂,q₂,j',rfl⟩ := unpack_copy d z'
  have eq := has_read p
  have eq' := has_read q
  subst y₁ y₂
  obtain ⟨w,_,h⟩ := (metadata d u').2.2.2.2.1
  obtain ⟨w',_,h'⟩ := (metadata d z').2.2.2.2.1
  obtain ⟨rfl,rfl⟩ := info_unique h h'
  obtain ⟨_,a,r⟩ := tag d up u' v₁ h l cut vb
  obtain ⟨_,b,t⟩ := tag d up z' v₁ h m cut vb
  rw [a,b,(r vc).2,(t vc).2]

theorem low_actual (dr : Drawing N r D X H R) (up : copy b x s i ∈ P)
    (v₁ : Info N x b v) (cut : CutAt N r k Δ T b c) (vc : v ∈ c)
    (l : pair n x ∈ R) (sub : ∀ y ∈ s, ∃ z, pair z y ∈ R) :
    Below N (payload P E (copy b x s i)) (payload r D n) := by
  have W := d.space
  obtain ⟨nr,hx⟩ := pair_mem_prod.mp (dr.map.1.1.1 l)
  have nm := payload_mem' W d.rm dr.dm (W.down d.rm nr)
  have m := neighbor_mem d up
  have v := two d.cv.xm dr.rm
  have k := relation W m nm v (fun u z => ∃ y ∈ X, HasRaw N u y ∧ pair z y ∈ R)
    (Test.someIn W (parameter v 0).up.up (Test.and (hasRawTest W Slot.new.up.up Slot.new) (Test.edge W Slot.new.up Slot.new (parameter v 1).up.up.up)))
  refine thin_relation W m (d.ac _ nm) k ?_ ?_
  · intro u h
    obtain ⟨p,e⟩ := payload_iff.mp h
    obtain ⟨a,y,q,j,rfl⟩ := unpack_copy d p
    obtain ⟨w,_,t⟩ := (metadata d p).2.2.2.2.1
    have vb := (sides d.toAtlas cut).2.2 vc
    obtain ⟨z,g⟩ := sub _ ((tag d up p v₁ t e cut vb).2.2 vc).1
    obtain ⟨zr,hy⟩ := pair_mem_prod.mp (dr.map.1.1.1 g)
    have f := (dr.map.2 _ nr _ zr _ hx _ hy l g).mpr (gate d up p v₁ t e).1
    have j' := payload_iff.mpr ⟨zr,f⟩
    obtain ⟨am,_,qm,jm⟩ := copy_mem W (W.down (pm d) p)
    exact ⟨_,j',rel_pair.mpr ⟨h,j',_,hy,⟨_,am,_,qm,_,jm,rfl⟩,g⟩⟩
  intro y z t e g
  obtain ⟨m,_,_,_,p,h⟩ := rel_pair.mp e
  obtain ⟨m',_,_,_,p',h'⟩ := rel_pair.mp g
  exact low_unique d up v₁ cut vc m m' p (single_value dr.map.1.1 h' h ▸ p')

end MixedBV.Ground.Relative.Native.Signed.Fusion.Trimming
end

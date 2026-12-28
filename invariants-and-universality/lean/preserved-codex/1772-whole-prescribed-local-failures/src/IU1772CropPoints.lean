import IU1772WiresProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}
def touch (f t : ZFSet.{u}) := ZFSet.sep (fun z => ∃ a ∈ f, EndAt a z) t

def endTest {α : Type (u+1)} {ctx : Env M α} {x y : α → ZFSet.{u}} (tr : Transitive M)
    (hx : Slot ctx x) (hy : Slot ctx y) :
    Test ctx (fun w => EndAt (x w) (y w)) :=
  fieldTest tr hx (fun w _ b => Field b fun _ z => y w = z)
    (fieldTest tr Slot.new (fun (w : ZFSet.{u} × ZFSet.{u} × α) _ z => y w.2.2 = z) (Test.eq hy.up.up.up.up Slot.new))

theorem touch_mem (W : Space M) (fm : f ∈ M) (tm : t ∈ M) : touch f t ∈ M :=
  sep_mem W tm (two fm tm) _ (Test.someIn W (parameter (two fm tm) 0)
    (endTest (fun _ h _ k => W.down h k) Slot.new input.up))

theorem touch_small (W : Space M) (it : Indexed M n) (o : OrdinalSet n) (tm : t ∈ M)
    (fm : f ∈ M) (sf : SmallIn M n f) : SmallIn M n (touch f t) := by
  obtain ⟨i,l,oi,k⟩ := sf
  have um := touch_mem W fm tm
  have tr : Transitive M := fun _ h _ v => W.down h v
  let R := pairSep (fun z b => EndAt b z) (touch f t) f
  have rm : R ∈ M := relation W um fm (two fm tm) _ (endTest tr Slot.new Slot.new.up)
  have ix := indexed_below W (indexed_part W it o l) fm k
  refine ⟨i,l,oi,compose_injections W um fm (W.down it.1 l)
    (thin_relation W um ix rm ?_ ?_) k⟩
  · intro z h
    obtain ⟨_,a,m,u⟩ := mem_sep.mp h
    exact ⟨a,m,rel_pair.mpr ⟨h,m,u⟩⟩
  intro z w a h g
  obtain ⟨_,_,j,b,rfl,x,y,rfl,rfl⟩ := rel_pair.mp h
  exact (field_pair.mp (field_pair.mp (rel_pair.mp g).2.2)).symm

theorem touches (h : pair j (pair x z) ∈ f) (k : z ∈ t) : z ∈ touch f t :=
  mem_sep.mpr ⟨k,_,h,field_pair.mpr (field_pair.mpr rfl)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Crop
end

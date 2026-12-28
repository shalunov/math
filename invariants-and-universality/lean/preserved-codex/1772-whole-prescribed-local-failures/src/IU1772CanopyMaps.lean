import IU1772CanopyOrder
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


structure Maps (N r k I : ZFSet.{u}) : Prop where
  im : I ∈ N
  has : ∀ b ∈ bands N r k, ∀ j ∈ b, ∃ f, pair (pair b j) f ∈ I
  unique : ∀ x f g, pair x f ∈ I → pair x g ∈ I → f = g
  reads : ∀ a b j f, Band N r k a b → pair (pair b j) f ∈ I → Injects j a f

def mapping (N r k x f : ZFSet.{u}) :=
  Field x fun b j => ∃ a ∈ r, Band N r k a b ∧ Injects j a f

theorem maps (d : PaletteBound.Cut N r O t k) : ∃ I, Maps N r k I := by
  have W := d.space
  have o := d.sing.1.1.1
  have tr : Transitive N := fun _ h _ l => W.down h l
  let X := pairSep (fun b j => j ∈ b) (bands N r k) r
  have v := two d.rm (km d)
  have m : X ∈ N := relation W (bands_mem d) d.rm v _ (Test.mem Slot.new Slot.new.up)
  obtain ⟨Y,p⟩ := W.power (W.prod d.rm d.rm)
  have e : pairSep (mapping N r k) X Y ∈ N := by
    refine relation W m p.1 v _ ?_
    refine fieldTest tr Slot.new.up (fun (z : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) b j =>
      ∃ a ∈ r, Band N r k a b ∧ Injects j a z.1) ?_
    exact (Test.someIn W (parameter v 0).up.up.up.up (Test.and (bandTest W (parameter v 0).up.up.up.up.up (parameter v 1).up.up.up.up.up Slot.new Slot.new.up.up) (Test.inj W Slot.new.up Slot.new Slot.new.up.up.up)))
  have all (x) (h : x ∈ X) : ∃ f ∈ Y, mapping N r k x f := by
    obtain ⟨b,z,j,jr,rfl,jb⟩ := mem_pairSep.mp h
    obtain ⟨a,w⟩ := (bands_iff o).mp z
    have ar := o.1 _ w.1 _ w.2.2.2.1
    obtain ⟨f,fm,g⟩ := previous W (W.down d.rm w.1) w.2.2.2 jb
    exact ⟨f,(p.2 _).mpr ⟨fm,fun _ l => sub_product (o.1 _ jr) (o.1 _ ar) (g.1.1 l)⟩,
      field_pair.mpr ⟨a,ar,w,g⟩⟩
  obtain ⟨I,im,f,l⟩ := internal_choice W d.ac m p.1 e all
  refine ⟨_,im,?_,fun _ _ _ => single_value f,?_⟩
  · intro b bb j jb
    exact (f.2 _ (rel_pair.mpr ⟨bb,o.1 _ (mem_sep.mp bb).1 _ jb,jb⟩)).exists
  intro a b j g h e
  obtain ⟨a',_,h',t⟩ := field_pair.mp (l _ _ e)
  exact band_unique h' h ▸ t

end MixedBV.Ground.Relative.Native.Signed.Fusion.Canopy
end

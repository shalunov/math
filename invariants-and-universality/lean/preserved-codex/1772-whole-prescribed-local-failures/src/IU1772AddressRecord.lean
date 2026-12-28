import IU1772AddressGrid
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Address
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}

def Old (N r D F G a x p q : ZFSet.{u}) :=
  p ∈ a ∧ ∃ y ∈ r, pair x y ∈ D ∧ pair y p ∈ F ∧
    ∃ h ∈ N, ∃ f ∈ N, Entry G p h f ∧ pair y q ∈ f

def record (N r D F G a b x : ZFSet.{u}) := pairSep (Old N r D F G a x) b b

variable {α : Type (u+1)} {ctx : Env N α}
variable {b' c' r' D' T' C' k' x' y' i' j' h' s' G' F' a' A' H' I' f' u' p' q' z' w' v' : α → ZFSet.{u}}

def oldTest (W : Space N) (r : Slot ctx r') (D : Slot ctx D') (F : Slot ctx F') (G : Slot ctx G')
    (a : Slot ctx a') (x : Slot ctx x') (p : Slot ctx p') (q : Slot ctx q') :
    Test ctx (fun v => Old N (r' v) (D' v) (F' v) (G' v) (a' v) (x' v) (p' v) (q' v)) :=
  (Test.and (Test.mem p a) (Test.someIn W r (Test.and (Test.edge W x.up Slot.new D.up) (Test.and (Test.edge W Slot.new p.up F.up) (Test.ex (Test.ex (Test.and (entryTest W G.up.up.up p.up.up.up Slot.new.up Slot.new) (Test.edge W Slot.new.up.up q.up.up.up Slot.new))))))))

def recordTest (W : Space N) (r : Slot ctx r') (D : Slot ctx D') (F : Slot ctx F') (G : Slot ctx G')
    (a : Slot ctx a') (b : Slot ctx b') (x : Slot ctx x') (s : Slot ctx s') :
    Test ctx (fun v => s' v = record N (r' v) (D' v) (F' v) (G' v) (a' v) (b' v) (x' v)) :=
  relTest W b b s (fun v => Old N (r' v) (D' v) (F' v) (G' v) (a' v) (x' v))
    (oldTest W r.up.up.up D.up.up.up F.up.up.up G.up.up.up a.up.up.up x.up.up.up Slot.new.up Slot.new)

variable (d : Atlas N r O t k Δ T U I)
include d
variable (pc : Filtration.Placed N r O k D A F U G)
include pc

theorem record_short (w : Band N r k a b) (l : ChoiceAt Δ T a b c) (xr : x ∈ r) :
    record N r D F G a b x ∈ Short N c (prod b b) := by
  have W := d.space
  have o := d.sing.1.1.1
  have bm := W.down d.rm w.1
  have v := ((((two (W.down bm w.2.2.2.1) (W.down d.rm xr)).cons pc.gm).cons pc.fm).cons pc.dm).cons d.rm
  have m : record N r D F G a b x ∈ N := relation W bm bm v _
    (oldTest W (parameter v 0).up.up (parameter v 1).up.up (parameter v 2).up.up (parameter v 3).up.up (parameter v 4).up.up (parameter v 5).up.up Slot.new.up Slot.new)
  refine short_iff.mpr ⟨rel_sub,m,small_sub W (d.covered _ _ _ w l).mid.bm
    (short_iff.mp (grid_short d w l)).2.2 m ?_⟩
  intro z e
  obtain ⟨p,_,q,qb,rfl,pa,y,_,_,g,h,_,f,_,i,j⟩ := mem_pairSep.mp e
  obtain ⟨_,⟨_,_,_,inj,_⟩,_⟩ := pc.reads _ _ _ i
  exact grid_iff.mpr ⟨⟨(pair_mem_prod.mp (pc.fn.1 g)).2,pa⟩,o.1 _ w.1 _ qb,
    (pair_mem_prod.mp (inj.1.1 j)).2⟩

theorem read_old (w : Band N r k a b) (pa : p ∈ a)
    (g : pair y p ∈ F) (e : pair p (pair h f) ∈ G) (v : pair y i ∈ f) :
    pair p i ∈ record N r D F G a b x ↔ pair x y ∈ D := by
  have o := w.2.2.2.2.1.1
  obtain ⟨_,⟨_,_,_,inj,_⟩,_⟩ := pc.reads _ _ _ e
  constructor
  · intro l
    obtain ⟨_,_,_,z,_,k,_,h',_,f',_,q,t⟩ := rel_pair.mp l
    have eq := (pair_inj.mp (pc.unique _ _ _ q e)).2
    subst f'
    exact inj.2 _ _ _ t v ▸ k
  intro l
  have W := d.space
  have tr : Transitive N := fun _ h _ k => W.down h k
  obtain ⟨hm,fm⟩ := field_mem tr (field_mem tr (W.down pc.gm e)).2
  have pb := o.1 _ w.2.2.2.1 _ pa
  exact rel_pair.mpr ⟨pb,o.1 _ pb _ (pair_mem_prod.mp (inj.1.1 v)).2,pa,
    y,(pair_mem_prod.mp (pc.fn.1 g)).1,l,g,h,hm,f,fm,e,v⟩

end MixedBV.Ground.Relative.Native.Signed.Fusion.Address
end

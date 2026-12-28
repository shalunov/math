import IU1772AccumulationPeg
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Accumulation
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def Inside (N r H b c f : ZFSet.{u}) :=
  ∀ i ∈ bits, ∀ j ∈ b, ∀ y, pair (chip i c j) y ∈ f → y ∈ ball N r H b

theorem inside (d : Challenges N r O C F H A) (s : Plays N r C F A H f) :
    ∃ c ∈ C, ∃ b ∈ r, pair c b ∈ F ∧ Inside N r H b c f := by
  have l : SameDegree N (arena r C F) (ties r C F A) r H f := s
  have fn := l.1.1.1
  have o := d.sing.1.1.1
  obtain ⟨k,hk,t,tr,g,_⟩ := d.high _ (digits_sub d.digits d.sing.1 (d.digits.mem 0))
  obtain ⟨x,e,_⟩ := fn.2 _ (peg_mem d b0 hk)
  have xr := (pair_mem_prod.mp (fn.1 e)).2
  obtain ⟨a,ar,ta,xa⟩ := bounded_pair d.toLimitBase tr xr
  obtain ⟨c,hc,b,br,p,ab⟩ := d.high _ ar
  have xb := o.2.1 _ br _ ab _ xa
  have tb := o.2.1 _ br _ ab _ ta
  obtain ⟨y,u,_⟩ := fn.2 _ (peg_mem d b1 hc)
  obtain ⟨z,v,_⟩ := fn.2 _ (peg_mem d b0 hc)
  have xy := hop d s b0 g e (o.2.1 _ br _ tb) br u (peg_edge d g b0 b1 b01 hc)
  have self : b ⊆ b := fun _ h => h
  have yz := hop d s b1 p u self br v (peg_edge d p b1 b0 (Ne.symm b01) hc)
  refine ⟨_,hc,_,br,p,?_⟩
  intro i hi j h w q
  rcases bit_cases hi with rfl|rfl
  · have light := peg_light d s b1 p u self br
    have yr := (pair_mem_prod.mp (fn.1 u)).2
    have yy : pair y y ∈ lanes N r H b := rel_pair.mpr ⟨yr,yr,light,.inl rfl⟩
    exact Balls.reach xb xy yy (hop d s b1 p u self br q (chip_edge d p b1 b0 (Ne.symm b01) h))
  exact Balls.reach xb xy yz (hop d s b0 p v self br q (chip_edge d p b0 b1 b01 h))

theorem chip_read (d : Challenges N r O C F H A) (s : Plays N r C F A H f)
    (k : pair c b ∈ F) (q : pair c D ∈ A) (u : i ∈ b) (v : j ∈ b)
    (l : pair (chip (num 0) c i) x ∈ f) (m : pair (chip (num 1) c j) y ∈ f) :
    pair i j ∈ D ↔ pair x y ∈ H := by
  have sd : SameDegree N (arena r C F) (ties r C F A) r H f := s
  obtain ⟨hi,xr⟩ := pair_mem_prod.mp (sd.1.1.1.1 l)
  obtain ⟨hj,yr⟩ := pair_mem_prod.mp (sd.1.1.1.1 m)
  refine Iff.trans ?_ (sd.1.2 _ hi _ hj _ xr _ yr l m)
  exact ⟨fun e => doubled_pair.mpr ⟨⟨b0,cell d k u⟩,⟨b1,cell d k v⟩,b01,
    (same_cell d k q u v).mpr e⟩,fun e => (same_cell d k q u v).mp (doubled_pair.mp e).2.2.2⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Accumulation
end

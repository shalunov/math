import IU1772AccumulationReach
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

def Couple (c f i p : ZFSet.{u}) :=
  Field p fun x y => pair (chip (num 0) c i) x ∈ f ∧ pair (chip (num 1) c i) y ∈ f

theorem couple_inj (s : Plays N r C F A H f)
    (u : Couple c f i p) (v : Couple c f j p) : i = j := by
  obtain ⟨x,y,rfl,l,_⟩ := u
  have sd : SameDegree N (arena r C F) (ties r C F A) r H f := s
  have eq := sd.1.1.2 _ _ _ l (field_pair.mp v).1
  exact (pair_inj.mp (pair_inj.mp eq).2).2

theorem coupled (d : Challenges N r O C F H A) (fm : f ∈ N) (s : Plays N r C F A H f)
    (k : pair c b ∈ F) (w : Inside N r H b c f) :
    let U := ball N r H b
    ∃ g ∈ N, Injects b (prod U U) g ∧ ∀ i p, pair i p ∈ g → Couple c f i p := by
  intro U
  have W := d.space
  have tr : Transitive N := fun _ h _ q => W.down h q
  obtain ⟨hc,br⟩ := pair_mem_prod.mp (d.fn.1 k)
  have m := W.down d.rm br
  have u : U ∈ N := (ball_fits d.toLimitBase d.sq d.hm br (d.size _ _ k).2.1).1
  have v := ((two (W.down (cm d) hc) fm).cons (W.down (bm d) b1)).cons (W.down (bm d) b0)
  have pm := W.prod u u
  have h : pairSep (Couple c f) b (prod U U) ∈ N := by
    refine relation W m pm v _ ?_
    refine fieldTest tr Slot.new (fun (a : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) x y =>
      pair (chip (num 0) c a.2.1) x ∈ f ∧ pair (chip (num 1) c a.2.1) y ∈ f) ?_
    exact (Test.and (slotTest W (parameter v 0).up.up.up.up (parameter v 2).up.up.up.up Slot.new.up.up.up Slot.new.up (parameter v 3).up.up.up.up) (slotTest W (parameter v 1).up.up.up.up (parameter v 2).up.up.up.up Slot.new.up.up.up Slot.new (parameter v 3).up.up.up.up))
  have sd : SameDegree N (arena r C F) (ties r C F A) r H f := s
  have all (i) (hi : i ∈ b) : ∃ p ∈ prod U U, Couple c f i p := by
    obtain ⟨x,l,_⟩ := sd.1.1.1.2 _ (chip_mem d b0 k hi)
    obtain ⟨y,t,_⟩ := sd.1.1.1.2 _ (chip_mem d b1 k hi)
    exact ⟨_,pair_mem_prod.mpr ⟨w _ b0 _ hi _ l,w _ b1 _ hi _ t⟩,field_pair.mpr ⟨l,t⟩⟩
  obtain ⟨g,gm,fn,t⟩ := internal_choice W d.ac m pm h all
  exact ⟨_,gm,⟨fn,fun _ _ _ p q => couple_inj s (t _ _ p) (t _ _ q)⟩,t⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Accumulation
end

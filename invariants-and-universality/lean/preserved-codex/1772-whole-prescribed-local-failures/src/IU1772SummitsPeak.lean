import IU1772CrownsProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Summits
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches Fusion.Events Fusion.Sprouts Fusion.Planting Fusion.Isometries Fusion.Canopy Fusion.Filtration Fusion.Badges Fusion.Address Fusion.Crossings Fusion.Keys Fusion.Trimming Fusion.Crowns
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}

variable {G G₀ G₁ σ₀ σ₁ τ₀ τ₁ β₀ β₁ : ZFSet.{u}}
variable {o o₁ o₂ l₁ l₂ m₁ m₂ : ZFSet.{u}}

def Under (N X Y J R Z b B i : ZFSet.{u}) :=
  ∀ y ∈ B, ∀ z ∈ X, pair y z ∈ R → ∀ s ∈ Y, pair y s ∈ Z → CodeBelow N J b z s i

def LeastAt (N X Y J R Z b B i : ZFSet.{u}) :=
  i ∈ b ∧ Under N X Y J R Z b B i ∧ ∀ j ∈ i, ¬ Under N X Y J R Z b B j

variable {α : Type (u+1)} {ctx : Env N α}
variable {b' c' r' D' T' C' k' x' y' i' j' h' s' X' Y' L' K' B' J' R' E' m' n' l' o' G' F' a' A' H' I' f' u' p' q' z' w' v' e' d' : α → ZFSet.{u}}
variable {O' Z' : α → ZFSet.{u}}

def underTest (W : Space N) (X : Slot ctx X') (Y : Slot ctx Y') (J : Slot ctx J') (R : Slot ctx R')
    (Z : Slot ctx Z') (b : Slot ctx b') (B : Slot ctx B') (i : Slot ctx i') :
    Test ctx (fun v => Under N (X' v) (Y' v) (J' v) (R' v) (Z' v) (b' v) (B' v) (i' v)) :=
  (Test.every W B (Test.every W X.up (Test.imp (Test.edge W Slot.new.up Slot.new R.up.up) (Test.every W Y.up.up (Test.imp (Test.edge W Slot.new.up.up Slot.new Z.up.up.up) (Trimming.codeTest W J.up.up.up b.up.up.up Slot.new.up Slot.new i.up.up.up))))))

def leastTest (W : Space N) (X : Slot ctx X') (Y : Slot ctx Y') (J : Slot ctx J') (R : Slot ctx R')
    (Z : Slot ctx Z') (b : Slot ctx b') (B : Slot ctx B') (i : Slot ctx i') :
    Test ctx (fun v => LeastAt N (X' v) (Y' v) (J' v) (R' v) (Z' v) (b' v) (B' v) (i' v)) :=
  (Test.and (Test.mem i b) (Test.and (underTest W X Y J R Z b B i) (Test.every W i (Test.not (underTest W X.up Y.up J.up R.up Z.up b.up B.up Slot.new)))))

theorem least_unique (o : OrdinalSet b) (h : LeastAt N X Y J R Z b B i)
    (g : LeastAt N X Y J R Z b B j) : i = j := by
  rcases o.2.2 _ h.1 _ g.1 with l|l|l
  · exact (g.2.2 _ l h.2.1).elim
  · exact l
  exact (h.2.2 _ l g.2.1).elim

variable (d : Build N r O t k Δ T U I X H J Y P E)
include d
variable (dr : Drawing N r D X H R)
include dr
variable (ha : Lists N r O k Δ T D X R Y Z)
include ha

theorem peak_exists (cut : CutAt N r k Δ T b c) (a : Crowns.Active N X R b b x) :
    ∃ i, LeastAt N X Y J R Z b (rim N r O D X R b b x) i := by
  have W := d.space
  have tr : Transitive N := fun _ h _ l => W.down h l
  have db := (sides d.toAtlas cut).1
  obtain ⟨_,_,j,_⟩ := id a
  have xm := W.down d.rm (pair_mem_prod.mp (dr.map.1.1.1 j)).1
  have bm := cmem db
  have m := rim_mem d dr bm bm xm
  obtain ⟨t,_,w,_⟩ := id cut
  have bb := (bands_iff d.sing.1.1.1).mpr ⟨t,w⟩
  obtain ⟨L,l⟩ := d.led.maps _ bb
  have lm := (field_mem tr (W.down d.led.jm l)).2
  have inj := d.led.index _ _ _ cut l
  have v := (((two ha.zm lm).cons dr.rm).cons d.py.1).cons d.cv.xm
  have rm := relation W m bm v (fun y i => ∃ z ∈ X, ∃ s ∈ Y,
      pair y z ∈ R ∧ pair y s ∈ Z ∧ pair (pair z s) i ∈ L)
    (Test.someIn W (parameter v 0).up.up (Test.someIn W (parameter v 1).up.up.up (Test.and (Test.edge W Slot.new.up.up.up Slot.new.up (parameter v 2).up.up.up.up) (Test.and (Test.edge W Slot.new.up.up.up Slot.new (parameter v 3).up.up.up.up) (locTest W (parameter v 4).up.up.up.up Slot.new.up Slot.new Slot.new.up.up)))))
  have sm := rim_small d dr db bm a
  obtain ⟨i,ib,p⟩ := press W bm (d.ac _ bm) db.rc.1.1 db.rc.2 ⟨_,db.tc⟩ m sm rm
    (fun _ _ _ _ _ _ e g => by
      obtain ⟨_,_,_,_,_,_,h,k,n⟩ := rel_pair.mp e
      obtain ⟨_,_,_,_,_,_,h',k',n'⟩ := rel_pair.mp g
      exact single_value inj.1 n (single_value dr.map.1.1 h' h ▸ single_value ha.fn k' k ▸ n'))
  have u : Under N X Y J R Z b (rim N r O D X R b b x) i := by
    intro y h z hz q s hs g
    obtain ⟨j,w',_⟩ := inj.1.2 _ (rim_keys d dr ha cut a h q g)
    have jb := (pair_mem_prod.mp (inj.1.1 w')).2
    exact ⟨_,lm,l,_,p _ h _ jb (rel_pair.mpr ⟨h,jb,_,hz,_,hs,q,g,w'⟩),w'⟩
  exact (db.rc.1.1.least (d := Under N X Y J R Z b (rim N r O D X R b b x)) ⟨_,ib,u⟩).exists

end MixedBV.Ground.Relative.Native.Signed.Fusion.Summits
end

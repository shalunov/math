import IU1772RootingRoot
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Rooting
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def HeightAt (N O r D x i : ZFSet.{u}) := ∃ y ∈ r, AtLevel N O r D x y i

structure Depth (N r O D F : ZFSet.{u}) : Prop extends LimitBase N r O where
  dm : D ∈ N
  simple : Simple r D
  acyclic : Acyclic N r D
  fm : F ∈ N
  fn : IsFunc r O F
  rank : ∀ x i, pair x i ∈ F → HeightAt N O r D x i

theorem depth (d : LimitBase N r O) (dm : D ∈ N) (s : Simple r D) (a : Acyclic N r D) :
    ∃ F, Depth N r O D F := by
  have W := d.space
  have v := (two d.rm dm).cons d.om
  have m : pairSep (HeightAt N O r D) r O ∈ N := relation W d.rm d.om v _
    (Test.someIn W (parameter v 1).up.up (levelTest' W (parameter v 0).up.up.up (parameter v 1).up.up.up (parameter v 2).up.up.up Slot.new.up.up Slot.new Slot.new.up))
  have all (x) (h : x ∈ r) : ∃ i ∈ O, HeightAt N O r D x i := by
    obtain ⟨y,yr,i,io,l⟩ := lowest (D := D) d h
    exact ⟨_,io,_,yr,l⟩
  obtain ⟨F,fm,fn,c⟩ := internal_choice W d.ac d.rm d.om m all
  exact ⟨F,d,dm,s,a,fm,fn,c⟩

theorem base_unique (d : LimitBase N r O) (yr : y ∈ r) (zr : z ∈ r)
    (u : BaseAt N O r D x y) (v : BaseAt N O r D x z) : y = z := by
  rcases d.sing.1.1.1.2.2 _ yr _ zr with k|k|k
  · exact (v.2 _ k u.1).elim
  · exact k
  exact (u.2 _ k v.1).elim

theorem move_down (d : Depth N r O D F) {n : Nat} (e : pair x (num (n+1)) ∈ F) :
    ∃ y ∈ r, pair x y ∈ D ∧ pair y (num n) ∈ F := by
  have xr := (pair_mem_prod.mp (d.fn.1 e)).1
  obtain ⟨z,zr,b,h,q⟩ := d.rank _ _ e
  obtain ⟨y,yr,w,rfl|l⟩ := peel d.space d.rm h
  · exact (q _ (num_step n).1 w).elim
  have xy := ((d.simple.2 _ yr).2 _ xr).mp l
  obtain ⟨a,k,_⟩ := d.fn.2 y yr
  obtain ⟨u,ur,j,t,p⟩ := d.rank _ _ k
  have eq := base_unique d.toLimitBase ur zr j (shift_base d.toLimitBase d.simple xy b)
  subst u
  have ao := (pair_mem_prod.mp (d.fn.1 k)).2
  obtain ⟨m,rfl⟩ := (d.digits.2 _).mp ao
  rcases lt_trichotomy m n with v|v|v
  · have g := follow d.space d.rm (d.digits.1.sub (d.digits.mem (m+1))) t
      (num_step m) xr (.inr l)
    exact (q _ (digit_lt (Nat.succ_lt_succ v)) g).elim
  · exact ⟨_,yr,xy,v ▸ k⟩
  exact (p _ (digit_lt v) w).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.Rooting
end

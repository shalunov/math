import IU1772TicketsNumbered
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tickets
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


def Avail (N X f g y a p : ZFSet.{u}) :=
  ∃ x ∈ X, ∃ i ∈ a, pair x i ∈ f ∧ ∃ b ∈ a, ∃ k ∈ N,
    pair x (pair b k) ∈ g ∧ ∃ j ∈ a, pair y j ∈ k ∧ p = pair i j

variable {α : Type (u+1)} {ctx : Env N α} {X' f' g' y' a' p' : α → ZFSet.{u}}
def availTest (W : Space N) (X : Slot ctx X') (f : Slot ctx f') (g : Slot ctx g')
    (y : Slot ctx y') (a : Slot ctx a') (p : Slot ctx p') :
    Test ctx (fun v => Avail N (X' v) (f' v) (g' v) (y' v) (a' v) (p' v)) :=
  (Test.someIn W X (Test.someIn W a.up (Test.and (Test.edge W Slot.new.up Slot.new f.up.up) (Test.someIn W a.up.up (Test.ex (Test.and (markTest W Slot.new.up.up.up Slot.new.up Slot.new g.up.up.up.up) (Test.someIn W a.up.up.up.up (Test.and (Test.edge W y.up.up.up.up.up Slot.new Slot.new.up) (Test.pairIs W Slot.new.up.up.up Slot.new p.up.up.up.up.up)))))))))

theorem avail_pair (t : Avail N X f g y a p) : p ∈ prod a a := by
  obtain ⟨_,_,i,ia,_,_,_,_,_,_,j,ja,_,rfl⟩ := t
  exact pair_mem_prod.mpr ⟨ia,ja⟩

theorem avail_inj (d : Numbered N r O X D f g)
    (s : Avail N X f g y a p) (t : Avail N X f g z b p) : y = z := by
  obtain ⟨x,hx,i,_,u,c,_,k,_,h,j,_,e,rfl⟩ := s
  obtain ⟨w,_,l,_,v,c',_,k',_,h',j',_,e',eq⟩ := t
  obtain ⟨rfl,rfl⟩ := pair_inj.mp eq
  have xw := d.ids.2 _ _ _ u v
  subst w
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (d.uniq _ hx _ _ h h')
  obtain ⟨b,_,m,mh,inj⟩ := d.tables x hx
  obtain ⟨rfl,rfl⟩ := pair_inj.mp (d.uniq _ hx _ _ h mh)
  exact inj.2 _ _ _ e e'
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tickets
end

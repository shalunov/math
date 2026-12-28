import IU1772TicketsFirst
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


structure Tagged (N r O X D f g Z : ZFSet.{u}) : Prop extends Numbered N r O X D f g where
  zm : Z ∈ N
  zf : IsFunc X (prod r (prod r r)) Z
  zt : ∀ y w, pair y w ∈ Z → First N X f g y w

def Guard (N r F X D Z x c : ZFSet.{u}) :=
  ∃ m ∈ r, pair c m ∈ F ∧ ∀ y ∈ X, pair x y ∈ D →
    ∀ a ∈ r, ∀ p ∈ N, pair y (pair a p) ∈ Z → a ∈ m

theorem guard_mem (d : Tagged N r O X D f g Z) (cr : C ∈ r) (fm : F ∈ N) :
    pairSep (Guard N r F X D Z) X C ∈ N := by
  have W := d.space
  have v := (((two d.dm d.zm).cons d.xm).cons fm).cons d.rm
  exact relation W d.xm (W.down d.rm cr) v _ 
    (Test.someIn W (parameter v 0).up.up (Test.and (Test.edge W Slot.new.up Slot.new (parameter v 1).up.up.up) (Test.every W (parameter v 2).up.up.up (Test.imp (Test.edge W Slot.new.up.up.up Slot.new (parameter v 3).up.up.up.up) (Test.every W (parameter v 0).up.up.up.up (Test.all (Test.imp (markTest W Slot.new.up.up Slot.new.up Slot.new (parameter v 4).up.up.up.up.up.up) (Test.mem Slot.new.up Slot.new.up.up.up))))))))

theorem guard_all (d : Tagged N r O X D f g Z) (co : Cofinal C r F) (hx : x ∈ X) :
    ∃ c ∈ C, Guard N r F X D Z x c := by
  have o := d.sing.1.1.1
  obtain ⟨b,br,bh⟩ := uniform d.toNumbered hx
  obtain ⟨l,lr,bl⟩ := high d.toLimitBase _ br
  obtain ⟨c,ck,m,mr,u,lm⟩ := co.2 _ lr
  have bm : b ∈ m := lm.elim (fun e => e ▸ bl) (fun k => o.2.1 _ mr _ k _ bl)
  refine ⟨_,ck,_,mr,u,?_⟩
  intro y hy e a ar p _ t
  have first := (field_pair.mp (d.zt y _ t)).2
  rcases o.2.2 _ ar _ br with v|v|v
  · exact o.2.1 _ mr _ bm _ v
  · exact v.symm ▸ bm
  exact (first b v (bh y (ring_iff.mpr (.inr ⟨hy,e⟩)))).elim

theorem guard_table (d : Tagged N r O X D f g Z) (cr : C ∈ r) (fm : F ∈ N) (co : Cofinal C r F) :
    ∃ J ∈ N, IsFunc X C J ∧ ∀ x c, pair x c ∈ J → Guard N r F X D Z x c :=
  internal_choice d.space d.ac d.xm (d.space.down d.rm cr) (guard_mem d cr fm)
    (fun _ h => guard_all d co h)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tickets
end

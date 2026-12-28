import IU1772BlocksLocate
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Blocks
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


variable (d : Challenges N r O C F H A)
include d

theorem reverse_link (h : pair x y ∈ link r C F A) : pair y x ∈ link r C F A := by
  obtain ⟨u,v,k⟩ := rel_pair.mp h
  refine rel_pair.mpr ⟨v,u,?_⟩
  rcases k with p|p|⟨c,hc,D,k,i,j,p,q,t⟩
  · exact .inr (.inl p)
  · exact .inl p
  obtain ⟨b,e,_⟩ := d.fn.2 _ hc
  have s := (d.lost _ _ _ e k).1
  obtain ⟨ib,jb⟩ := pair_mem_prod.mp (mem_prod.mpr (s.1 _ t))
  exact .inr (.inr ⟨_,hc,_,k,j,i,q,p,((s.2 i ib).2 j jb).mp t⟩)

theorem link_bound (h : pair c b ∈ F) (p : Place C c b x)
    (l : pair x y ∈ link r C F A) : y ∈ prod b b := by
  have hc := (pair_mem_prod.mp (d.fn.1 h)).1
  rcases (rel_pair.mp l).2.2 with ⟨i,hi,t,_,e,q,k⟩|⟨i,hi,_,_,_,rfl,_⟩|⟨i,hi,D,f,j,w,k,rfl,a⟩
  · rcases p with rfl|v
    · have eq := (pair_inj.mp q).2
      exact single_value d.fn (eq.symm ▸ e) h ▸ k
    obtain ⟨z,_,rfl⟩ := slice_iff.mp v
    exact (non_tip hc ⟨i,hi,q⟩).elim
  · exact anchor_bound d h hi
  rcases p with rfl|v
  · exact (non_tip hi ⟨_,hc,k.symm⟩).elim
  obtain ⟨z,_,rfl⟩ := slice_iff.mp v
  have ci := (pair_inj.mp k).1
  subst i
  have s := (d.lost _ _ _ h f).1
  have wb := (pair_mem_prod.mp (mem_prod.mpr (s.1 _ a))).2
  have cb := (d.size _ _ h).1
  exact pair_mem_prod.mpr ⟨(d.size _ _ h).2.1.1.1.1 _ cb _ hc,wb⟩

theorem anchor_link (h : pair c b ∈ F) (v : y ∈ nodes r C F) (k : y ∈ prod b b) :
    pair (pair C c) y ∈ link r C F A := by
  obtain ⟨hc,br⟩ := pair_mem_prod.mp (d.fn.1 h)
  exact rel_pair.mpr ⟨tip_node d hc,v,.inl ⟨_,hc,_,br,h,rfl,k⟩⟩

theorem reach_two (u : x ∈ nodes r C F) (v : y ∈ nodes r C F) :
    ∃ z ∈ nodes r C F, pair z x ∈ link r C F A ∧ pair z y ∈ link r C F A := by
  obtain ⟨i,ir,j,jr,rfl⟩ := mem_prod.mp (mem_sep.mp u).1
  obtain ⟨k,kr,l,lr,rfl⟩ := mem_prod.mp (mem_sep.mp v).1
  obtain ⟨a,ar,s,t⟩ := bounded_pair d.toLimitBase ir jr
  obtain ⟨b,br,p,q⟩ := bounded_pair d.toLimitBase kr lr
  obtain ⟨m,mr,h,g⟩ := bounded_pair d.toLimitBase ar br
  obtain ⟨c,hc,w,wr,e,mw⟩ := d.high _ mr
  have o := d.sing.1.1.1
  have aw := o.2.1 _ wr _ mw _ h
  have bw := o.2.1 _ wr _ mw _ g
  exact ⟨_,tip_node d hc,
    anchor_link d e u (pair_mem_prod.mpr ⟨o.2.1 _ wr _ aw _ s,o.2.1 _ wr _ aw _ t⟩),
    anchor_link d e v (pair_mem_prod.mpr ⟨o.2.1 _ wr _ bw _ p,o.2.1 _ wr _ bw _ q⟩)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Blocks
end

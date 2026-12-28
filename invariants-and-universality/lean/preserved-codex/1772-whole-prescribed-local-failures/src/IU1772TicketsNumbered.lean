import IU1772TicketsSheets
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


structure Numbered (N r O X D f g : ZFSet.{u}) : Prop extends LimitBase N r O where
  xm : X ∈ N
  dm : D ∈ N
  fm : f ∈ N
  gm : g ∈ N
  simp : Simple X D
  ids : Injects X r f
  tables : ∀ x ∈ X, ∃ b ∈ r, ∃ k, pair x (pair b k) ∈ g ∧ Injects (ring X D x) b k
  uniq : ∀ x ∈ X, ∀ y z, pair x y ∈ g → pair x z ∈ g → y = z

theorem number (d : LimitBase N r O) (xm : X ∈ N) (dm : D ∈ N) (low : LowGraph N r X D) :
    ∃ f g, Numbered N r O X D f g := by
  have W := d.space
  obtain ⟨Y,py⟩ := W.power (W.prod xm d.rm)
  have cover : ∀ x ∈ X, ∃ y ∈ prod r Y, Sheet N X D x y := by
    intro x hx
    obtain ⟨b,br,_,k,km,inj⟩ := ring_short d xm low.2 hx
    have ky : k ∈ Y := by
      refine (py.2 k).mpr ⟨km,?_⟩
      intro z h
      obtain ⟨v,vh,m,mb,rfl⟩ := mem_prod.mp (inj.1.1 h)
      exact pair_mem_prod.mpr ⟨(ring_iff.mp vh).elim (fun e => e.symm ▸ hx) And.left,
        d.sing.1.1.1.1 _ br _ mb⟩
    exact ⟨_,pair_mem_prod.mpr ⟨br,ky⟩,(sheet_iff W xm dm hx).mpr inj⟩
  obtain ⟨g,gm,fn,all⟩ := internal_choice W d.ac xm (W.prod d.rm py.1)
    (sheet_mem W xm dm (W.prod d.rm py.1)) cover
  obtain ⟨f,fm,ids⟩ := low.1.2
  refine ⟨f,g,d,xm,dm,fm,gm,low.1.1,ids,?_,fun x h _ _ => (fn.2 _ h).unique⟩
  intro x hx
  obtain ⟨z,h,_⟩ := fn.2 _ hx
  obtain ⟨b,br,k,_,rfl⟩ := mem_prod.mp (pair_mem_prod.mp (fn.1 h)).2
  exact ⟨_,br,_,h,(sheet_iff W xm dm hx).mp (all _ _ h)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tickets
end

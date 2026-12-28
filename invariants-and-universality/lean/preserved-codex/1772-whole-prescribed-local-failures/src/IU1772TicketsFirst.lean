import IU1772TicketsAvail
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


def First (N X f g y w : ZFSet.{u}) :=
  Field w fun a p => Avail N X f g y a p ∧ ∀ b ∈ a, ¬∃ q ∈ N, Avail N X f g y b q

theorem first_mem (d : Numbered N r O X D f g) :
    pairSep (First N X f g) X (prod r (prod r r)) ∈ N := by
  have W := d.space
  have v := (two d.fm d.gm).cons d.xm
  have tr : Transitive N := fun _ k _ w => W.down k w
  refine relation W d.xm (W.prod d.rm (W.prod d.rm d.rm)) v _ ?_
  refine fieldTest tr Slot.new (fun (i : ZFSet.{u} × ZFSet.{u} × ZFSet.{u}) a p =>
    Avail N X f g i.2.1 a p ∧ ∀ b ∈ a, ¬∃ q ∈ N, Avail N X f g i.2.1 b q) ?_
  exact (Test.and (availTest W (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up (parameter v 2).up.up.up.up Slot.new.up.up.up Slot.new.up Slot.new) (Test.every W Slot.new.up (Test.not (Test.ex (availTest W (parameter v 0).up.up.up.up.up.up (parameter v 1).up.up.up.up.up.up (parameter v 2).up.up.up.up.up.up Slot.new.up.up.up.up.up Slot.new.up Slot.new)))))

theorem uniform (d : Numbered N r O X D f g) (hx : x ∈ X) :
    ∃ a ∈ r, ∀ y ∈ ring X D x, ∃ p ∈ N, Avail N X f g y a p := by
  obtain ⟨i,ih,_⟩ := d.ids.1.2 _ hx
  obtain ⟨b,br,k,kh,inj⟩ := d.tables _ hx
  have ir := (pair_mem_prod.mp (d.ids.1.1 ih)).2
  obtain ⟨a,ar,ia,ba⟩ := bounded_pair d.toLimitBase ir br
  have W := d.space
  have tr : Transitive N := fun _ s _ l => W.down s l
  have km := (field_mem tr (field_mem tr (W.down d.gm kh)).2).2
  refine ⟨_,ar,?_⟩
  intro y h
  obtain ⟨j,e,_⟩ := inj.1.2 _ h
  have ja := d.sing.1.1.1.2.1 _ ar _ ba _ (pair_mem_prod.mp (inj.1.1 e)).2
  have am := W.down d.rm ar
  exact ⟨_,W.down (W.prod am am) (pair_mem_prod.mpr ⟨ia,ja⟩),x,hx,_,ia,ih,b,ba,
    k,km,kh,_,ja,e,rfl⟩

theorem ticket_table (d : Numbered N r O X D f g) :
    ∃ Z ∈ N, IsFunc X (prod r (prod r r)) Z ∧ ∀ y w, pair y w ∈ Z → First N X f g y w := by
  have W := d.space
  have o := d.sing.1.1.1
  refine internal_choice W d.ac d.xm (W.prod d.rm (W.prod d.rm d.rm)) (first_mem d) ?_
  intro y hy
  obtain ⟨a,ar,h⟩ := uniform d hy
  obtain ⟨b,⟨br,⟨p,_,q⟩,l⟩,_⟩ := o.least (d := fun b => ∃ p ∈ N, Avail N X f g y b p)
    ⟨_,ar,h y (ring_iff.mpr (.inl rfl))⟩
  have pr : p ∈ prod r r := by
    obtain ⟨i,ib,j,jb,rfl⟩ := mem_prod.mp (avail_pair q)
    exact pair_mem_prod.mpr ⟨o.1 _ br _ ib,o.1 _ br _ jb⟩
  exact ⟨_,pair_mem_prod.mpr ⟨br,pr⟩,field_pair.mpr ⟨q,l⟩⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tickets
end

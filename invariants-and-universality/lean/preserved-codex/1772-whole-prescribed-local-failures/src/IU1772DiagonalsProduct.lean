import IU1772DiagonalsOmit
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Diagonals
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


structure Palette (N r O C H F : ZFSet.{u}) : Prop extends LimitBase N r O where
  cr : C ∈ r
  hm : H ∈ N
  fm : F ∈ N
  fn : IsFunc C r F
  inf : ∀ c b, pair c b ∈ F → Infinite N b
  diagonal : ∀ x ∈ r, ∃ c ∈ C, ∃ b ∈ r, pair c b ∈ F ∧ x ∈ b ∧ ¬ Glimpse N r H C x b

theorem choose_palette (d : LimitBase N r O) (sq : Squares N r) (fx : Fixed N r)
    (hm : H ∈ N) : ∃ C F, Palette N r O C H F := by
  have W := d.space
  have o := d.sing.1.1.1
  obtain ⟨C,cr,_,⟨g,gm,co⟩,_⟩ := d.sing.2
  have cm := W.down d.rm cr
  let Q (c b : ZFSet.{u}) := Infinite N b ∧ ∃ a ∈ r, pair c a ∈ g ∧
    (∀ x ∈ a, x ∈ b) ∧ ∀ x ∈ a, ¬ Glimpse N r H C x b
  have v := ((two cm gm).cons hm).cons d.rm
  have m : pairSep Q C r ∈ N := relation W cm d.rm v _
    (Test.and (Test.Infinite W Slot.new) (Test.someIn W (parameter v 0).up.up (Test.and (Test.edge W Slot.new.up.up Slot.new (parameter v 3).up.up.up) (Test.and (Test.every W Slot.new (Test.mem Slot.new Slot.new.up.up)) (Test.every W Slot.new (Test.not (glimpseTest W (parameter v 0).up.up.up.up (parameter v 1).up.up.up.up (parameter v 2).up.up.up.up Slot.new Slot.new.up.up)))))))
  have all (c) (hc : c ∈ C) : ∃ b ∈ r, Q c b := by
    obtain ⟨a,e,_⟩ := co.1.2 _ hc
    have ar := (pair_mem_prod.mp (co.1.1 e)).2
    obtain ⟨b,br,ib,sub,n⟩ := omit_label d sq fx hm cr ar
    exact ⟨_,br,ib,_,ar,e,fun _ h => sub h,n⟩
  obtain ⟨F,fm,fn,z⟩ := internal_choice W d.ac cm d.rm m all
  refine ⟨C,F,d,cr,hm,fm,fn,fun _ _ e => (z _ _ e).1,?_⟩
  intro x xr
  obtain ⟨y,yr,xy⟩ := high d _ xr
  obtain ⟨c,hc,a,ar,k,v⟩ := co.2 _ yr
  have xa : x ∈ a := v.elim (fun e => e ▸ xy) (fun l => o.2.1 _ ar _ l _ xy)
  obtain ⟨b,e,_⟩ := fn.2 c hc
  obtain ⟨_,w,_,p,sub,n⟩ := z _ _ e
  have xw := (co.1.2 _ hc).unique k p ▸ xa
  exact ⟨_,hc,_,(pair_mem_prod.mp (fn.1 e)).2,e,sub _ xw,n _ xw⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Diagonals
end

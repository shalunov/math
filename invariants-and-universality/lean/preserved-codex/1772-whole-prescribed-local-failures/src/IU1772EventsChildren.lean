import IU1772EventsPeak
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Events
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation Fusion.PaletteBound Fusion.Routes Fusion.Rooting Fusion.Patches
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable {P B W₀ R₀ Z₁ X₁ X₂ Y₁ Y₂ : ZFSet.{u}}


def kids (N r O t k Y Z I x : ZFSet.{u}) :=
  ZFSet.sep (Arrow N r k I x) (pool O r t Y Z)

theorem kids_mem (d : Tree N r O t k Y Z I) (xm : x ∈ N) :
    kids N r O t k Y Z I x ∈ N := by
  have W := d.space
  have v := ((two d.im xm).cons (kmem d.toStock)).cons d.rm
  exact sep_mem W (pool_mem d.toStock) v _ (arrowTest W (parameter v 0) (parameter v 1) (parameter v 2) (parameter v 3) input)

theorem label_bound (d : Tree N r O t k Y Z I) (s : ZFSet.{u}) (hs : s ∈ states t Y Z) :
    ∃ b ∈ r, Infinite N b ∧ k ⊆ b ∧ ∀ m z, Permit N r k s m z → m ∈ b := by
  obtain ⟨i,_,A,_,B,_,rfl⟩ := state_view hs
  by_cases e : ∃ b ∈ r, Large N k r B i b
  · obtain ⟨b,br,g⟩ := e
    refine ⟨_,br,g.1,fun _ h => g.2.1 _ h,?_⟩
    intro m z h
    rcases permit_read h with ⟨rfl,_⟩|⟨c,cr,f,u⟩
    · exact g.2.1 _ (empty_in d.toStock)
    exact g.2.2.2 _ cr f.2.2.1 ▸ u
  refine ⟨_,d.kr,next_inf d.inf d.jump,fun _ h => h,?_⟩
  intro m z h
  rcases permit_read h with ⟨rfl,_⟩|⟨c,cr,f,_⟩
  · exact empty_in d.toStock
  exact (e ⟨_,cr,f⟩).elim

theorem child_bound (d : Tree N r O t k Y Z I) (xp : x ∈ pool O r t Y Z) :
    ∃ b ∈ r, Infinite N b ∧ Below N (kids N r O t k Y Z I x) b := by
  have W := d.space
  have S := d.toStock
  have cm := kids_mem d (W.down (pool_mem S) xp)
  obtain ⟨n,_,p,_,a,_,s,hs,rfl⟩ := pool_view xp
  obtain ⟨b,br,ib,sub,h⟩ := label_bound d s hs
  have l := token_bound S br ib sub
  have v := two d.rm d.im
  have m := relation W cm l.1 v (fun y z => ∃ u ∈ N, y = pair u z)
    (Test.ex (Test.pairIs W Slot.new Slot.new.up Slot.new.up.up))
  refine ⟨_,br,ib,compose_injections W cm l.1 (W.down d.rm br)
    (thin_relation W cm (d.ac _ l.1) m ?_ ?_) l.2⟩
  · intro y hy
    obtain ⟨yp,o⟩ := mem_sep.mp hy
    obtain ⟨j,jo,q,qr,m,_,z,hz,rfl⟩ := pool_view yp
    exact ⟨pair m z,pair_mem_prod.mpr ⟨h _ _ (arrow_read o).2.2,hz⟩,
      rel_pair.mpr ⟨hy,pair_mem_prod.mpr ⟨h _ _ (arrow_read o).2.2,hz⟩,_,
        W.pairing (W.down d.om jo) (W.down d.rm qr),rfl⟩⟩
  intro y w v a c
  obtain ⟨u,_,_,_,i⟩ := rel_pair.mp a
  obtain ⟨l,_,_,_,j⟩ := rel_pair.mp c
  obtain ⟨yp,o⟩ := mem_sep.mp u
  obtain ⟨wp,s⟩ := mem_sep.mp l
  obtain ⟨n₁,_,p₁,_,m₁,_,z₁,_,rfl⟩ := pool_view yp
  obtain ⟨n₂,_,p₂,_,m₂,_,z₂,_,rfl⟩ := pool_view wp
  obtain ⟨e,g,_⟩ := arrow_read o
  obtain ⟨e',g',_⟩ := arrow_read s
  exact congrArg₂ pair (congrArg₂ pair ((step_one e).trans (step_one e').symm)
    (single_value d.inj.1 g g')) ((pair_inj.mp i).2.trans (pair_inj.mp j).2.symm)

end MixedBV.Ground.Relative.Native.Signed.Fusion.Events
end

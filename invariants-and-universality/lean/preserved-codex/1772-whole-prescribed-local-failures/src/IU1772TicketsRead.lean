import IU1772TicketsHistory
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


variable {a' p' c' h' : ZFSet.{u}}

theorem distinct (d : Tagged N r O X D f g Z)
    (u : Match N r X D Z J x w) (v : Match N r X D Z J y w) : x = y := by
  obtain ⟨a,_,p,_,c,_,h,_,rfl,hx,_,_⟩ := u
  have hy := (rows_iff.mp v).2.2.2.2.1
  exact avail_inj d.toNumbered (field_pair.mp (d.zt x _ hx)).1
    (field_pair.mp (d.zt y _ hy)).1

theorem level (d : Tagged N r O X D f g Z) (m : Match N r X D Z J x (pack a p c h)) :
    a ∈ r ∧ p ∈ prod a a ∧ Avail N X f g x a p := by
  have q := (rows_iff.mp m).2.2.2.2.1
  have w := (field_pair.mp (d.zt x _ q)).1
  exact ⟨(pair_mem_prod.mp (pair_mem_prod.mp (d.zf.1 q)).2).1,avail_pair w,w⟩

theorem forward (d : Tagged N r O X D f g Z)
    (guards : ∀ x c, pair x c ∈ J → Guard N r F X D Z x c)
    (hy : y ∈ X) (e : pair x y ∈ D)
    (u : Match N r X D Z J x (pack a p c h)) (v : Match N r X D Z J y (pack a' p' c' h')) :
    allows r F (pack a p c h) (pack a' p' c' h') ∧
    (a' ⊆ a → sees (pack a p c h) (pack a' p' c' h')) := by
  obtain ⟨_,_,_,_,_,cj,hist⟩ := rows_iff.mp u
  obtain ⟨_,pm,_,_,t,_,_⟩ := rows_iff.mp v
  obtain ⟨ar,pa,_⟩ := level d v
  obtain ⟨m,mr,k,g⟩ := guards x c cj
  refine ⟨allows_pack.mpr ⟨_,mr,k,g y hy e _ ar _ pm t⟩,?_⟩
  intro sub
  refine sees_pack.mpr ((hist _ pm).mpr ⟨?_,y,hy,_,ar,e,t⟩)
  obtain ⟨i,ia,j,ja,rfl⟩ := mem_prod.mp pa
  exact pair_mem_prod.mpr ⟨sub ia,sub ja⟩

theorem backward (d : Tagged N r O X D f g Z)
    (u : Match N r X D Z J x (pack a p c h)) (v : Match N r X D Z J y (pack a' p' c' h'))
    (l : sees (pack a p c h) (pack a' p' c' h')) : pair x y ∈ D := by
  have pm := (rows_iff.mp v).2.1
  have hist := (rows_iff.mp u).2.2.2.2.2.2
  obtain ⟨z,_,b,_,e,t⟩ := ((hist _ pm).mp (sees_pack.mp l)).2
  have yz := avail_inj d.toNumbered (level d v).2.2 (field_pair.mp (d.zt z _ t)).1
  exact yz.symm ▸ e
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tickets
end

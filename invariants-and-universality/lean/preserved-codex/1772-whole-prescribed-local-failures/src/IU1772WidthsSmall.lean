import IU1772WidthsBasis
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Widths
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

variable (d : LimitBase N r O)
include d

theorem narrow_power (xm : X ∈ N) (s : SmallIn N r X) (p : Pow N X Y) :
    SmallIn N r Y := by
  have W := d.space
  obtain ⟨i,k,_,l⟩ := s
  obtain ⟨a,h,ia,f,m,b,_⟩ := cardinalize W d.rm d.sing.1 xm ⟨i,k,l⟩
  obtain ⟨t,tr,it,U,um,w,g,gm,u,_⟩ := d.strong _ h ia
  have v : Pow N a U := by
    refine ⟨um,fun x => ⟨fun l => ⟨W.down um l,?_⟩,fun l =>
      (w x l.1).mpr (fun _ v => l.2 v)⟩⟩
    exact fun _ y => (w _ (W.down um l)).mp l _ y
  have j := power_inj W xm (W.down d.rm h) p v ⟨_,m,b⟩
  exact ⟨_,tr,it.1,compose_injections W p.1 um (W.down d.rm tr) j ⟨_,gm,u⟩⟩

theorem narrow_square (ar : a ∈ r) : SmallIn N r (prod a a) := by
  have W := d.space
  have m := W.down d.rm ar
  obtain ⟨U,u⟩ := W.power m
  obtain ⟨T,t⟩ := W.power u.1
  have z := narrow_power d u.1 (narrow_power d m (small_ordinal d ar) u) t
  refine small_sub W d.rm z (W.prod m m) ?_
  intro p h
  obtain ⟨x,hx,y,hy,rfl⟩ := mem_prod.mp h
  have xm := W.down m hx
  have ym := W.down m hy
  refine (t.2 _).mpr ⟨W.pairing xm ym,?_⟩
  intro b k
  rcases mem_pair.mp k with rfl|rfl
  · exact (u.2 _).mpr ⟨singleton_mem W xm,single_sub hx⟩
  exact (u.2 _).mpr ⟨W.double xm ym,fun _ l => (mem_pair.mp l).elim
    (fun q => q.symm ▸ hx) (fun q => q.symm ▸ hy)⟩

theorem narrow_product (xm : X ∈ N) (ym : Y ∈ N)
    (sx : SmallIn N r X) (sy : SmallIn N r Y) : SmallIn N r (prod X Y) := by
  obtain ⟨i,ir,_,u⟩ := sx
  obtain ⟨j,jr,_,v⟩ := sy
  obtain ⟨b,br,h,k⟩ := bounded_pair d ir jr
  have W := d.space
  have o := d.sing.1.1.1
  have im := W.down d.rm ir
  have jm := W.down d.rm jr
  have bm := W.down d.rm br
  have a := compose_injections W xm im bm u (identity_below W im (o.2.1 _ br _ h))
  have f := compose_injections W ym jm bm v (identity_below W jm (o.2.1 _ br _ k))
  obtain ⟨l,lr,q,g⟩ := narrow_square d br
  exact ⟨_,lr,q,compose_injections W (W.prod xm ym) (W.prod bm bm)
    (W.down d.rm lr) (times W xm bm ym bm a f) g⟩

theorem at_most (xm : X ∈ N) (s : SmallIn N r X) : Below N X r := by
  obtain ⟨i,k,_,b⟩ := s
  have m := d.space.down d.rm k
  exact compose_injections d.space xm m d.rm b (identity_below d.space m (d.sing.1.1.1.1 _ k))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Widths
end

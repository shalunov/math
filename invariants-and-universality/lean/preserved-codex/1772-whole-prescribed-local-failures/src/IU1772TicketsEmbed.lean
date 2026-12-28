import IU1772TicketsRead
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


theorem adjacent (d : Tagged N r O X D f g Z)
    (guards : ∀ x c, pair x c ∈ J → Guard N r F X D Z x c)
    (hx : x ∈ X) (hy : y ∈ X) (hw : w ∈ U) (hv : v ∈ U)
    (u : Match N r X D Z J x w) (l : Match N r X D Z J y v) :
    pair x y ∈ D ↔ pair w v ∈ edges r F U := by
  obtain ⟨a,_,p,_,c,_,h,_,ew,_⟩ := id u
  obtain ⟨b,_,q,_,k,_,m,_,ev,_⟩ := id l
  subst w v
  have sym := (d.simp.2 _ hx).2 _ hy
  rw [edges,rel_pair]
  constructor
  · intro e
    obtain ⟨s,i⟩ := forward d guards hy e u l
    obtain ⟨t,j⟩ := forward d guards hx (sym.mp e) l u
    refine ⟨hw,hv,?_,s,t,?_⟩
    · intro eq
      exact (d.simp.2 _ hx).1 ((distinct d u (eq.symm ▸ l)) ▸ e)
    have o := d.sing.1.1.1
    have ar := (level d u).1
    have br := (level d l).1
    rcases o.2.2 _ ar _ br with n|n|n
    · exact .inr (j (o.2.1 _ br _ n))
    · exact .inr (j (n ▸ (fun _ z => z : a ⊆ a)))
    exact .inl (i (o.2.1 _ ar _ n))
  rintro ⟨_,_,_,_,_,s|s⟩
  · exact backward d u l s
  exact sym.mpr (backward d l u s)

theorem embedding (d : LimitBase N r O) (cr : C ∈ r) (py : Pow N (prod r r) Y)
    (fm : F ∈ N) (co : Cofinal C r F) (xm : X ∈ N) (dm : D ∈ N) (low : LowGraph N r X D) :
    ∃ E ∈ N, Relative.Induced N X D (labels N r C Y) (edges r F (labels N r C Y)) E := by
  obtain ⟨f,g,n⟩ := number d xm dm low
  obtain ⟨Z,zm,zf,zt⟩ := ticket_table n
  have t : Tagged N r O X D f g Z := ⟨n,zm,zf,zt⟩
  obtain ⟨J,jm,fn,g⟩ := guard_table t cr fm co
  obtain ⟨E,em,ef,all⟩ := mapped t cr py jm fn
  exact ⟨_,em,⟨ef,fun _ _ _ h k => distinct t (all _ _ h) (all _ _ k)⟩,
    fun _ hx _ hy _ hw _ hv h k => adjacent t g hx hy hw hv (all _ _ h) (all _ _ k)⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tickets
end

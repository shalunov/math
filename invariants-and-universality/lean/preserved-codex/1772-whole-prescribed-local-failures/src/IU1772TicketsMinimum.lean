import IU1772TicketsEmbed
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


theorem one_answer {kind : Kind} (W : Space N) (rm : r ∈ N)
    (ym : Y ∈ N) (hm : H ∈ N) (host : Host N kind r Y H)
    (any : ∃ X ∈ N, ∃ D ∈ N, Guest N kind r X D)
    (all : ∀ X ∈ N, ∀ D ∈ N, Guest N kind r X D → ∃ E ∈ N, Embedding N kind X D Y H E) :
    Minimum N kind r {∅} := by
  have um := singleton_mem W (empty_mem W rm)
  have h := Localmin.unit
  obtain ⟨x,k,_⟩ := id h
  let C := ({pair Y H} : ZFSet.{u})
  have m := W.pairing ym hm
  have cm := singleton_mem W m
  have y : At N (prod {∅} C) x Y H :=
    ⟨_,m,rfl,pair_mem_prod.mpr ⟨k,mem_singleton.mpr rfl⟩⟩
  constructor
  · refine ⟨_,um,_,W.prod um cm,one_eq W um h,⟨⟨C,cm,fun _ p => p,?_⟩,?_⟩,?_⟩
    · intro j l
      exact ⟨_,pair_mem_prod.mpr ⟨l,mem_singleton.mpr rfl⟩,
        fun _ w => mem_singleton.mp (pair_mem_prod.mp w).2⟩
    · intro j l
      rw [single h l k]
      exact ⟨_,ym,_,hm,y,host⟩
    intro X xm D dm a
    obtain ⟨p,pm,l⟩ := all X xm D dm a
    exact ⟨x,k,Y,ym,H,hm,p,pm,y,l⟩
  intro I im F _ w
  obtain ⟨X,xm,D,dm,a⟩ := any
  obtain ⟨i,b,_⟩ := w.2 _ xm _ dm a
  exact ⟨_,W.prod um (singleton_mem W (W.down im b)),one_inj h b⟩

theorem ordinary (d : LimitBase N r O) : Minimum N .ordinary r {∅} := by
  obtain ⟨C,cr,_,⟨F,fm,co⟩,_⟩ := d.sing.2
  obtain ⟨Y,py⟩ := d.space.power (d.space.prod d.rm d.rm)
  obtain ⟨um,hm,low⟩ := low_host d cr py fm co.1
  exact one_answer d.space d.rm um hm low ⟨_,um,_,hm,low⟩
    (fun _ xm _ dm g => embedding d cr py fm co xm dm g)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tickets
end

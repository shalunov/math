import IU1772DiagonalsProduct
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.BranchesFixed
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem up_size (d : LimitBase N r O) (xm : X ∈ N) (dm : D ∈ N) (hm : H ∈ N)
    (fm : f ∈ N) (s : SameDegree N X D r H f) (k : pair x y ∈ f) :
    EqualSize N (payload X D x) (payload r H y) := by
  have W := d.space
  have inj := s.1.1
  obtain ⟨hx,hy⟩ := pair_mem_prod.mp (inj.1.1 k)
  have um := payload_mem' W xm dm (W.down xm hx)
  have vm := payload_mem' W d.rm hm (W.down d.rm hy)
  refine bernstein W um vm ⟨_,inter_mem W fm (W.prod um vm),⟨fun _ h => (mem_inter.mp h).2,?_⟩,
    ?_⟩ (size_down s k)
  · intro z h
    obtain ⟨hz,e⟩ := payload_iff.mp h
    obtain ⟨w,l,_⟩ := inj.1.2 z hz
    have hw := (pair_mem_prod.mp (inj.1.1 l)).2
    have m := payload_iff.mpr ⟨hw,(s.1.2 _ hx _ hz _ hy _ hw k l).mp e⟩
    exact ⟨_,mem_inter.mpr ⟨l,pair_mem_prod.mpr ⟨h,m⟩⟩,
      fun _ t => (inj.1.2 _ hz).unique (mem_inter.mp t).1 l⟩
  exact fun _ _ _ l t => inj.2 _ _ _ (mem_inter.mp l).1 (mem_inter.mp t).1

theorem unanswerable (d : Palette N r O C H F) (xm : X ∈ N) (dm : D ∈ N)
    (hx : x ∈ X) (light : Below N (payload X D x) C)
    (stars : ∀ c ∈ C, ∀ b ∈ r, pair c b ∈ F →
      ∃ z ∈ X, pair x z ∈ D ∧ EqualSize N (payload X D z) b) :
    ¬ ∃ f ∈ N, SameDegree N X D r H f := by
  rintro ⟨f,fm,s⟩
  have W := d.space
  have inj := s.1.1
  obtain ⟨y,k,_⟩ := inj.1.2 x hx
  have hy := (pair_mem_prod.mp (inj.1.1 k)).2
  obtain ⟨c,hc,b,br,p,_,bad⟩ := d.diagonal _ hy
  obtain ⟨z,hz,e,sz⟩ := stars _ hc _ br p
  obtain ⟨w,l,_⟩ := inj.1.2 z hz
  have hw := (pair_mem_prod.mp (inj.1.1 l)).2
  have ym := payload_mem' W d.rm d.hm (W.down d.rm hy)
  have wm := payload_mem' W d.rm d.hm (W.down d.rm hw)
  have pm := payload_mem' W xm dm (W.down xm hz)
  have bm := W.down d.rm br
  have u := up_size d.toLimitBase xm dm d.hm fm s l
  obtain ⟨i,m,q,_⟩ := u
  obtain ⟨j,n,v,t⟩ := sz
  refine bad ⟨⟨_,ym,Padding.neighbors,compose_injections W ym
    (payload_mem' W xm dm (W.down xm hx)) (W.down d.rm d.cr) (size_down s k) light⟩,
    _,hw,(s.1.2 _ hx _ hz _ hy _ hw k l).mp e,d.inf _ _ p,_,wm,Padding.neighbors,
    bernstein W wm bm (compose_injections W wm pm bm (size_down s l) ⟨_,n,v⟩) ?_⟩
  exact compose_injections W bm pm wm (EqualSize.reverse W pm bm ⟨_,n,v,t⟩) ⟨_,m,q⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.BranchesFixed
end

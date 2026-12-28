import IU1772PaletteBoundRoom
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.PaletteBound
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices Fusion.Families Fusion.Flips Fusion.Regions Fusion.Words Fusion.Decoding Fusion.LocalTable Fusion.Widths Fusion.Tickets Fusion.Padding Fusion.Palettes Fusion.Diagonals Fusion.BranchesFixed Fusion.Diameters Fusion.Balls Fusion.Blocks Fusion.Accumulation
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}


theorem range_gap (od : OrdinalSet D) (sc : Scale N D L V)
    (ab : Next N a b) (p : RangeAt D V a) : ¬RangeAt D V b := by
  obtain ⟨i,hi,f⟩ := p
  rintro ⟨j,hj,g⟩
  have al := (pair_mem_prod.mp (sc.1.1.1 f)).2
  have bl := (pair_mem_prod.mp (sc.1.1.1 g)).2
  rcases od.2.2 _ hi _ hj with h|h|h
  · obtain ⟨s,sb,_,_,v,_⟩ := (sc.2 j hj b bl g).1 _ h _ al f
    have k : b ∈ b := next_unique v ab ▸ sb
    exact mem_asymm k k
  · have k : a = b := single_value sc.1.1 (h ▸ f) g
    subst b
    exact mem_asymm ab.1 ab.1
  obtain ⟨s,sa,_,_,v,_⟩ := (sc.2 i hi a al f).1 _ h _ bl g
  exact mem_asymm sa (v.2.1.1.1 _ v.1 _ ab.1)

theorem gch_cut (d : LimitBase N r O) (s : Successors N r) (od : OrdinalSet D)
    (sc : Scale N D L V) (ar : ArithmeticPart N D V) (a' : a ∈ r) :
    ∃ t ∈ r, a ∈ t ∧ Infinite N t ∧ ∃ k ∈ r, Next N t k ∧ PowerSize N t k := by
  have W := d.space
  obtain ⟨b,br,i,ab⟩ := greater d s a'
  obtain ⟨c,cr,bc,_⟩ := s _ br i
  by_cases p : RangeAt D V b
  · have j := next_inf i bc
    obtain ⟨k,kr,ck,_⟩ := s _ cr j
    obtain ⟨e,_,ce,_,pow⟩ := ar _ (W.down d.rm cr) j
    exact ⟨_,cr,bc.2.1.1.1 _ bc.1 _ ab,j,_,kr,ck,
      next_unique ce ck ▸ pow (range_gap od sc bc p)⟩
  obtain ⟨e,_,be,_,pow⟩ := ar _ (W.down d.rm br) i
  exact ⟨_,br,ab,i,_,cr,bc,next_unique be bc ▸ pow p⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.PaletteBound
end

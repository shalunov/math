import IU1772LocalTableProduct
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

/-- Internal hypotheses for the ordinary construction at any singular strong limit. -/
structure LimitBase (N r O : ZFSet.{u}) : Prop where
  space : Space N
  ac : Indexing N
  rm : r ∈ N
  sing : Singular N r
  strong : StrongLimit N r
  square : Below N (prod r r) r
  om : O ∈ N
  digits : Digits O

variable (d : LimitBase N r O)
include d

theorem o_lt : O ∈ r := by
  have q := d.sing
  have r₀ := (omega d.space d.om d.digits).2
  exact ord_cut d.digits.1 q.1.1.1 (digits_sub d.digits q.1)
    (fun h => not_regular q (h ▸ r₀))

theorem high : High r r := by
  intro x xr
  have o := d.sing.1.1.1
  have w := o_lt d
  by_cases u : x ∈ O
  · exact ⟨O,w,u⟩
  have s : O ⊆ x := by
    intro y h
    rcases o.2.2 y (o.1 _ w _ h) _ xr with l|l|l
    · exact l
    · exact (u (l ▸ h)).elim
    exact (u (o.2.1 _ w _ h _ l)).elim
  by_contra! no
  have W := d.space
  have m := W.down d.rm xr
  have a := below_insert W d.om d.digits (d.ac _ m) s m
    (identity_below W m (fun _ l => l)) m
  apply d.sing.1.1.2 _ xr
  refine restrict_below W d.rm (insert_mem W m m) m ?_ a
  intro y yr
  apply mem_insert_iff.mpr
  rcases o.2.2 _ yr _ xr with l|l|l
  · exact .inr l
  · exact .inl l
  exact (no y yr l).elim

theorem bounded_pair (i' : i ∈ r) (j' : j ∈ r) : ∃ b ∈ r, i ∈ b ∧ j ∈ b := by
  have o := d.sing.1.1.1
  rcases o.2.2 _ i' _ j' with l|l|l
  · obtain ⟨b,v,w⟩ := high d _ j'
    exact ⟨_,v,o.2.1 _ v _ w _ l,w⟩
  · obtain ⟨b,v,w⟩ := high d _ j'
    exact ⟨_,v,l.symm ▸ w,w⟩
  obtain ⟨b,v,w⟩ := high d _ i'
  exact ⟨_,v,w,o.2.1 _ v _ w _ l⟩

theorem small_ordinal (k : i ∈ r) : SmallIn N r i :=
  ⟨_,k,d.sing.1.1.1.sub k,identity_below d.space (d.space.down d.rm k) (fun _ l => l)⟩

theorem extend_small (am : a ∈ N) (sm : SmallIn N r a) (xm : x ∈ N) :
    SmallIn N r (insert x a) := by
  obtain ⟨i,k,_,w⟩ := sm
  obtain ⟨b,l,u,v⟩ := bounded_pair d k (o_lt d)
  have W := d.space
  have o := d.sing.1.1.1
  have bm := W.down d.rm l
  have im := W.down d.rm k
  have h := compose_injections W am im bm w (identity_below W im (o.2.1 _ l _ u))
  exact ⟨_,l,o.sub l,below_insert W d.om d.digits (d.ac _ bm) (o.2.1 _ l _ v) am h xm⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Widths
end

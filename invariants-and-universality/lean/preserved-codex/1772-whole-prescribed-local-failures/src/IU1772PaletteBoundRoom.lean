import IU1772PaletteBoundRanks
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


def Successors (N r : ZFSet.{u}) :=
  ∀ a ∈ r, Infinite N a → ∃ b ∈ r, Next N a b ∧ Regular N b

theorem successors {P : InternalForcing M} {G : Set P.Conditions}
    (B : GroundZF M) (z : CollectionZF M) (h : Hyp M D L) (om : O ∈ M) (o : Digits O)
    (pr : Preserves M (extension P G)) (rm : r ∈ extension P G) (sg : Singular (extension P G) r)
    (ar : ArithmeticPart (extension P G) D V) :
    Successors (extension P G) r := by
  have W := ground_space P B
  have rg := no_new_ordinals (height P B z) rm sg.1.1.1
  intro a k ia
  obtain ⟨b,bm,ab,_⟩ := ar _ (extension_transitive P G rm k) ia
  exact ⟨_,before_limit W h om o pr rg sg k ia ab,ab,
    next_regular W h om o pr (no_new_ordinals (height P B z) bm ab.2.1.1) ia ab⟩

theorem greater (d : LimitBase N r O) (s : Successors N r) (ar : a ∈ r) :
    ∃ b ∈ r, Infinite N b ∧ a ∈ b := by
  have W := d.space
  have o := d.sing.1.1.1
  obtain ⟨x,xr,ax,ox⟩ := bounded_pair d ar (o_lt d)
  have xm := W.down d.rm xr
  obtain ⟨b,br,ib,f,m,k,_⟩ := cardinalize W d.rm d.sing.1 xm
    ⟨_,xr,identity_below W xm (fun _ l => l)⟩
  have bm := W.down d.rm br
  have ob : O ⊆ b := by
    intro j jO
    by_contra no
    have bo : b ∈ O := by
      rcases o.2.2 _ br _ (o_lt d) with h|h|h
      · exact h
      · exact (no (h.symm ▸ jO)).elim
      exact (no (o.2.1 _ br _ h _ jO)).elim
    exact (omega W d.om d.digits).1.1.2 _ bo (restrict_below W d.om xm bm
      (o.2.1 _ xr _ ox) ⟨_,m,k⟩)
  have inf : Infinite N b := by
    refine ⟨ib,?_⟩
    intro fin
    by_cases eq : O = b
    · exact (omega W d.om d.digits).1.2 (eq.symm ▸ fin)
    have l := ord_cut d.digits.1 ib.1 ob eq
    exact (omega W d.om d.digits).1.2 ⟨d.digits.1,fin.2.2 _ l,
      fun _ w => fin.2.2 _ (ib.1.1 _ l _ w)⟩
  obtain ⟨t,tr,bt,_⟩ := s _ br inf
  refine ⟨_,tr,next_inf inf bt,?_⟩
  rcases o.2.2 _ ar _ tr with h|h|h
  · exact h
  · exact (bt.2.1.2 _ bt.1 (restrict_below W (W.down d.rm tr) xm bm
      (o.2.1 _ xr _ (h ▸ ax)) ⟨_,m,k⟩)).elim
  exact (bt.2.1.2 _ bt.1 (restrict_below W (W.down d.rm tr) xm bm
    (o.2.1 _ xr _ (o.2.1 _ xr _ ax _ h)) ⟨_,m,k⟩)).elim
end MixedBV.Ground.Relative.Native.Signed.Fusion.PaletteBound
end

import IU1772FamiliesAll
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Families
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories Fusion.Tuples Fusion.Indices
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem graph_dichotomy (W : Space N) (ac : Indexing N) (tm : t ∈ N) (em : e ∈ N)
    (te : Next N t e) (sq : Below N (prod t t) t) (pow : PowerSize N t e) :
    ((∃ H ∈ N, Universal N t H) ∧ Minimum N .unrestricted t {∅}) ∨
    ((¬ ∃ H ∈ N, Universal N t H) ∧ Minimum N .unrestricted t e) := by
  by_cases q : ∃ H ∈ N, Universal N t H
  · obtain ⟨H,hm,u⟩ := q
    exact .inl ⟨⟨H,hm,u⟩,minimum_one W tm hm (singleton_mem W (empty_mem W tm)) unit u⟩
  obtain ⟨Y,py⟩ := W.power (W.prod tm tm)
  obtain ⟨F,fm,c⟩ := all_graphs W ac tm py
  refine .inr ⟨q,⟨_,py.1,_,fm,count_tables W tm sq em py pow,c⟩,?_⟩
  intro I im f m r
  exact (split_size W (ac _ em) te (ac _ im)).resolve_right
    (fun b => q (combine_hosts W ac tm im m r b sq))
end MixedBV.Ground.Relative.Native.Signed.Fusion.Families
end

import IU1772HistoriesBound
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Histories
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem universal (W : Space N) (rm : r ∈ N) (ir : Infinite N r)
    (sq : Below N (prod r r) r) (py : Pow N r Y)
    (pr : Pow N (prod Y r) U) (idx : Indexed N U) (nr : Narrow N r) :
    ∃ H ∈ N, Universal N r H := by
  have tr := tree_mem W rm py.1
  have j := join_mem W tr
  obtain ⟨f,fm,inj⟩ := tree_bound W rm ir sq py pr idx nr
  let D := Localmin.pad (Tree r Y) (join (Tree r Y)) r f
  refine ⟨D,pad_mem W tr j rm fm,pad_simple simple_tree inj,?_⟩
  intro a am g
  exact Localmin.trans W rm tr rm (list_mem W rm py.1 am) fm (list_induced W rm ir.1.1 py am g)
    (pad_induced inj)

theorem names_index {P : InternalForcing M} {G : Set P.Conditions}
    (B : GroundZF M) (h : Hyp M D L) (hp : Indexed M P.carrier)
    (g : Generic P G) (pr : Preserves M (extension P G)) (rm : r ∈ M)
    (ir : Infinite M r) (y : Pow (extension P G) r Y)
    (u : Pow (extension P G) (prod Y r) U) :
    Indexed (extension P G) U := by
  have W := ground_space P B
  have V := generic_space B g
  have inc := ground_subset_extension P (B.basic.checkFragment P) g
  have tr : AllIndexed M (extension P G) := by
    rintro a ⟨am,b,bm,ib,w⟩
    exact ⟨inc am,b,inc bm,⟨(pr.1 _ bm).mp ib.1,ib.2⟩,lift_injection inc w⟩
  have ix := self_index W rm ir
  obtain ⟨_,X,xi,k⟩ := ground_index_power B h hp g tr ix y
  have m := V.prod y.1 (inc rm)
  have b := times V y.1 (inc xi.1) (inc rm) (inc rm) k (identity_below V (inc rm) (fun _ l => l))
  exact in_extension V tr (index_power B h hp g tr
    ⟨m,prod X r,Indexed.product W h xi ix,b⟩ u)
end MixedBV.Ground.Relative.Native.Signed.Fusion.Histories
end

module
public import Restriction
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.Convex.Contractible
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI
namespace Branch
open Polynomial Complex
variable {P : Eqn} {r : ℝ}

theorem covering (hm : P.Monic) (reg : ∀ z ∈ disk r, Regular P z) :
    IsCoveringMapOn (proj (P := P) (r := r)) (disk r) := by
  have : CompactSpace (locus P r) := isCompact_iff_compactSpace.mp (compact_locus hm r)
  exact .of_isLocalHomeomorphOn continuous_proj
    ((isLocalHomeomorphOn_iff_isOpenEmbedding_restrict _).mpr (local_proj hm reg))

theorem complete_lifts (hm : P.Monic) (hr : 0 < r) (reg : ∀ z ∈ disk r, Regular P z) :
    CompleteLifts P r := by
  intro v hv w hw
  have : ContractibleSpace (H r) := (convex_H hr).contractibleSpace ⟨v,hv⟩
  have : LocallyPathConnectedSpace (H r) := (open_H r).locallyPathConnectedSpace
  let p : locus P r := ⟨(exp v,w),ball_subset_closedBall hv,hw⟩
  let G : C(↥(H r),ℂ) := ⟨_,continuous_exp.comp continuous_subtype_val⟩
  obtain ⟨F,⟨hF,hG⟩,_⟩ := (covering hm reg).existsUnique_continuousMap_lifts G
    (show proj p = G ⟨v,hv⟩ from rfl) (fun a => ⟨a.property,exp_ne_zero _⟩)
  obtain ⟨f,s,hf⟩ := lift_to_sheet reg F (fun a => congrFun hG a)
  exact ⟨f,s,(hf ⟨v,hv⟩).trans (congrArg (fun q : locus P r => q.val.2) hF)⟩

theorem local_normalization (hm : P.Monic) (hi : Irreducible P) :
    ∃ r > 0, (∀ z ∈ disk r, Regular P z) ∧ Nonempty (Atlas P r) := by
  obtain ⟨r,hr,reg⟩ := regular_disk hm hi
  exact ⟨r,hr,reg,build_atlas hm hr reg (complete_lifts hm hr reg)⟩

/-- Exact ramified branch requested by the previous diagnostic. -/
theorem exceptional_branch (P : Polynomial (Polynomial ℂ)) (hm : P.Monic) (_hd : 0 < P.natDegree)
    (hi : Irreducible P) (b : ℂ)
    (hb : (P.map (Polynomial.evalRingHom (0:ℂ))).eval b = 0) :
    ∃ (e : ℕ) (f : ℂ → ℂ), 0 < e ∧ AnalyticAt ℂ f 0 ∧ f 0 = b ∧
      ∀ᶠ z in 𝓝 (0:ℂ), (P.map (Polynomial.evalRingHom (z^e))).eval (f z) = 0 := by
  obtain ⟨r,hr,_,⟨A⟩⟩ := local_normalization hm hi
  obtain ⟨i,x,hx,hf⟩ := A.all hm hr (mem_ball_self hr) hb
  have hi := A.charts i
  have h := around hi.pos hr
  rw [eq_zero_of_pow_eq_zero hx] at hf
  exact ⟨_,_,hi.pos,hi.analytic 0 (mem_of_mem_nhds h),hf,Filter.eventually_of_mem h hi.root⟩

end Branch
end EAC.ResultI
end

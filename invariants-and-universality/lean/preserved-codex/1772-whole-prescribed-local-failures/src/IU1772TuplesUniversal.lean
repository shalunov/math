import IU1772TuplesTransfer
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
noncomputable section
universe u
namespace MixedBV.Ground.Relative.Native.Signed.Fusion.Tuples
open IUActualGroundForcing ZFSet Thin Spines Hulls Fusion.Uniform Ceiling Collect Fusion.Algebra Fusion.Elementary Fusion.Stations Fusion.Book Fusion.Prefix Fusion.Uniformity Fusion.Anchor Fusion.Placement Fusion.Successor Fusion.Capture Fusion.Roster Fusion.Profiles Fusion.Compat Fusion.Localmin Fusion.Preserve Fusion.Quotient Fusion.Numbers Fusion.Continuum Fusion.Singulars Fusion.Branches Fusion.StationCode Fusion.Admissible Fusion.ChannelSet Fusion.SiteCode Fusion.SiteFamily Fusion.MixedBank Fusion.Realization Fusion.Tails Fusion.Heads Fusion.Easton Fusion.Gaps Fusion.Rectangles Fusion.Jumps Fusion.Stack Fusion.CutSites Fusion.Wires Fusion.Crop Fusion.Compact Fusion.PlanMarks Fusion.RectangleMarks Fusion.Observations Fusion.Boards Fusion.ResolveBits Fusion.Shade Fusion.WalkMarks Fusion.Histories
variable {M N D U A R L V T E J H K i x y z p q r : ZFSet.{u}}
variable {n t e a b c f g j k u v w C O F X Y : ZFSet.{u}}
variable {l s Z I χ κ τ μ ρ σ S : ZFSet.{u}}


variable {B₀ Z₀ Γ Ξ Ω Δ m h : ZFSet.{u}}

theorem by_tuples (W : Space M) (V₀ : Space Z) (V₁ : Space N)
    (sub : M ⊆ Z) (inc : M ⊆ N) (ns : NoShort M Z n) (h : Hyp M D L)
    (dn : D ∈ n) (hi : i ∈ D) (c : Capacity M n t e)
    (cm : C ∈ M) (sm : SmallIn M n C) (ne : ∃ p, p ∈ C)
    (am : A ∈ N) (ac : A ⊆ C)
    (up : ∀ B ∈ M, ∀ y ∈ Z, y ⊆ B → y ∈ N)
    (r : ∀ R ∈ N, Simple t R → ∃ L ∈ Z, ∀ x ∈ t, ∀ y ∈ t,
      pair x y ∈ R ↔ ∃ p ∈ A, pair (pair x y) p ∈ L)
    (hm : H ∈ Z) (u : Universal Z t H) :
    ∃ U ∈ N, Universal N t U ∧ Minimum N .unrestricted t {∅} := by
  have tm := c.upper.idx.1
  have hn := up _ (W.prod tm tm) _ hm (fun _ w => mem_prod.mpr (u.1.1 _ w))
  obtain ⟨X,seq⟩ := W.sequences cm tm
  have xm := inc seq.1
  obtain ⟨p,pm,b⟩ := lift_injection inc (tuple_bound W h dn hi c cm sm seq)
  have m := host_mem V₁ xm am (inc tm) hn
  have k := pad_mem V₁ xm m (inc tm) pm
  have v : Universal N t (Localmin.pad X (host X A t H) t p) := by
    refine ⟨pad_simple (host_simple seq u.1) b,?_⟩
    intro R rm s
    obtain ⟨Y,ym,read⟩ := r R rm s
    obtain ⟨F,fm,fn⟩ := Localmin.arbitrary V₀ (sub tm) u (sub (W.prod cm tm))
      (copies_mem V₀ (sub cm) (sub tm) ym)
      ⟨copies_simple,lift_injection sub (boxes W c cm sm).2⟩
    have g := tuple_inj W V₀ sub ns c.lower.idx c.lower.reg.1.1 cm sm ne tm seq fm fn.1
    have fm' := up _ (W.prod (W.prod cm tm) tm) _ fm fn.1.1.1
    exact Localmin.trans V₁ (inc tm) xm (inc tm) (map_mem V₁ (inc cm) (inc tm) xm fm') pm
      (tuple_induced seq s ac read fn g) (pad_induced b)
  exact ⟨_,k,v,minimum_one V₁ (inc tm) k (singleton_mem V₁ (empty_mem V₁ (inc tm))) unit v⟩
end MixedBV.Ground.Relative.Native.Signed.Fusion.Tuples
end

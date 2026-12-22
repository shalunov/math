module
public import ECCountNormalSection16
public import OrdinaryPhysicalReturn16
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory Matrix Module
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14
variable {n k d p:ℕ}{J:Type}[Fintype J]{B:Set (Vec k)}
theorem FrozenBank.record_upper {τ:Vec (p+1)→CoordRing B→ₐ[ℂ]ℂ}{L:ℝ→Vec (n+1)}{x a}
    (C:FrozenBank B n τ x a L)(inj:Function.Injective C.data.w)(Y:Set (Vec (k+n)))
    (val:∀ω:CoordRing B→ₐ[ℂ]ℂ,ω C.h≠0→C.data.valid Y ω)(lim:Tendsto a atTop (𝓝 x))
    (time:∀ᶠ t:ℝ in atTop,a t 0=(t:ℂ)⁻¹):¬AtLeast (toricSupport C.data.w C.s) Prod.snd (C.data.d+1):=by
  have pv:=(C.incidence inj Y val lim time).1
  have nz:C.s≠0:=by intro eq;exact one_ne_zero (pv.symm.trans (congrFun eq _))
  exact toric_support_upper _ _ (distinct_live inj nz) Subset.rfl

theorem FrozenBank.retained_normal_section {τ:Vec (p+1)→CoordRing B→ₐ[ℂ]ℂ}{L:ℝ→Vec (n+1)}{x a}
    (C:FrozenBank B n τ x a L)(inj:Function.Injective C.data.w)(Y:Set (Vec (k+n)))
    (val:∀ω:CoordRing B→ₐ[ℂ]ℂ,ω C.h≠0→C.data.valid Y ω)(lim:Tendsto a atTop (𝓝 x))
    (time:∀ᶠ t:ℝ in atTop,a t 0=(t:ℂ)⁻¹)(dim:C.data.d≤d)
    (P:Tropical.Cell (Space n))(sub:P.carrier⊆valuedSupport C.data.w C.residue (fun i=>(C.order i:ℝ)))
    (w:Fin n→ℚ)(mem:(fun i=>(w i:ℝ))∈P.carrier)(δ:Space n)(idn:C.s=ratio (C.translateRecord w δ) C.pivot)
    (E:J→FrozenBank B n τ x a L)(ej:∀j,Function.Injective (E j).data.w)(Yj:J→Set (Vec (k+n)))
    (ev:∀j,∀ω:CoordRing B→ₐ[ℂ]ℂ,ω (E j).h≠0→(E j).data.valid (Yj j) ω)(small:∀j,(E j).data.d<d)
    (N:Space n→L[ℝ]Space d)(U:Set (Space d))(op:IsOpen U)(ne:U.Nonempty)
    (patch:U⊆N '' {z|z∈P.S ∧∀j,P.active (fun i=>(w i:ℝ)) j→P.a j z≤0}):
    ∃A⊆toricSupport C.data.w C.s,Model A d ∧∀r:Space d,
      NormalSection A (fun j=>toricSupport (E j).data.w (E j).s) N r:=by
  have fan:=C.retained_fan inj Y val lim time P sub w mem δ idn
  apply irrational_normal_section (toric_support_closed ..) (fun _ h=>h.1)
    (fun high=>C.record_upper inj Y val lim time (high.down (by omega)))
    _ (fun j=>toric_support_closed ..) (fun j high=>(E j).record_upper (ej j) (Yj j) (ev j) lim time (high.down (by have :=small j;omega)))
    N U op ne
  exact patch.trans (image_mono (fun z hz=>fan.2 z hz.1 hz.2))
end EAC.ResultI.Phase15
end

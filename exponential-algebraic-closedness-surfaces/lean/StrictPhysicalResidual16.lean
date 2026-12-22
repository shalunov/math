module
public import StrictResidualPatch16
public import StrictValuedPolyhedra16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Matrix
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {n a s k d:ℕ} {B:Set (Vec k)} {J:Type} [Fintype J]
/-- The genuine residual, transverse complex chart on the exact limiting
original-family Chow support. Every excluded smaller record participates in
the same active block and is avoided by the entire returned germ. -/
theorem FrozenBank.physical_residual {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {L:ℝ→Vec (n+a+1)} {p x}
    (C:FrozenBank B (n+a) τ x p L) (E:J→FrozenBank B (n+a) τ x p L)
    (inj:Function.Injective C.data.w) (ej:∀j,Function.Injective (E j).data.w)
    (Y:Set (Vec (k+(n+a)))) (Yj:J→Set (Vec (k+(n+a))))
    (valid:∀ω:CoordRing B→ₐ[ℂ]ℂ,ω C.h≠0→C.data.valid Y ω)
    (ev:∀j,∀ω:CoordRing B→ₐ[ℂ]ℂ,ω (E j).h≠0→(E j).data.valid (Yj j) ω)
    (dim:C.data.d=s+a) (exc:∀j,(E j).data.d<s+a)
    (lim:Tendsto p atTop (𝓝 x)) (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹)
    (M:ℕ) (r:Fin a→ℝ) (leading:∀i,Tendsto (fun t:ℝ=>(L t i).re/t^(M+1)) atTop (𝓝 (apex (n:=n) r i)))
    (generic:∀v:Row a,scalarPhase v r=0→v=0)
    (P:Tropical.Cell (Space (n+a))) (support:P.carrier⊆valuedSupport C.data.w C.residue (fun i=>(C.order i:ℝ)))
    (w:Fin (n+a)→ℚ) (hw:(fun i=>(w i:ℝ))∈P.carrier) (δ:Space (n+a)) (idn:C.s=ratio (C.translateRecord w δ) C.pivot)
    (big:Matrix (Fin (s+a)) (Fin (n+a)) ℝ) (small:Matrix (Fin s) (Fin n) ℝ)
    (eq:∀v,leftBlock (big.mulVec v)=small.mulVec (leftBlock v))
    (pure:P.Pure (F:=Space (s+a))) (good:P.Good big.mulVecLin.toContinuousLinearMap):
    ∃A:Set (Point n),A⊆residualSupport (toricSupport C.data.w C.s) ∧Model A s ∧
    ∃g:Vec s→Vec n,∃t:Vec s,AnalyticAt ℂ g t ∧Torus (g t) ∧
      (∀ᶠ z in 𝓝 t,(0,g z)∈A ∧∀j,(0,g z)∉residualSupport (toricSupport (E j).data.w (E j).s)) ∧
      invariantForm (small.map (algebraMap ℝ ℂ)) (fun j z=>g z j) t axis≠0:=by
  have cap (D:FrozenBank B (n+a) τ x p L) (inD:Function.Injective D.data.w) (X:Set (Vec (k+(n+a))))
      (ok:∀ω:CoordRing B→ₐ[ℂ]ℂ,ω D.h≠0→D.data.valid X ω):¬AtLeast (toricSupport D.data.w D.s) Prod.snd (D.data.d+1):=by
    have piv:=(D.incidence inD X ok lim time).1
    have nz:D.s≠0:=by intro h;exact one_ne_zero (piv.symm.trans (congrFun h _))
    exact toric_support_upper _ _ (distinct_live inD nz) Subset.rfl
  obtain ⟨U,op,ne,patch⟩:=inward_patch P big.mulVecLin.toContinuousLinearMap pure good hw
  have fan:=C.retained_fan inj Y valid lim time P support w hw δ idn
  apply residual_wedge (toric_support_closed ..) (fun _ hp=>hp.1) (C.active_product lim time M r leading generic)
    (fun lo=>cap C inj Y valid (lo.down (by omega)))
    (fun j=>toricSupport (E j).data.w (E j).s) (fun j=>toric_support_closed ..) (fun j=>(E j).active_product lim time M r leading generic)
    (fun j lo=>cap (E j) (ej j) (Yj j) (ev j) (lo.down (by have := exc j;omega))) big small eq U op ne
  exact patch.trans (image_mono (fun v hv=>fan.2 v hv.1 hv.2))
end EAC.ResultI.Phase15
end

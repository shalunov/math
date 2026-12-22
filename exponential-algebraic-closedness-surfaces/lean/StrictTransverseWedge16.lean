module
public import StrictInwardPatch16
public import StrictFrozenFan16
@[expose] public section
noncomputable section
open Set Filter Topology Matrix
namespace EAC.ResultI.Phase15
open Count.HP StrictCone Return14 Toric16 Toric16.General16 Toric16.FiniteAtlas
variable {n d k:ℕ} {B:Set (Vec k)} {J:Type} [Fintype J]
/-- Full projected one-sided patch of a retained valued cell yields a
genuine transverse holomorphic torus chart on the frozen complex support
avoiding any lower-dimensional exceptional Chow records. -/
theorem FrozenBank.transverse_wedge {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {L:ℝ→Vec (n+1)} {p x}
    (C:FrozenBank B n τ x p L) (inj:Function.Injective C.data.w) (Y:Set (Vec (k+n)))
    (valid:∀ω:CoordRing B→ₐ[ℂ]ℂ,ω C.h≠0→C.data.valid Y ω) (lim:Tendsto p atTop (𝓝 x))
    (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹)
    (P:Tropical.Cell (Space n)) (support:P.carrier⊆valuedSupport C.data.w C.residue (fun i=>(C.order i:ℝ)))
    (w:Fin n→ℚ) (hw:(fun i=>(w i:ℝ))∈P.carrier) (δ:Space n) (idn:C.s=ratio (C.translateRecord w δ) C.pivot)
    (E:J→Set (Point n)) (ec:∀j,ClosedG (E j)) (small:∀j,¬AtLeast (E j) Prod.snd C.data.d)
    (N:Matrix (Fin C.data.d) (Fin n) ℝ) (pure:P.Pure (F:=Space C.data.d)) (good:P.Good N.mulVecLin.toContinuousLinearMap):
    ∃A:Set (Point n),A⊆toricSupport C.data.w C.s ∧Model A C.data.d ∧
    ∃g:Vec C.data.d→Vec n,∃t:Vec C.data.d,AnalyticAt ℂ g t ∧Torus (g t) ∧
      (∀ᶠ z in 𝓝 t,(0,g z)∈A ∧∀j,(0,g z)∉E j) ∧
      invariantForm (N.map (algebraMap ℝ ℂ)) (fun j z=>g z j) t axis≠0:=by
  obtain ⟨U,op,ne,patch⟩:=inward_patch P N.mulVecLin.toContinuousLinearMap pure good hw
  exact C.retained_wedge inj Y valid lim time P support w hw δ idn E ec small N U op ne patch
end EAC.ResultI.Phase15
end

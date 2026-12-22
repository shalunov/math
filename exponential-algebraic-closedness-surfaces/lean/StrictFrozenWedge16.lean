module
public import StrictOutsideExceptions16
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
theorem FrozenBank.retained_wedge {τ:Vec (d+1)→CoordRing B→ₐ[ℂ]ℂ} {L:ℝ→Vec (n+1)} {p x}
    (C:FrozenBank B n τ x p L) (inj:Function.Injective C.data.w) (Y:Set (Vec (k+n)))
    (valid:∀ω:CoordRing B→ₐ[ℂ]ℂ,ω C.h≠0→C.data.valid Y ω) (lim:Tendsto p atTop (𝓝 x))
    (time:∀ᶠ t:ℝ in atTop,p t 0=(t:ℂ)⁻¹)
    (P:Tropical.Cell (Space n)) (support:P.carrier⊆valuedSupport C.data.w C.residue (fun i=>(C.order i:ℝ)))
    (w:Fin n→ℚ) (hw:(fun i=>(w i:ℝ))∈P.carrier) (δ:Space n) (idn:C.s=ratio (C.translateRecord w δ) C.pivot)
    (E:J→Set (Point n)) (ec:∀j,ClosedG (E j)) (small:∀j,¬AtLeast (E j) Prod.snd C.data.d)
    (N:Matrix (Fin C.data.d) (Fin n) ℝ) (U:Set (Space C.data.d)) (op:IsOpen U) (ne:U.Nonempty)
    (patch:U⊆N.mulVec '' {u|u∈P.S∧∀j,P.active (fun i=>(w i:ℝ)) j→P.a j u≤0}):
    ∃A:Set (Point n),A⊆toricSupport C.data.w C.s ∧Model A C.data.d ∧
    ∃g:Vec C.data.d→Vec n,∃t:Vec C.data.d,AnalyticAt ℂ g t ∧Torus (g t) ∧
      (∀ᶠ z in 𝓝 t,(0,g z)∈A ∧∀j,(0,g z)∉E j) ∧
      invariantForm (N.map (algebraMap ℝ ℂ)) (fun j z=>g z j) t axis≠0:=by
  have ini:=C.retained_fan inj Y valid lim time P support w hw δ idn
  have piv:=(C.incidence inj Y valid lim time).1
  have nz:C.s≠0:=by intro h;exact one_ne_zero (piv.symm.trans (congrFun h _))
  apply outside_exceptions _ (toric_support_closed ..) (fun _ h=>h.1) (toric_support_upper _ _ (distinct_live inj nz) Subset.rfl) E ec small N U op ne
  exact patch.trans (image_mono (fun u hu=>ini.2 u hu.1 hu.2))
end EAC.ResultI.Phase15
end

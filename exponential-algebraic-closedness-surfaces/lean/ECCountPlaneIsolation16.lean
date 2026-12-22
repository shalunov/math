module
public import ECCountExhaustiveSection16
@[expose] public section
noncomputable section
open Set Filter Topology Metric Module Matrix
namespace EAC.ResultI.Phase15
open EAC.ResultI.Count HP StrictCone Return14 Toric16 Toric16.FiniteAtlas Toric16.General16 Normal14
variable {n d a:ℕ}{J:Type}[Fintype J]{W:Set (Point n)}{E:J→Set (Point n)}{N:Space n→L[ℝ]Space d}{r:Space d}
/-- Isolated intersection with the entire toric support on the affine
complex translate of the actual complementary plane, including all other
irreducible components. Uses local injectivity of exp, never global. -/
theorem ExhaustedSection.isolates (S:ExhaustedSection W E N r)
    (L:Vec a→L[ℂ]Vec n)(inj:Function.Injective L)(ker:∀z,extendReal N.toLinearMap (L z)=0):
    ∀ᶠz in 𝓝 (0:Vec a),(0,expo (S.g 0+L z))∈W ↔ z=0:=by
  let q:=S.g 0
  let x (z:Vec a):=q+L z
  let y:=expo∘x
  have atx:x 0=q:=by simp [x]
  have aty:y 0=expo q:=congrArg expo atx
  have cx:Tendsto x (𝓝 0) (𝓝 q):=atx ▸ (continuous_const.add L.continuous).continuousAt.tendsto
  have cy:Tendsto y (𝓝 0) (𝓝 (expo q)):=(expo_analytic q).continuousAt.tendsto.comp cx
  have cs:Tendsto (S.s∘y) (𝓝 0) (𝓝 0):=S.anchor ▸ S.continuous.tendsto.comp cy
  have cg:Tendsto (S.g∘S.s∘y) (𝓝 0) (𝓝 q):=S.analytic.continuousAt.tendsto.comp cs
  obtain ⟨e,_,left,_⟩:=analytic_inverse_germ (expo_analytic q) (expo_inj_diff q)
  filter_upwards [cx.eventually left,cg.eventually left,cy.eventually S.exhaustive,cs.eventually S.patch] with z e1 e2 ex good
  change (0,y z)∈W ↔z=0
  constructor
  · intro mem
    have eq:S.g (S.s (y z))=x z:=e2.symm.trans ((congrArg e (ex mem)).trans e1)
    have sn:S.s (y z)=0:=by
      have gg:extendReal N.toLinearMap (S.g (S.s (y z))-q)=S.s (y z):=good.2.2
      rw [←gg,eq];change extendReal N.toLinearMap (q+L z-q)=0;rw [add_sub_cancel_left];exact ker z
    rw [sn] at eq
    apply inj
    change L z=L 0
    rw [map_zero];exact (add_eq_left.mp eq.symm)
  · rintro rfl;rw [aty];exact S.patch.self_of_nhds.1

end EAC.ResultI.Phase15
end



module
public import StrictAtlasCancellation15
@[expose] public section
noncomputable section
open Set Filter Topology Metric MeasureTheory
namespace EAC.ResultI.StrictCone.Atlas15
variable {I:Type} [Fintype I] {d n:ℕ}
abbrev E (d:ℕ) := Vec (d+1)

/-- Coordinate expressions of a finite partition on the full-measure regular
overlaps of the atlas. Only local support, ordinary derivative and coordinate
change statements occur here; no integral identity is an atlas hypothesis. -/
structure FluxAtlas (P:Matrix (Fin (d+1)) (Fin n) ℂ) (g:I→Fin n→E d→ℂ) where
  w : I→I→E d→ℂ
  O : I→I→Set (E d)
  φ : I→I→E d→E d
  ms : ∀i j,MeasurableSet (O i j)
  image : ∀i j,φ i j '' O i j=O j i
  inj : ∀i j,InjOn (φ i j) (O i j)
  hol : ∀i j x,x∈O i j→DifferentiableAt ℂ (φ i j) x
  wm : ∀i j,AEStronglyMeasurable (w i j) volume
  wb : ∀i j,∀ᵐ x ∂volume,‖w i j x‖≤1
  -- w k i is weight k expressed in chart i.
  part : ∀i,∀ᵐ x ∂volume,testedFlux (w i i) P (g i) x≠0→∑j,w j i x=1
  dpart : ∀j,∀ᵐ x ∂volume,w j j x≠0→(∀i,DifferentiableAt ℝ (w i j) x) ∧
    (fun y=>∑i,w i j y)=ᶠ[𝓝 x](fun _=>1)
  source : ∀i j,∀ᵐ x ∂volume,x∉O i j→w j i x*testedFlux (w i i) P (g i) x=0
  target : ∀i j,∀ᵐ x ∂volume,x∉O j i→w j j x*testedFlux (w i j) P (g j) x=0
  weights : ∀i j x,x∈O j i→w j j x=w j i (φ j i x)
  change : ∀i j x,x∈O j i→testedFlux (w i j) P (g j) x=
    (‖(fderiv ℂ (φ j i) x).det‖^2:ℝ)*testedFlux (w i i) P (g i) (φ j i x)

theorem FluxAtlas.flux_integral_zero {P:Matrix (Fin (d+1)) (Fin n) ℂ} {g:I→Fin n→E d→ℂ}
    (T:FluxAtlas P g) (h:∀i,Integrable (testedFlux (T.w i i) P (g i))) :
    ∑i, (∫x,testedFlux (T.w i i) P (g i) x)=0 := by
  let B (i j:I) (x:E d):=T.w j i x*testedFlux (T.w i i) P (g i) x
  let C (i j:I) (x:E d):=T.w j j x*testedFlux (T.w i j) P (g j) x
  have iB (i j:I):Integrable (B i j):=(h i).bdd_mul (T.wm j i) (T.wb j i)
  have trans (i j:I):(IntegrableOn (B i j) (T.O i j) ↔ IntegrableOn (C i j) (T.O j i)) ∧
      (∫x in T.O i j,B i j x)=∫x in T.O j i,C i j x := by
    rw [←T.image j i]
    apply density_transfer (T.ms j i) (T.φ j i) (T.inj j i) (T.hol j i)
    intro x hx;dsimp [B,C];rw [T.weights _ _ _ hx,T.change _ _ _ hx];ring
  have iC (i j:I):Integrable (C i j):=by
    have on:=((trans i j).1.mp (iB i j).integrableOn).integrable_indicator (T.ms j i)
    apply on.congr
    filter_upwards [T.target i j] with x hx
    by_cases xj:x∈T.O j i <;> simp [xj,C,hx]
  have pair (i j:I):(∫x,B i j x)=∫x,C i j x:=by
    rw [←setIntegral_eq_integral_of_ae_compl_eq_zero (T.source i j),←setIntegral_eq_integral_of_ae_compl_eq_zero (T.target i j)]
    exact (trans i j).2
  have left (i:I):(∫x,testedFlux (T.w i i) P (g i) x)=∑j,∫x,B i j x:=by
    rw [←integral_finsetSum Finset.univ (fun j _=>iB i j)]
    apply integral_congr_ae;filter_upwards [T.part i] with x hx
    dsimp [B];rw [←Finset.sum_mul]
    by_cases hz:testedFlux (T.w i i) P (g i) x=0
    · simp [hz]
    rw [hx hz,one_mul]
  have right (j:I):(∑i,∫x,C i j x)=0:=by
    rw [←integral_finsetSum Finset.univ (fun i _=>iC i j)]
    apply integral_eq_zero_of_ae
    filter_upwards [T.dpart j] with x hx;dsimp [C];rw [←Finset.mul_sum]
    by_cases hz:T.w j j x=0
    · simp [hz]
    rw [flux_sum_zero _ P (g j) x 1 (hx hz).1 (hx hz).2,mul_zero]
  simp_rw [left,pair];rw [Finset.sum_comm];simp [right]

theorem FluxAtlas.mass_zero {P:Matrix (Fin (d+1)) (Fin n) ℂ} {g:I→Fin n→E d→ℂ}
    (T:FluxAtlas P g) (h:∀i,Integrable (testedFlux (T.w i i) P (g i)))
    (localMass:∀i,(∫x,T.w i i x*(‖invariantForm P (g i) x axis‖^2:ℝ))=
      -∫x,testedFlux (T.w i i) P (g i) x):
    ∑i, (∫x,T.w i i x*(‖invariantForm P (g i) x axis‖^2:ℝ))=0 := by
  simp_rw [localMass];rw [Finset.sum_neg_distrib,T.flux_integral_zero h,neg_zero]
end EAC.ResultI.StrictCone.Atlas15
end

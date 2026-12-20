module

public import SKOriginalCommonRingGaussian
import all SKOriginalCalendarClosedTrace

@[expose] public section


noncomputable section
open Set Filter Finset MeasureTheory
open scoped ENNReal InnerProductSpace lp
namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J] {Ω : J→ℝ}

open Lean in
macro "calPrivate " f:ident : term =>
  pure (mkIdent (((Lean.Name.num `_private.SKOriginalCalendarClosedTrace 0) ++ `SK.PhysicalRenewal.Mehl) ++ f.getId))

/-- The genuine physical Gaussian calendar with an independent actual
oscillator force on each interval. This form can accommodate every
selected spin and both unequal slab coefficients. -/
def r102VariableDrivenKernel (hΩ : ∀j,0<Ω j) (f : ℕ→J→ℝ)
    (d : ℕ→{t : ℝ // 0<t}) (a : J→ℝ) (ha : ∀j,0<a j) :
    (n : ℕ)→ (∀ j i,i≤n→a j≤diagRate (Ω j) (d i)/8) →
      BoundedPhysicalKernel (gaussianCalendarWeight a)
  | 0,b => finiteDrivenBoundedPhysical hΩ (d 0).property (f 0) a (fun j=>b j 0 le_rfl)
  | n+1,b =>
    (BoundedPhysicalKernel.comp (gaussianCalendarWeight_nonneg a) (gaussianCalendarWeight_meas a)
      (gaussianCalendarWeight_memLp a ha)
      (finiteDrivenBoundedPhysical hΩ (d (n+1)).property (f (n+1)) a (fun j=>b j _ le_rfl))
      (r102VariableDrivenKernel hΩ f d a ha n (fun j i hi => b j i (hi.trans (Nat.le_succ n)))))

def r102VariableSpatialWord (hΩ : ∀ j,0<Ω j) (f : ℕ→J→ℝ)
    (d : ℕ→{t : ℝ // 0<t}) (x : FiniteBathSpatial J) : ℕ→FiniteBathSpatial J
  | 0=>finiteDrivenHeatOp hΩ (d 0).property (f 0) x
  | n+1=>finiteDrivenHeatOp hΩ (d (n+1)).property (f (n+1))
      (r102VariableSpatialWord hΩ f d x n)

theorem r102_variable_kernel_action (hΩ : ∀j,0<Ω j) (f : ℕ→J→ℝ)
    (d : ℕ→{t : ℝ // 0<t}) (a : J→ℝ) (ha : ∀j,0<a j) (n : ℕ)
    (hcut : ∀ j i,i≤n→a j≤diagRate (Ω j) (d i)/8) (u : FiniteBathSpatial J) :
    ((r102VariableDrivenKernel hΩ f d a ha n hcut).toPhysical
      (gaussianCalendarWeight_meas a) (gaussianCalendarWeight_memLp a ha)).operator u =
        r102VariableSpatialWord hΩ f d u n := by
  induction n generalizing u with
  | zero =>
    rw [r102VariableDrivenKernel,r102VariableSpatialWord,(calPrivate physicalDriven_as_bounded_operator) (ha:=ha)]
  | succ n hn =>
    rw [r102VariableDrivenKernel,BoundedPhysicalKernel.physical_operator_comp,
      ContinuousLinearMap.comp_apply,(calPrivate physicalDriven_as_bounded_operator) (ha:=ha),hn,
      r102VariableSpatialWord]

theorem r102_variable_kernel_modes (hΩ : ∀j,0<Ω j)
    (f : ℕ→J→ℝ) (d : ℕ→{t : ℝ // 0<t}) (a : J→ℝ) (ha : ∀j,0<a j) (n : ℕ)
    (hcut : ∀ j i,i≤n→a j≤diagRate (Ω j) (d i)/8) (x y : J→ℝ) :
    (r102VariableDrivenKernel hΩ f d a ha n hcut).value x y =
      ∏ j,scalarDrivenCalendarWord (Ω j) (fun k=>d k) (fun k=>f k j) n (x j) (y j) := by
  induction n generalizing x y with
  | zero => rfl
  | succ n hn =>
    let P (z : J→ℝ) := (r102VariableDrivenKernel hΩ f d a ha n
      (fun j i hi=>hcut j i (hi.trans (Nat.le_succ n)))).value z y
    have hP (z : J→ℝ) : P z =
      ∏ j,scalarDrivenCalendarWord (Ω j) (fun k=>d k) (fun k=>f k j) n (z j) (y j) :=
      hn _ z y
    change (∫ z,finiteDrivenKernel Ω (f (n+1)) (d (n+1)) x z*P z)=_
    simp_rw [hP,finiteDrivenKernel,←Finset.prod_mul_distrib]
    let R (j : J) (z : ℝ) :=
      drivenKernel (Ω j) (d (n+1)) (f (n+1) j) (x j) z *
        scalarDrivenCalendarWord (Ω j) (fun k=>d k) (fun k=>f k j) n z (y j)
    change (∫ z : J→ℝ,∏ j,R j (z j))=∏ j,∫ z,R j z
    exact integral_fintype_prod_volume_eq_prod (𝕜:=ℝ) (ι:=J) (E:=fun _=>ℝ) R

def r102VariableModeAction {N : ℕ} (Ω : J→ℝ) (D : Fin (N+1)→ℝ)
    (F : Fin (N+1)→J→ℝ) : ℝ :=
  ∑ l,(∑ i,∑ j,F i l*F j l*actualContinuousGreenBlock (Ω l) D i j)/2

theorem r102_variable_closed_kernel_ring (hΩ : ∀j,0<Ω j)
    (f g : ℕ→J→ℝ) (d e : ℕ→{t : ℝ // 0<t}) (a : J→ℝ) (ha : ∀j,0<a j) (n m : ℕ)
    (hd : ∀ j i,i≤n→a j≤diagRate (Ω j) (d i)/8)
    (he : ∀ j i,i≤m→a j≤diagRate (Ω j) (e i)/8) :
    let D := fun i : Fin (n+1+m+1)=>twoSlabLengths (fun k=>(d k:ℝ)) (fun k=>(e k:ℝ)) n i
    let F := fun i : Fin (n+1+m+1)=>twoSlabLengths f g n i
    (∫ x,∫ y,(r102VariableDrivenKernel hΩ g e a ha m he).value y x *
      (r102VariableDrivenKernel hΩ f d a ha n hd).value x y) =
      Real.exp (r102VariableModeAction Ω D F) *
        freeSpatialOscillatorFactor Ω (orderedClockSum (fun k=>d k) n+orderedClockSum (fun k=>e k) m) := by
  intro D F
  simp_rw [r102_variable_kernel_modes hΩ g e a ha m he,
    r102_variable_kernel_modes hΩ f d a ha n hd,←Finset.prod_mul_distrib]
  let A (j : J) (x y : ℝ) :=
    scalarDrivenCalendarWord (Ω j) (fun k=>e k) (fun k=>g k j) m y x *
    scalarDrivenCalendarWord (Ω j) (fun k=>d k) (fun k=>f k j) n x y
  change (∫ x : J→ℝ,∫ y : J→ℝ,∏ j,A j (x j) (y j))=_
  have hA (x : J→ℝ) : (∫ y : J→ℝ,∏ j,A j (x j) (y j))=∏ j,∫ y,A j (x j) y :=
    integral_fintype_prod_volume_eq_prod (𝕜:=ℝ) (ι:=J) (E:=fun _=>ℝ) (fun j y=>A j (x j) y)
  simp_rw [hA]
  rw [integral_fintype_prod_volume_eq_prod (𝕜:=ℝ) (ι:=J) (E:=fun _=>ℝ)
    (fun j x=>∫ y,A j x y)]
  have h (l : J) := scalar_twoSlab_continuous_influence (hΩ l) d e
    (fun k=>f k l) (fun k=>g k l) n m
  simp_rw [A,h]
  have hforce (l : J) (i : Fin (n+1+m+1)) :
      twoSlabLengths (fun k=>f k l) (fun k=>g k l) n i=F i l := by
    unfold F twoSlabLengths
    split <;> rfl
  simp_rw [hforce,Finset.prod_mul_distrib,←Real.exp_sum]
  rfl

/-- Basis trace of the literal product of the two differently driven
spatial operators, not a product of their traces. -/
theorem r102_variable_two_slab_spatial_trace (hΩ : ∀j,0<Ω j)
    (f g : ℕ→J→ℝ) (d e : ℕ→{t : ℝ // 0<t}) (n m : ℕ)
    {I : Type*} [Countable I] (b : HilbertBasis I ℝ (FiniteBathSpatial J)) :
    let D := fun i : Fin (n+1+m+1)=>twoSlabLengths (fun k=>(d k:ℝ)) (fun k=>(e k:ℝ)) n i
    let F := fun i : Fin (n+1+m+1)=>twoSlabLengths f g n i
    (∑' i,⟪b i,r102VariableSpatialWord hΩ g e (r102VariableSpatialWord hΩ f d (b i) n) m⟫_ℝ) =
      Real.exp (r102VariableModeAction Ω D F) *
        freeSpatialOscillatorFactor Ω (orderedClockSum (fun k=>d k) n+orderedClockSum (fun k=>e k) m) := by
  intro D F
  obtain ⟨a,ha,hd⟩ := finite_calendar_common_weight hΩ d n
  obtain ⟨c,hc,he⟩ := finite_calendar_common_weight hΩ e m
  let A (j : J) := min (a j) (c j)
  have hA (j : J) : 0<A j := lt_min (ha j) (hc j)
  have hD (j : J) (i : ℕ) (hi : i≤n) :=
    (min_le_left (a j) (c j)).trans (hd j i hi)
  have hE (j : J) (i : ℕ) (hi : i≤m) :=
    (min_le_right (a j) (c j)).trans (he j i hi)
  have h := BoundedPhysicalKernel.closed_physical_pair_trace
    (gaussianCalendarWeight_meas A) (gaussianCalendarWeight_memLp A hA) b
    (r102VariableDrivenKernel hΩ g e A hA m hE)
    (r102VariableDrivenKernel hΩ f d A hA n hD)
  simp_rw [r102_variable_kernel_action] at h
  exact h.trans (r102_variable_closed_kernel_ring hΩ f g d e A hA n m hD hE)

#print axioms r102_variable_kernel_action
#print axioms r102_variable_closed_kernel_ring
#print axioms r102_variable_two_slab_spatial_trace
end SK.PhysicalRenewal.Mehl

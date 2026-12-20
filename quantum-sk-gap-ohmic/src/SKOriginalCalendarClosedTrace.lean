module

public import SKOriginalCalendarBasis
public import SKMehlerDrivenSeparable
public import SKPhysicalBoundedTrace

@[expose] public section


noncomputable section
open Set Filter Finset MeasureTheory
open scoped ENNReal InnerProductSpace lp

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J]

private theorem physicalDriven_as_bounded_operator {Ω : J→ℝ} {t : ℝ}
    (hΩ : ∀j,0<Ω j) (ht : 0<t) (f a : J→ℝ) (ha : ∀j,0<a j)
    (hcut : ∀j,a j≤diagRate (Ω j) t/8) :
    ((finiteDrivenBoundedPhysical hΩ ht f a hcut).toPhysical
      (gaussianCalendarWeight_meas a) (gaussianCalendarWeight_memLp a ha)).operator =
        finiteDrivenHeatOp hΩ ht f := by
  apply ContinuousLinearMap.ext
  intro u
  apply Lp.ext
  filter_upwards [((finiteDrivenBoundedPhysical hΩ ht f a hcut).toPhysical
    (gaussianCalendarWeight_meas a) (gaussianCalendarWeight_memLp a ha)).operator_ae u,
    (finiteDrivenL2Kernel hΩ ht f).operator_ae u] with x hx hy
  unfold finiteDrivenHeatOp
  rw [hx,hy]
  rfl

omit [Fintype J] in
/-- A finite actual calendar admits a common strictly positive physical
Gaussian envelope in each literal oscillator coordinate. No such uniform
weight is asserted for a family of calendars approaching zero intervals. -/
theorem finite_calendar_common_weight {Ω : J→ℝ} (hΩ : ∀j,0<Ω j)
    (d : ℕ→{t : ℝ // 0<t}) (n : ℕ) :
    ∃ a : J→ℝ, (∀ j,0<a j) ∧ ∀ j i, i≤n → a j≤diagRate (Ω j) (d i) / 8 := by
  classical
  let S (j : J) := (Finset.range (n+1)).image (fun i => diagRate (Ω j) (d i) / 8)
  have hS (j : J) : (S j).Nonempty := ⟨_,Finset.mem_image.mpr ⟨0,Finset.mem_range.mpr (by omega),rfl⟩⟩
  let a (j : J) := (S j).min' (hS j)
  refine ⟨a,?_,?_⟩
  · intro j
    obtain ⟨i,hi,he⟩ := Finset.mem_image.mp (Finset.min'_mem (S j) (hS j))
    change 0<(S j).min' (hS j)
    rw [←he]
    have hh := diagRate_pos (hΩ j) (d i).property
    positivity
  · intro j i hi
    exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩)

variable {Ω : J→ℝ}

/-- Actual recursively convolved spatial word of the literal physical
Gaussian intervals; the final elapsed-time rate is not approximated. -/
def physicalCalendarKernel (hΩ : ∀j,0<Ω j) (g : J→ℝ) (s : Bool)
    (d : ℕ→{t : ℝ // 0<t}) (a : J→ℝ) (ha : ∀j,0<a j) :
    (n : ℕ)→ (∀ j i, i≤n → a j≤diagRate (Ω j) (d i)/8) →
      BoundedPhysicalKernel (gaussianCalendarWeight a)
  | 0,b => finiteDrivenBoundedPhysical hΩ (d 0).property (physicalSpinForce Ω g s) a (fun j => b j 0 le_rfl)
  | n+1,b =>
    (BoundedPhysicalKernel.comp (gaussianCalendarWeight_nonneg a) (gaussianCalendarWeight_meas a)
      (gaussianCalendarWeight_memLp a ha)
      (finiteDrivenBoundedPhysical hΩ (d (n+1)).property
        (physicalSpinForce Ω g (spinAfter s (n+1))) a (fun j => b j (n+1) le_rfl))
      (physicalCalendarKernel hΩ g s d a ha n (fun j i hi => b j i (hi.trans (Nat.le_succ n)))))

theorem physical_calendar_kernel_action (hΩ : ∀j,0<Ω j) (g : J→ℝ) (s : Bool)
    (d : ℕ→{t : ℝ // 0<t}) (a : J→ℝ) (ha : ∀j,0<a j) (n : ℕ)
    (hcut : ∀ j i, i≤n → a j≤diagRate (Ω j) (d i)/8)
    (u : FiniteBathSpatial J) :
    ((physicalCalendarKernel hΩ g s d a ha n hcut).toPhysical
      (gaussianCalendarWeight_meas a) (gaussianCalendarWeight_memLp a ha)).operator u =
      physicalCalendarWord Ω g hΩ s d u n := by
  induction n generalizing u with
  | zero =>
      rw [physicalCalendarKernel,physicalCalendarWord,physicalDriven_as_bounded_operator (ha:=ha)]
  | succ n hn =>
      rw [physicalCalendarKernel,BoundedPhysicalKernel.physical_operator_comp,
        ContinuousLinearMap.comp_apply,physicalDriven_as_bounded_operator (ha:=ha),hn,physicalCalendarWord]

/-- Exact finite-calendar Hilbert-space Gibbs word diagonal in the original
spin sector, as the closed real physical kernel trace. All actual flip and
normal-ordering scalars are explicit. Two or more positive gaps make the
trace split nonempty on both sides, without collapsing coincident times. -/
theorem original_calendar_closed_physical_trace (hΩ : ∀j,0<Ω j) (Γ : ℝ) (g : J→ℝ)
    (s : Bool) (d : ℕ→{t : ℝ // 0<t}) (a : J→ℝ) (ha : ∀j,0<a j) (n : ℕ)
    (hcut : ∀ j i, i≤n+1 → a j≤diagRate (Ω j) (d i)/8)
    (U : FiniteBathFock J ≃ₗᵢ[ℝ] FiniteBathSpatial J)
    (hU : ∀ z,U (finiteFockCoherent z)=finiteSpatialLp hΩ z) :
    (∑' q : J→ℕ, ⟪originalSpinPlace s (lp.single 2 q 1),
      originalCalendarWord Ω g hΩ Γ d (originalSpinPlace s (lp.single 2 q 1)) (n+1)⟫_ℝ) =
      if Even (n+1) then
        (Γ^(n+1)*Real.exp ((∑ i∈range (n+1+1), (d i : ℝ))*zeroPoint Ω)) *
          ∫ x,∫ y,finiteDrivenKernel Ω (physicalSpinForce Ω g (spinAfter s (n+1))) (d (n+1)) y x *
            (physicalCalendarKernel hΩ g s d a ha n (fun j i hi => hcut j i (hi.trans (Nat.le_succ n)))).value x y
      else 0 := by
  rw [original_calendar_occupation_trace hΩ Γ g s d U hU]
  split
  · let b : HilbertBasis (J→ℕ) ℝ (FiniteBathSpatial J) := HilbertBasis.ofRepr U.symm
    let k := finiteDrivenBoundedPhysical hΩ (d (n+1)).property
      (physicalSpinForce Ω g (spinAfter s (n+1))) a (fun j => hcut j (n+1) le_rfl)
    let l := physicalCalendarKernel hΩ g s d a ha n (fun j i hi => hcut j i (hi.trans (Nat.le_succ n)))
    have hb (q : J→ℕ) : b q=U (lp.single 2 q 1) := by
      refine (b.repr_symm_single q).symm.trans ?_
      change U.symm.symm (lp.single 2 q 1)=_
      rw [LinearIsometryEquiv.symm_symm]
    have h := BoundedPhysicalKernel.closed_physical_pair_trace (gaussianCalendarWeight_meas a)
      (gaussianCalendarWeight_memLp a ha) b k l
    have hl (u : FiniteBathSpatial J) :
        (l.toPhysical (gaussianCalendarWeight_meas a) (gaussianCalendarWeight_memLp a ha)).operator u =
          physicalCalendarWord Ω g hΩ s d u n :=
      physical_calendar_kernel_action hΩ g s d a ha n
        (fun j i hi => hcut j i (hi.trans (Nat.le_succ n))) u
    simp_rw [hb,hl] at h
    have hh (u : FiniteBathSpatial J) :
        ((k.toPhysical (gaussianCalendarWeight_meas a) (gaussianCalendarWeight_memLp a ha)).operator)
          (physicalCalendarWord Ω g hΩ s d u n) = physicalCalendarWord Ω g hΩ s d u (n+1) := by
      unfold k
      rw [physicalDriven_as_bounded_operator (ha:=ha),physicalCalendarWord]
    simp_rw [hh] at h
    congr 1
  · rfl

#print axioms finite_calendar_common_weight
#print axioms physical_calendar_kernel_action
#print axioms original_calendar_closed_physical_trace
end SK.PhysicalRenewal.Mehl

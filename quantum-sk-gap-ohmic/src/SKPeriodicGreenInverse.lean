module

public import SKMehlerEndpointPrecision
public import SKMehlerEndpointFlux

@[expose] public section


noncomputable section
open Set Filter Finset

namespace SK.PhysicalRenewal.Mehl
variable {J : Type*} [Fintype J]

def leftClockFlux (Ω d x y : ℝ) : ℝ :=
  (Ω/Real.sinh (Ω*d))*(Real.cosh (Ω*d)*x-y)

def rightClockFlux (Ω d x y : ℝ) : ℝ :=
  (Ω/Real.sinh (Ω*d))*(Real.cosh (Ω*d)*y-x)

private theorem calendar_precision_flux_sum (Ω : ℝ) (d : J→ℝ) (e : J ≃ J)
    (x y : J→ℝ) :
    calendarPrecision Ω d e x y =
      ∑ i, (leftClockFlux Ω (d i) (x i) (x (e i))+
        rightClockFlux Ω (d (e.symm i)) (x (e.symm i)) (x i))*y i := by
  let L (i : J) := leftClockFlux Ω (d i) (x i) (x (e i))
  let R (i : J) := rightClockFlux Ω (d i) (x i) (x (e i))
  have hR : (∑ i,R i*y (e i)) = ∑ i,R (e.symm i)*y i := by
    apply Finset.sum_equiv e (by simp)
    intro i _
    rw [Equiv.symm_apply_apply]
  have hK : calendarPrecision Ω d e x y = ∑ i, (L i*y i+R i*y (e i)) := by
    change (∑ i, (Ω/Real.sinh (Ω*d i))*
      (Real.cosh (Ω*d i)*(x i*y i+x (e i)*y (e i))-x i*y (e i)-x (e i)*y i)) = _
    apply Finset.sum_congr rfl
    intro i _
    unfold L R leftClockFlux rightClockFlux
    ring
  rw [hK,Finset.sum_add_distrib,hR,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold L R
  rw [Equiv.apply_symm_apply,add_mul]

private theorem loopGreen_periodic_endpoint {Ω β : ℝ} : loopGreen Ω β β=loopGreen Ω β 0 := by
  unfold loopGreen
  rw [show Ω*(β-β/2)= -(Ω*(0-β/2)) by ring,Real.cosh_neg]

/-- A finite periodic calendar referenced to one of its actual endpoints.
There is one seam (the arc ending at the chosen endpoint), and all other
arcs carry their original positive physical lengths. No unit-clock
reparametrization is permitted. -/
structure RootedPeriodicClock (d : J→ℝ) (β : ℝ) (next : J ≃ J) (root : J) where
  time : J→ℝ
  start : time root=0
  ordinary : ∀ i,next i≠root → time (next i)=time i+d i
  seam : ∀ i,next i=root → time i+d i=β

/-- Exact inverse column of the actual Mehler endpoint precision, for a
finite physical calendar traversing one circle. The seam contributes
the checked derivative jump of one; every other row cancels exactly.
This handles one- and two-site calendars as well. -/
theorem actual_periodic_green_precision_column {Ω β : ℝ}
    (hΩ : 0<Ω) (hβ : 0<β) (d : J→ℝ) (hd : ∀i,0<d i)
    (next : J ≃ J) (root : J) (C : RootedPeriodicClock d β next root)
    (v : J→ℝ) :
    calendarPrecision Ω d next (fun i => loopGreen Ω β (C.time i)) v=v root := by
  classical
  let x (i : J) := loopGreen Ω β (C.time i)
  let p (i : J) := loopGreenPrime Ω β (C.time i)
  have he (i : J) : x (next i)=oscillEndpoint Ω (x i) (p i) (d i) := by
    by_cases hi : next i=root
    · have hf := loopGreen_flow hΩ hβ (C.time i) (d i)
      rw [C.seam i hi,loopGreen_periodic_endpoint] at hf
      change loopGreen Ω β (C.time (next i)) = _
      rw [hi,C.start]
      exact hf
    · change loopGreen Ω β (C.time (next i)) = _
      rw [C.ordinary i hi]
      exact loopGreen_flow hΩ hβ _ _
  have hL (i : J) : leftClockFlux Ω (d i) (x i) (x (next i)) = -p i := by
    rw [he i]
    exact periodic_precision_left_flux hΩ (hd i) _ _
  have hR (i : J) : rightClockFlux Ω (d i) (x i) (x (next i)) =
      if next i=root then loopGreenPrime Ω β β else p (next i) := by
    rw [he i]
    unfold rightClockFlux
    rw [periodic_precision_right_flux hΩ (hd i),←loopGreenPrime_flow hΩ hβ]
    by_cases hi : next i=root
    · rw [if_pos hi,C.seam i hi]
    · rw [if_neg hi,←C.ordinary i hi]
  change calendarPrecision Ω d next x v=_
  rw [calendar_precision_flux_sum]
  have hRback (i : J) : rightClockFlux Ω (d (next.symm i)) (x (next.symm i)) (x i) =
      if i=root then loopGreenPrime Ω β β else p i := by
    simpa only [Equiv.apply_symm_apply] using hR (next.symm i)
  simp_rw [hL,hRback]
  have hsum (i : J) : (-p i+(if i=root then loopGreenPrime Ω β β else p i))*v i =
      if i=root then v i else 0 := by
    by_cases hi : i=root
    · subst i
      simp only [if_true]
      change (-loopGreenPrime Ω β (C.time root)+loopGreenPrime Ω β β)*v root=_
      rw [C.start,add_comm,←sub_eq_add_neg,loopGreen_periodic_flux_jump hΩ hβ,one_mul]
    · simp only [if_neg hi,neg_add_cancel,zero_mul]
  simp_rw [hsum]
  simp

#print axioms actual_periodic_green_precision_column
end SK.PhysicalRenewal.Mehl

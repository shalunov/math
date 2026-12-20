module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

@[expose] public section

namespace SKFock

open Filter MeasureTheory Set
open scoped Topology

/-- Wrap the actually observed ring path around its own original root.
This is a deterministic coordinate convention, not a periodicity axiom
for the entire real-line prior or a new path law. -/
noncomputable def rootWrappedMark (β : ℝ) (ξ : ℝ→ℝ) (t : ℝ) : ℝ :=
  if t<0 then ξ (t+β) else ξ t

/-- The uncentered root-force integral equals its literal centered-period
representation. In particular the near-β part is not discarded during
the cold limit. -/
theorem root_wrapped_force_interval_exact (β : ℝ) (hβ : 0<β)
    (K ξ : ℝ→ℝ) (hP : Function.Periodic K β)
    (hI : ∀ a b : ℝ,IntervalIntegrable (fun t=>K t*ξ t) volume a b) :
    (∫ t in 0..β,K t*ξ t)=
      ∫ t in (-β/2)..(β/2),K t*rootWrappedMark β ξ t := by
  let F (t : ℝ) := K t*ξ t
  let G (t : ℝ) := K t*rootWrappedMark β ξ t
  have hL : (-β/2)≤0 := by linarith
  have hR : 0≤β/2 := by positivity
  have hNeg : EqOn (fun t=>F (t+β)) G (Ioo (-β/2) 0) := by
    intro t ht
    change K (t+β)*ξ (t+β) = K t*rootWrappedMark β ξ t
    rw [hP t,rootWrappedMark,if_pos ht.2]
  have hPos : EqOn F G (Ioo 0 (β/2)) := by
    intro t ht
    change K t*ξ t=K t*rootWrappedMark β ξ t
    rw [rootWrappedMark,if_neg (not_lt_of_ge ht.1.le)]
  have hILeft : IntervalIntegrable (fun t=>F (t+β)) volume (-β/2) 0 := by
    have h := (hI (β/2) β).comp_add_right β
    have hl : β/2-β= -β/2 := by ring
    simpa only [F,hl,sub_self] using h
  have hLeftG : IntervalIntegrable G volume (-β/2) 0 :=
    hILeft.congr_uIoo (by simpa only [uIoo_of_le hL] using hNeg)
  have hRightG : IntervalIntegrable G volume 0 (β/2) :=
    (hI 0 (β/2)).congr_uIoo (by simpa only [uIoo_of_le hR] using hPos)
  calc
    (∫ t in 0..β,F t) = (∫ t in β/2..β,F t)+(∫ t in 0..(β/2),F t) := by
      rw [add_comm,intervalIntegral.integral_add_adjacent_intervals (hI 0 (β/2)) (hI (β/2) β)]
    _ = (∫ t in (-β/2)..0,F (t+β))+(∫ t in 0..(β/2),F t) := by
      rw [intervalIntegral.integral_comp_add_right,show -β/2+β=β/2 by ring,zero_add]
    _ = (∫ t in (-β/2)..0,G t)+(∫ t in 0..(β/2),G t) := by
      rw [intervalIntegral.integral_congr_Ioo_of_le hL hNeg,intervalIntegral.integral_congr_Ioo_of_le hR hPos]
    _ = _ := intervalIntegral.integral_add_adjacent_intervals hLeftG hRightG

end SKFock

#print axioms SKFock.root_wrapped_force_interval_exact

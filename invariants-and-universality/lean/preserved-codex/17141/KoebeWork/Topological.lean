import KoebeWork.Spokes
import KoebeWork.Regular
import KoebeWork.Cancel
import KoebeWork.Flow
import KoebeWork.Sort

/-! From an ordinary topological drawing to finite plane maps, including
graphs with bridges. Real circulations give face potentials by winding. -/
namespace PlanarHost
open SimpleGraph Finset
noncomputable section
universe u
variable {V : Type u} {G : SimpleGraph V}
namespace Regular
variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (J : Regular G)

def midpointValue (h : G.Dart → ℝ) (d : G.Dart) :=
  (∑ e : G.Dart, h e * J.B d e) / 2

theorem midpoint_rev (h : G.Dart → ℝ) (ha : ∀ e, h e.symm = -h e)
    (hz : ∀ v, ∑ e : G.Dart, (if e.fst = v then h e else 0) = 0)
    (d : G.Dart) : J.midpointValue h d.symm = J.midpointValue h d := by
  choose C hc h₀ h₁ hl using J.edgeChange d
  have he := J.cancelChange d h ha hz C hc hl
  simp only [h₀,h₁] at he
  unfold midpointValue
  rw [he]

theorem midpoint_step (h : G.Dart → ℝ) (ha : ∀ e, h e.symm = -h e)
    (d f : G.Dart) (hf : d.fst = f.fst) :
    J.midpointValue h d - J.midpointValue h f =
      ∑ e : G.Dart, if e.fst = d.fst then
        h e * (jump (J.θ f) (J.θ e) - jump (J.θ d) (J.θ e)) else 0 := by
  let F (e : G.Dart) := if e.fst = d.fst then
    h e * (jump (J.θ f) (J.θ e) - jump (J.θ d) (J.θ e)) else 0
  have step (e : G.Dart) : h e * J.B d e - h e * J.B f e = F e + F e.symm := by
    unfold B F
    rw [← hf,show e.symm.fst = e.snd from rfl,ha]
    by_cases h₀ : d.fst = e.fst
    · have h₁ : e.snd ≠ d.fst := h₀.symm ▸ e.snd_ne_fst
      rw [ite_eq_left h₀,ite_eq_left h₀,ite_eq_left h₀.symm,ite_eq_right h₁]
      unfold out
      ring
    rw [ite_eq_right h₀,ite_eq_right h₀,ite_eq_right (Ne.symm h₀)]
    by_cases h₁ : d.fst = e.snd
    · rw [ite_eq_left h₁,ite_eq_left h₁,ite_eq_left h₁.symm]
      unfold out
      ring
    rw [ite_eq_right h₁,ite_eq_right h₁,ite_eq_right (Ne.symm h₁)]
    ring
  let rev : Equiv.Perm G.Dart := ⟨Dart.symm, Dart.symm, Dart.symm_symm, Dart.symm_symm⟩
  unfold midpointValue
  rw [← sub_div,← sum_sub_distrib]
  simp only [step, sum_add_distrib]
  change ((∑ e, F e) + ∑ e, F (rev e)) / 2 = ∑ e, F e
  rw [Equiv.sum_comp]
  ring

include J in
theorem plane (hc : G.Connected) (hn : 3 ≤ Nat.card V) :
    ∃ F : FaceSystem G, PlaneMap F := by
  obtain ⟨R,hfst,hstar,hrot⟩ := sortedRotation J.θ J.θ_inj
  refine flowPlane hc hn R hfst hstar ?_
  intro h ha hz
  exact hrot h ha hz (J.midpointValue h) (J.midpoint_rev h ha hz) (J.midpoint_step h ha)

end Regular

/-- Restrict a genuine drawing to each finite connected guest, then read the
oriented face walks from cyclic orders on the trimmed vertex stars. -/
theorem Drawing.planar (D : Drawing G) : Planar G := by
  classical
  intro U _ H he hc hn
  let := Fintype.ofFinite U
  obtain ⟨E⟩ := D.pullback he
  obtain ⟨J⟩ := E.regular
  exact J.plane hc hn

end
end PlanarHost

import IU222InternalLaw
import Actions224
open IU16410 IU823FO
open IU222FO (FiniteIn CountableIn)
open Classical
namespace IU874Finite
universe u
variable {M : Model.{u}} {I J H B W : M.obj}
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500

/-- An internal finite enumeration of a set induces one of its power set.
    We take the images of all subsets of its length. Repeated entries are harmless. -/
theorem finite_power (fin : FiniteIn M J) : FiniteIn M (M.power J) := by
  obtain ⟨n,t,enum⟩ := fin
  let R (D F : M.obj) := ∀ x, M.mem x F ↔
    M.mem x J ∧ ∃ i, M.mem i D ∧ read M t i = x
  let image (D : M.obj) := pick M.empty (R D)
  have spec (D) : R D (image D) := by
    obtain ⟨F,h⟩ := sep J (p:=fun x => ∃ i, M.mem i D ∧ read M t i = x) (by fo)
    have e : image D = F := pick_spec (p:=R D) h (fun E k =>
      M.ext E F fun x => (k x).trans (h x).symm)
    rw [e]
    exact h
  have definable : V (base M) image := by
    apply V.pick (r:=R) (V.const _)
    unfold R
    fo
  apply IU222FO.fin_image (IU222FO.prefix_finite n) definable
  intro F
  rw [M.power_spec]
  constructor
  · intro sub
    obtain ⟨D,h⟩ := sep n.v (p:=fun i => M.mem (read M t i) F) (by fo)
    refine ⟨D,(M.power_spec _ _).mpr (fun i hi => ((h _).mp hi).1),M.ext _ _ ?_⟩
    intro x
    rw [spec D x]
    constructor
    · intro hx
      obtain ⟨i,hi,e⟩ := (enum x).mp (sub x hx)
      exact ⟨sub _ hx,i.v,(h _).mpr ⟨hi,e.symm ▸ hx⟩,e⟩
    · rintro ⟨_,i,m,rfl⟩
      exact ((h _).mp m).2
  · rintro ⟨D,_,rfl⟩
    exact fun x hx => ((spec D x).mp hx).1

/-- Each group element is a graph of ordered pairs in J × J, so the action
    itself is internally finite. No external finiteness of the model is used. -/
theorem finite_action (fin : FiniteIn M J) (act : IU224.Action M J H) : FiniteIn M H := by
  have pair (i j) (hi : M.mem i J) (hj : M.mem j J) : M.mem (M.pair i j) (M.power J) := by
    apply (M.power_spec _ _).mpr
    intro x m
    rcases (M.pair_spec _ _ _).mp m with rfl|rfl
    · exact hi
    · exact hj
  apply IU222FO.fin_sub (finite_power (finite_power (finite_power fin)))
  intro g hg
  apply (M.power_spec _ _).mpr
  intro p hp
  obtain ⟨i,hi,rfl⟩ := ((act.maps _ hg).2 p).mp hp
  apply (M.power_spec _ _).mpr
  intro x hx
  rcases (M.pair_spec _ _ _).mp hx with rfl|rfl
  · exact pair _ _ hi hi
  · exact pair _ _ hi ((act.maps _ hg).1 _ hi)
end IU874Finite

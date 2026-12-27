import SameStrategy824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

open Bad
def legal (W E s : M.obj) (side : Bool) (i w : O M) :=
  row h i w ∧ ∀ j a, answer h W E side a w j → (onBit M s j ↔ a = true)
def fixBit (W : M.obj) (a : Bool) (w t : O M) :=
  ∃ i, t = pair h (zero h) i ∧ bit h W a w i

theorem fix_in (W : M.obj) (a : Bool) : RelIn M (fixBit h W a) :=
  Indexed.flip h (tag h _ (Indexed.flip h (bit_in h W a)))
theorem fix_up (j : Inner N M) (W : N.obj) (a : Bool) :
    Layer.agrees j (fixBit j.inside W a) (fixBit j.outside (j.i W) a) := by
  intro w t
  unfold fixBit
  rw [(starts j).1]
  constructor
  · rintro ⟨i,e,z⟩
    obtain ⟨k,rfl⟩ := onto j i
    rw [Bad.address,same_number] at e
    exact ⟨k,e,(bit_up j W a w k).mp z⟩
  · rintro ⟨k,rfl,z⟩
    exact ⟨_,(Bad.address ..).symm,(bit_up j W a w k).mpr z⟩

theorem legal_in {s : M.obj} (W E : M.obj) (side : Bool) (rs : real M s) :
    RelIn M (legal h W E s side) := by
  obtain ⟨R,e⟩ := row_in h
  obtain ⟨P,p⟩ := answer_in h W E side true
  obtain ⟨B,b⟩ := answer_in h W E side false
  let q := both (cell 3 1 0) (.all (.imp (.mem 0 7)
    (both (.imp (cell 5 1 0) (cell 8 0 9))
      (.imp (cell 6 1 0) (neg (cell 8 0 9))))))
  refine rel_by h _ q (push R (push P (push B (push M.omega (push s fun _ => M.one))))) ?_
  intro i w t
  simp only [q,both_ok,imp_ok,all_ok,mem_ok,neg_ok,cell_ok _ h,push]
  refine and_congr (e _ _) ?_
  constructor
  · intro g k a y
    cases a
    · exact iff_of_false (fun z => (g _ k.property).2 ((b _ _).mpr y)
        ((h.cell_app rs k.property _).mpr z)) Bool.false_ne_true
    · exact iff_of_true ((h.cell_app rs k.property _).mp
        ((g _ k.property).1 ((p _ _).mpr y))) rfl
  · intro g k nk
    let l : O M := ⟨k,nk⟩
    exact ⟨fun a => (h.cell_app rs nk _).mpr ((g l _ ((p _ l).mp a)).mpr rfl),
      fun a z => Bool.false_ne_true ((g l _ ((b _ l).mp a)).mp ((h.cell_app rs nk _).mp z))⟩

theorem legal_up (j : Inner N M) {s : N.obj} (W E : N.obj) (side : Bool) (rs : real N s) :
    Layer.agrees j (legal j.inside W E s side)
      (legal j.outside (j.i W) (j.i E) (j.i s) side) := by
  intro i w
  refine and_congr (row_up j i w) ?_
  constructor
  · intro g k a y
    exact (at_bit j rs k).symm.trans (g _ _ ((ans_up j W E side a w k).mpr y))
  · intro g l a y
    obtain ⟨k,rfl⟩ := onto j l
    exact (at_bit j rs k).trans (g _ _ ((ans_up j W E side a w k).mp y))
end Brief824.Game

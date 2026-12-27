import IU891HistoryGraphs

/-! The current player's turn in the original model. -/

open IU823FO IU823FO.Address Classical
open InvariantsUniversality
open InvariantsUniversality.Internal884
  (MapOn History Strategy edge edge_iff op_spec nat_sub Sub ZF Follows)
noncomputable section

namespace IU891.ReverseAD

universe u
attribute [local instance] IU891.ReverseZF.structureOf IU891.ReverseZF.zf
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4000

variable {M : Model.{u}} {r h a b : M.obj} {f p q : Fn M} {n i : N M}

theorem odd_ne_even (i j : N M) : S (ev i) ≠ ev j := by
  intro h
  have d := congrArg (fun k => hi (div2 k)) h
  rw [div_odd,div_even,hi_cp,hi_cp] at d
  exact nz d

/-- Separation on internal omega supplies an actual alternating set. -/
theorem even_turn (n : N M) : Internal884.Even (ev n).v := by
  obtain ⟨T,H⟩ := IU823FO.sep (M:=M) M.omega (p:=fun z => ∃ j : N M, z = (ev j).v)
    (by unfold ev; fd)
  have a (i : N M) : M.mem (ev i).v T := (H _).mpr ⟨(ev i).ok,i,rfl⟩
  have b (i : N M) : ¬ M.mem (S (ev i)).v T := by
    intro h
    obtain ⟨j,e⟩ := ((H _).mp h).2
    exact odd_ne_even i j (N.ext e)
  have base := a 0
  rw [ev0] at base
  refine ⟨T,fun _ e => ((H _).mp e).1,base,?_,a n⟩
  intro x y hx hxy
  have d := (IU891.ReverseZF.succ_iff M x y).mp hxy
  subst y
  let i : N M := ⟨x,hx⟩
  change M.mem (S i).v T ↔ ¬ M.mem i.v T
  rcases parity i with ⟨j,e|e⟩
  · rw [e]
    exact iff_of_false (b j) (not_not.mpr (a j))
  · rw [e,← evS]
    exact iff_of_true (a (S j)) (b j)

/-- Internal induction on a definable membership test in each proposed
    alternating witness rules out every odd stage, including nonstandard ones. -/
theorem odd_turn (n : N M) : ¬ Internal884.Even (S (ev n)).v := by
  rintro ⟨T,_,hz,step,h⟩
  have flip (i : N M) : M.mem (S i).v T ↔ ¬ M.mem i.v T :=
    step i.v (S i).v i.ok (IU891.ReverseZF.succ_spec M i.v)
  apply (flip (ev n)).mp h
  apply D.ind (r:=fun i => M.mem (ev i).v T) _ _ _ n
  · unfold ev; fd
  · rw [ev0]
    exact hz
  intro j ih
  rw [evS,flip,flip]
  exact not_not.mpr ih

end IU891.ReverseAD

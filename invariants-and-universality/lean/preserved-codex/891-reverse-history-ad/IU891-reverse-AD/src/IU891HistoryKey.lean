import IU891HistoryRows
import IU884Histories

/-! Exact keys of internal move histories, with extension independence. -/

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

open InvariantsUniversality.Internal884.Bind (deal deals first second moment divD)

variable {t : Prop} {s p' q' : Fn M}

theorem moment_round (t : Prop) (n : N M) : lo (div2 (moment t n)) = n := by
  unfold moment
  split
  · rw [div_even,lo_cp]
  · rw [div_odd,lo_cp]

theorem moment_turn (t : Prop) (n : N M) :
    Internal884.Even (moment t n).v ↔ t := by
  unfold moment
  split
  · exact iff_of_true (even_turn n) ‹t›
  · exact iff_of_false (odd_turn n) ‹¬t›

/-- Only complete earlier rounds enter history. On the second turn the
    current first move is additionally available, strictly below the cutoff. -/
theorem stamp_eq (hp : Inside p) (hq : Inside q)
    (g : Seg (deal p q) (moment t n) h) : stamp t h n = key t p q n := by
  have low : ev n ≤ moment t n := by
    unfold moment
    split
    · exact IU823FO.refl _
    · exact IU823FO.le_of_lt (IU823FO.next _)
  have eq : history (left h) (right h) n = history p q n := by
    apply (history_exact (inside_left h) (inside_right h) hp hq n).mpr
    intro i hi
    have k := tll (evlt hi) low
    exact ⟨(g.get (IU823FO.trans (IU823FO.next _) k)).trans (first p q i),
      (g.get k).trans (second p q i)⟩
  unfold stamp key
  rw [eq]
  by_cases ht : t
  · rw [ite_eq_left ht,ite_eq_left ht]
  · have cutoff : ev n < moment t n := by
      rw [moment,ite_eq_right ht]
      exact IU823FO.next _
    have e : left h n = p n := (g.get cutoff).trans (first p q n)
    rw [ite_eq_right ht,ite_eq_right ht,e]

/-- At a fixed role, keys agree exactly for identical history graphs,
    with the length recovered internally even when every move is zero. -/
theorem key_iff {m : N M} {h' : M.obj}
    (hp : Inside p) (hq : Inside q) (hp' : Inside p') (hq' : Inside q')
    (g : Seg (deal p q) (moment t n) h) (g' : Seg (deal p' q') (moment t m) h') :
    key t p q n = key t p' q' m ↔ h = h' := by
  constructor
  · intro e
    obtain ⟨rfl,k⟩ := Internal884.Bind.past hp hq hp' hq' e
    exact g.agree g' k
  · rintro rfl
    have d := congrArg (fun j => lo (div2 j)) (g.length g')
    rw [moment_round,moment_round] at d
    subst m
    exact (stamp_eq hp hq g).symm.trans (stamp_eq hp' hq' g')

/-- Evaluate on the correct turn only. Unused turns receive internal zero. -/
def reply (t : Prop) (s : Fn M) (h : M.obj) (l : N M) : N M :=
  if t then
    if hi (div2 l) = 0 then s (stamp t h (lo (div2 l))) else 0
  else
    if hi (div2 l) = 0 then 0 else s (stamp t h (lo (div2 l)))

theorem reply_at (s : Fn M) (hp : Inside p) (hq : Inside q)
    (g : Seg (deal p q) (moment t n) h) :
    reply t s h (moment t n) = s (key t p q n) := by
  unfold reply
  rw [moment_round,stamp_eq hp hq g]
  unfold moment
  by_cases ht : t
  · simp only [ite_eq_left ht,div_even,hi_cp,ite_true]
  · simp only [ite_eq_right ht,div_odd,hi_cp,ite_eq_right nz]

theorem reply_unused (t : Prop) (s : Fn M) (h : M.obj) (n : N M) :
    reply t s h (moment (¬t) n) = 0 := by
  unfold reply moment
  by_cases ht : t
  · simp only [ht,not_true_eq_false,ite_true,ite_false,div_odd,hi_cp,ite_eq_right nz]
  · simp only [ht,not_false_eq_true,ite_true,ite_false,div_even,hi_cp]

theorem reply_def {Γ : Type u} {B : Ctx M Γ} {u : Γ → M.obj} {l : Γ → N M}
    (t : Prop) (hs : Inside s) (d : V B u) (k : Num B l) :
    Num B (fun x => reply t s (u x) (l x)) := by
  have dv := divD k
  have test := dv.hi.eq (Num.const 0)
  have at_key := (FnV.fixed hs).call (stamp_def t d dv.lo)
  unfold reply
  by_cases ht : t
  · simp only [ite_eq_left ht]
    exact Num.cond test at_key (Num.const 0)
  · simp only [ite_eq_right ht]
    exact Num.cond test (Num.const 0) at_key

theorem strategy_of_native (t : Prop) (hs : Inside s) :
    ∃ S₀ : M.obj, Strategy S₀ ∧
      ∀ (h : M.obj) (i : N M), Seg (val M h) i h → edge S₀ h (reply t s h i).v := by
  apply make_strategy (reply t s)
  unfold row
  repeat' first | with_reducible apply segment_def | with_reducible apply reply_def t hs | fo7

end IU891.ReverseAD

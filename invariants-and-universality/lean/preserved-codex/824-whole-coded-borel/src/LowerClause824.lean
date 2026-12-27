import LowerCones824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3600000
set_option maxRecDepth 5500
open IU16410
namespace Brief824.Degree
open Syntax Lower
universe u v
variable {M : Sets.{u}} {N : Sets.{v}}

/-- The complete ideal assertion, in the given membership structure. -/
def idealClause (M : Sets.{u}) :=
  ∀ p, code M p → (∀ x, real M x → ideal M p x) →
    (∀ r, real M r → cone M (fun x => I M p x r)) → cone M (fun x => I M p x x)

theorem idealClause_ok (h : ZF M) (s : Nat → M.obj)
    (a : s 0 = M.omega) (b : s 1 = M.empty) (c : s 2 = M.one) (d : s 3 = M.two) :
    (clauseF 0 1 2 3).holds M.mem s ↔ idealClause M := by
  rw [clauseF,all_ok]
  apply forall_congr'
  intro p
  rw [imp_ok,valid_ok h (push p s) 1 2 3 4 0 a b c d]
  apply imp_congr_right
  intro cp
  exact imp_congr (ideals_ok h (push p s) 1 2 3 4 a b c d 0 cp.1)
    (imp_congr (sections_ok h (push p s) 1 2 3 4 a b c d 0 cp.1)
      (diagonal_ok h (push p s) 1 2 3 4 a b c d 0 cp.1))

/-- Elementarity suffices across universes. No external standardness or
member-closedness of the range is used. -/
theorem ideal_elementary (h : ZF M) (k : ZF N) (e : N.obj → M.obj)
    (t : ∀ (p : Formula) (s : Nat → N.obj), p.holds N.mem s ↔ p.holds M.mem (e ∘ s))
    (w : e N.omega = M.omega) (a : e N.empty = M.empty)
    (b : e N.one = M.one) (c : e N.two = M.two) : idealClause N → idealClause M := by
  let s := push N.omega (push N.empty (push N.one fun _ => N.two))
  exact ((idealClause_ok k s rfl rfl rfl rfl).symm.trans
    ((t _ s).trans (idealClause_ok h (e ∘ s) w a b c))).mp

end Brief824.Degree

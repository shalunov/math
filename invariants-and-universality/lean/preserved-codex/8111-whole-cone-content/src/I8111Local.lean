import I8111Union

/-! Exact infinite play lift at a fixed matched stem with the actual prior True moves. -/
open IU16410 IU823FO IU821FO IU8111
noncomputable section
namespace IU8111DC.TreeGame.Challenge.Zero
universe u
variable {M : Model.{u}}
open Classical Phase
set_option maxHeartbeats 4200000
set_option maxRecDepth 5100
variable {Γ : Type u} {C : Ctx M Γ}
variable {u v d e j o α β : Γ → M.obj} {i l' : Γ → N M}
variable {T : Tree M} {A B F G H L J P Q R U W X Y a b f g h p q s t w x y z : M.obj}
variable {k n m l : N M} {c : ClosedPayoff T P}


def Lifts (c : ClosedPayoff T P) (k : N M) (r : Prop) (s p y : M.obj) :=
  Path (arena c k) y ∧ Follows M r s y ∧ project M (projectionGraph T P k) y = p ∧
  (M.mem y (payoff T P k) ↔ M.mem p P) ∧
  (M.mem (cut y (finish k)) (positive T P k) ↔ M.mem p P) ∧
  (M.mem (cut y (finish k)) (negative T P k) ↔ ¬M.mem p P)

theorem lift_of_project {r : Prop} (a : Path (arena c k) y) (b : Follows M r s y)
    (e : project M (projectionGraph T P k) y = p) : Lifts c k r s p y := by
  have j := payoff_iff c k y
  rw [and_iff_right a,e] at j
  exact ⟨a,b,e,j,(decide_at c a).1.symm.trans j,(decide_at c a).2.symm.trans (not_congr j)⟩

theorem Chain.lifts (r : Chain c k s z p U l)
    (early : Obeys (M:=M) True s z (ask k).v) :
    Lifts c k True s p (thread M U p l) :=
  lift_of_project r.path_lift (r.follow early) r.projects_all

theorem fixed_lift (d : FiniteSwitch c k s A z a Q w f B F X G t L J H) (v : Through T k f J p)
    (early : Obeys (M:=M) True s z (ask k).v) :
    ∃ U l, Chain c k s z p U l ∧ Lifts c k True s p (thread M U p l) := by
  by_cases h : ∃ i : N M, finish k ≤ i ∧ Locked T P k Q (cut p i)
  · obtain ⟨_,e,b⟩ := h
    have r := (lock_chain d v e b).2
    exact ⟨_,_,r,r.lifts early⟩
  have r := (safe_chain d v (fun i a b => h ⟨i,a,b⟩)).2
  exact ⟨_,_,r,r.lifts early⟩

end IU8111DC.TreeGame.Challenge.Zero

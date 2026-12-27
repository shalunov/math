import Layers824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
open IU16410
namespace Brief824.Layer
open Indexed UnionCode Approx
universe u
variable {M : Sets.{u}} (h : ZF M) {D F : System M} {T P B : Wire M}
variable (l : layers h D F T P B)

def node (U : M.obj) (a i : O M) := Holds M U (pair h a i)
def nor (F : System M) (U : M.obj) (k : O M) :=
  ∀ j, nat M j → M.atPair F.edges k.val j → ¬ M.mem j U

theorem every (p : O M → Prop) : (∀ i, p i) ↔ ∀ a i, p (pair h a i) := by
  constructor
  · exact fun a _ _ => a _
  · intro a k
    obtain ⟨i,j,rfl⟩ := decompose h k
    exact a i j

theorem edges (U : M.obj) (a i : O M) :
    nor F U (pair h a i) ↔
      ∀ b j, Arc M F.edges (pair h a i) (pair h b j) → ¬ node h U b j := by
  unfold node
  rw [← every h (fun k => Arc M F.edges (pair h a i) k → ¬ Holds M U k)]
  exact ⟨fun e k => e _ k.property,fun e k nk => e ⟨k,nk⟩⟩

include l
theorem original {V U : M.obj} (a : ∀ i, Holds M V i ↔ node h U (zero h) i) (i : O M) :
    nor F U (pair h (zero h) i) ↔ nor D V i := by
  rw [edges]
  have ne := numbers h
  constructor
  · intro w j nj t v
    exact w (zero h) ⟨j,nj⟩ ((l.2.1 ..).mpr (.inl ⟨rfl,rfl,t⟩)) ((a _).mp v)
  · intro w b j e u
    have f := (l.2.1 ..).mp e
    have z : b = zero h ∧ Arc M D.edges i j := by grind
    rw [z.1] at u
    exact w _ j.property z.2 ((a j).mpr u)

theorem opposite (U : M.obj) (i : O M) :
    nor F U (pair h (one h) i) ↔ ¬ node h U (zero h) i := by
  rw [edges]
  have ne := numbers h
  constructor
  · exact fun w => w _ _ ((l.2.1 ..).mpr (.inr (.inl ⟨rfl,rfl,rfl⟩)))
  · intro w b j e u
    have f := (l.2.1 ..).mp e
    have z : b = zero h ∧ i = j := by grind
    rw [z.1,← z.2] at u
    exact w u

theorem word (U : M.obj)
    (opp : ∀ i, node h U (one h) i ↔ ¬ node h U (zero h) i) (i : O M) :
    nor F U (pair h (two h) i) ↔ requiresAt P B (node h U (zero h)) i := by
  rw [edges]
  have ne := numbers h
  constructor
  · intro w
    constructor
    · intro j p
      exact Classical.byContradiction fun n => w _ _ ((l.2.1 ..).mpr
        (.inr (.inr (.inl ⟨rfl,rfl,p⟩)))) ((opp _).mpr n)
    · exact fun j b => w _ _ ((l.2.1 ..).mpr (.inr (.inr (.inr (.inl ⟨rfl,rfl,b⟩)))))
  · intro w b j e u
    have f := (l.2.1 ..).mp e
    have z : (b = one h ∧ P i j) ∨ (b = zero h ∧ B i j) := by grind
    rcases z with ⟨rfl,p⟩|⟨rfl,t⟩
    · exact (opp j).mp u (w.1 _ p)
    · exact w.2 _ t u

theorem missing (U : M.obj) (i : O M) :
    nor F U (pair h (three h) i) ↔ ¬ ∃ j, T i j ∧ node h U (two h) j := by
  rw [edges]
  have ne := numbers h
  constructor
  · exact fun w ⟨j,t,u⟩ => w _ _ ((l.2.1 ..).mpr (.inr (.inr (.inr (.inr ⟨rfl,rfl,t⟩))))) u
  · intro w b j e u
    have f := (l.2.1 ..).mp e
    have z : b = two h ∧ T i j := by grind
    rw [z.1] at u
    exact w ⟨j,z.2,u⟩
end Brief824.Layer

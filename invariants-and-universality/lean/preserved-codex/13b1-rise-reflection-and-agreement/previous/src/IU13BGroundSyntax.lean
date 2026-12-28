import IU13BLJoined
import IU11121Countable

/-! Transfer of the extra cardinal assertions through the actual countable
hull. A formula in the larger model and an equivalent predicate on hull
assignments suffice. No collapsing map is required. -/
namespace IU13B1.Ground
open IU16410 IU16410.ZFCModel IU11121.Hull IU13B1.Large
variable (M : ZFCModel.{0})

noncomputable abbrev hull : ZFCModel.{0} := ⟨small M.toSets, laws M.toSets M.laws⟩

def Both (P : (ℕ → M.obj) → Prop) (Q : (ℕ → (hull M).obj) → Prop) :=
  M.D P ∧ ∀ s : ℕ → E M.toSets, P (fun i => (s i).val) ↔ Q s

namespace Both
variable {M} {P R : (ℕ → M.obj) → Prop} {Q S : (ℕ → (hull M).obj) → Prop}

theorem conj (l : Both M P Q) (r : Both M R S) :
    Both M (fun s => P s ∧ R s) (fun s => Q s ∧ S s) :=
  ⟨l.1.both r.1,fun s => and_congr (l.2 s) (r.2 s)⟩
theorem disj (l : Both M P Q) (r : Both M R S) :
    Both M (fun s => P s ∨ R s) (fun s => Q s ∨ S s) :=
  ⟨l.1.either r.1,fun s => or_congr (l.2 s) (r.2 s)⟩
theorem imp (l : Both M P Q) (r : Both M R S) :
    Both M (fun s => P s → R s) (fun s => Q s → S s) :=
  ⟨l.1.imp r.1,fun s => imp_congr (l.2 s) (r.2 s)⟩
theorem neg (l : Both M P Q) :
    Both M (fun s => ¬P s) (fun s => ¬Q s) :=
  ⟨l.1.neg,fun s => not_congr (l.2 s)⟩
theorem iff (l : Both M P Q) (r : Both M R S) :
    Both M (fun s => P s ↔ R s) (fun s => Q s ↔ S s) :=
  ⟨l.1.iff r.1,fun s => iff_congr (l.2 s) (r.2 s)⟩
theorem congr (l : Both M P Q) (a : ∀ s, P s ↔ R s) (b : ∀ s, Q s ↔ S s) :
    Both M R S := ⟨l.1.congr a,fun s => (a _).symm.trans ((l.2 s).trans (b s))⟩

variable {A : (ℕ → M.obj) → M.obj → Prop}
  {B : (ℕ → (hull M).obj) → (hull M).obj → Prop}

theorem every (l : Both M (fun s => A (fun i => s (i+1)) (s 0))
    (fun s => B (fun i => s (i+1)) (s 0))) :
    Both M (fun s => ∀ x, A s x) (fun s => ∀ x, B s x) := by
  refine ⟨D.every l.1,?_⟩
  obtain ⟨⟨p,h⟩,r⟩ := l
  intro s
  have e := holds M.toSets (.all p) s
  change (∀ x : E M.toSets, p.holds (small M.toSets).mem (push x s)) ↔
    ∀ x, p.holds M.mem (push x (fun i => (s i).val)) at e
  apply Iff.trans _ (e.symm.trans _)
  · exact forall_congr' fun x => (h (push x _)).symm
  · apply forall_congr'
    intro x
    exact (holds M.toSets p (push x s)).trans ((h _).trans (r (push x s)))

theorem some (l : Both M (fun s => A (fun i => s (i+1)) (s 0))
    (fun s => B (fun i => s (i+1)) (s 0))) :
    Both M (fun s => ∃ x, A s x) (fun s => ∃ x, B s x) := by
  exact (every (A := fun s x => ¬A s x) (B := fun s x => ¬B s x) l.neg).neg.congr
    (fun _ => not_forall_not) (fun _ => not_forall_not)

variable (M) (i j k : ℕ)
theorem atom : Both M (fun s => M.mem (s i) (s j))
    (fun s => (hull M).mem (s i) (s j)) := ⟨D.atom M i j,fun _ => Iff.rfl⟩
theorem equal : Both M (fun s => s i = s j) (fun s => s i = s j) :=
  ⟨D.equal M i j,fun _ => ⟨Subtype.ext,congrArg Subtype.val⟩⟩
theorem pair : Both M (fun s => M.atPair (s i) (s j) (s k))
    (fun s => (hull M).atPair (s i) (s j) (s k)) := ⟨D.atPair M i j k,fun _ => Iff.rfl⟩
theorem graph : Both M (fun s => M.Map (s i) (s j) (s k))
    (fun s => (hull M).Map (s i) (s j) (s k)) :=
  ⟨D.graph M i j k,fun s => (IU11121.Hull.map M.toSets (s i) (s j) (s k)).symm⟩
theorem subset : Both M (fun s => M.sub (s i) (s j))
    (fun s => (hull M).sub (s i) (s j)) :=
  ⟨D.sub M i j,fun s => (sub M.toSets (s i) (s j)).symm⟩
theorem inject : Both M (fun s => M.Map (s i) (s j) (s k) ∧ M.InjOn (s i) (s j))
    (fun s => (hull M).Map (s i) (s j) (s k) ∧ (hull M).InjOn (s i) (s j)) :=
  ⟨D.injection M i j k,fun s => and_congr ((graph M i j k).2 s)
     (inj M.toSets (s i) (s j)).symm⟩
theorem cardinal : Both M (fun s => M.Card (s i)) (fun s => (hull M).Card (s i)) :=
  ⟨D.card M i,fun s => (card M.toSets (s i)).symm⟩
theorem succEq : Both M (fun s => s i = M.succ (s j))
    (fun s => s i = (hull M).succ (s j)) :=
  ⟨D.succEq M i j,fun s => by
    change (s i).val = ((small M.toSets).succ (s j) : E M.toSets).val ↔ s i = (small M.toSets).succ (s j)
    exact ⟨Subtype.ext,congrArg Subtype.val⟩⟩
end Both

macro "b1hull" : tactic => `(tactic|
  repeat first | apply Both.atom | apply Both.equal | apply Both.pair | apply Both.graph |
    apply Both.subset | apply Both.cardinal | apply Both.succEq |
    apply Both.conj | apply Both.disj | apply Both.iff | apply Both.neg | apply Both.imp |
    apply Both.some | apply Both.every)

end IU13B1.Ground

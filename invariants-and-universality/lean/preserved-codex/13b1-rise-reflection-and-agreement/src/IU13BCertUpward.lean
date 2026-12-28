import IU13BCertSigned

namespace IU13B.ModelBT.Wadge.Projective.Short.Certificate
open IU16410 IU16410.ZFCModel IU16410.CohenRealization IU11121.Forcing IU11121.Extension
open IU16410.CohenRealization.BinaryNames (Row dRow raw_name_minimal RawNameDescends)
variable {M : ZFCModel.{0}} {P : IU11121.Forcing.Order M.toSets}
  (L : Presentation P) {G : Set M.obj} (g : Generic P G)
  {A B C D E F H K R S T U W X Y a b c d e f h i j k m n p q r s t u v w x y z : M.obj}
set_option maxHeartbeats 2200000


open Candidate IU11121.Forcing.Syntax
abbrev Env (M : ZFCModel.{0}) := Nat → M.obj
def Inside (M : ZFCModel.{0}) (T : M.obj) (s : Env M) := ∀ i, M.mem (s i) T

theorem extend {s : Env M} (h : Inside M T s) (v : M.mem x T) : Inside M T (push x s) := by
  rintro (_|j)
  · exact v
  exact h j

/-- A formula defining a property whose positive answers in transitive
domains are still true in the ambient model. -/
def Up (M : ZFCModel.{0}) (Q : Env M → Prop) :=
  ∃ φ : Formula, (∀ s, φ.holds M.mem s ↔ Q s) ∧
    ∀ T, M.isTrans T → ∀ s, Inside M T s → Sat M T M.mem s φ → Q s

def Absolute (M : ZFCModel.{0}) (Q : Env M → Prop) :=
  ∃ φ : Formula, (∀ s, φ.holds M.mem s ↔ Q s) ∧
    ∀ T, M.isTrans T → ∀ s, Inside M T s → (Sat M T M.mem s φ ↔ Q s)

variable {Q J : Env M → Prop}

theorem Absolute.up (h : Absolute M Q) : Up M Q := by
  obtain ⟨φ,d,u⟩ := h
  exact ⟨φ,d,fun _ t _ m => (u _ t _ m).mp⟩

theorem Absolute.both (q : Absolute M Q) (j : Absolute M J) :
    Absolute M (fun s => Q s ∧ J s) := by
  obtain ⟨φ,d,u⟩ := q
  obtain ⟨ψ,e,v⟩ := j
  exact ⟨Syntax.both φ ψ,fun s => (holds_both _ s _ _).trans (and_congr (d s) (e s)),
    fun T t s m => (sat_both M T s _ _).trans (and_congr (u T t s m) (v T t s m))⟩

theorem Up.both (q : Up M Q) (j : Up M J) : Up M (fun s => Q s ∧ J s) := by
  obtain ⟨φ,d,u⟩ := q
  obtain ⟨ψ,e,v⟩ := j
  exact ⟨Syntax.both φ ψ,fun s => (holds_both _ s _ _).trans (and_congr (d s) (e s)),
    fun T t s m l => ((sat_both M T s _ _).mp l).imp (u T t s m) (v T t s m)⟩

theorem Up.either (q : Up M Q) (j : Up M J) : Up M (fun s => Q s ∨ J s) := by
  obtain ⟨φ,d,u⟩ := q
  obtain ⟨ψ,e,v⟩ := j
  refine ⟨Syntax.either φ ψ,fun s => (holds_either _ s _ _).trans (or_congr (d s) (e s)),?_⟩
  intro T t s m l
  by_cases b : Sat M T M.mem s φ
  · exact .inl (u T t s m b)
  exact .inr (v T t s m (l b))

theorem Up.congr (q : Up M Q) (e : ∀ s, Q s ↔ J s) : Up M J := by
  obtain ⟨φ,d,u⟩ := q
  exact ⟨φ,fun s => (d s).trans (e s),fun T t s m h => (e s).mp (u T t s m h)⟩

theorem Up.some {R : Env M → M.obj → Prop}
    (q : Up M (fun s => R (fun i => s (i+1)) (s 0))) : Up M (fun s => ∃ x, R s x) := by
  obtain ⟨φ,d,u⟩ := q
  refine ⟨ex φ,fun s => (holds_ex _ s _).trans (exists_congr fun x => d (push x s)),?_⟩
  intro T t s m l
  obtain ⟨x,hx,h⟩ := (sat_ex _ _ _ _).mp l
  exact ⟨x,u _ t _ (extend m hx) h⟩

theorem Up.guard (q : Absolute M Q) (j : Up M J) : Up M (fun s => Q s → J s) := by
  obtain ⟨φ,d,u⟩ := q
  obtain ⟨ψ,e,v⟩ := j
  exact ⟨.imp φ ψ,fun s => imp_congr (d s) (e s),
    fun T t s m l a => v T t s m (l ((u T t s m).mpr a))⟩

theorem atom (M : ZFCModel.{0}) (i j : Nat) :
    Absolute M (fun s => M.mem (s i) (s j)) :=
  ⟨.mem i j,fun _ => Iff.rfl,fun _ _ _ _ => Iff.rfl⟩

end IU13B.ModelBT.Wadge.Projective.Short.Certificate

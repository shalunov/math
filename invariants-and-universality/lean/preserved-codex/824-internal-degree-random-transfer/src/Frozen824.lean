import Relative824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
open IU16410
namespace Brief824.Degree
open Syntax Indexed UnionCode Approx Run
universe u
variable {M : Sets.{u}} (h : ZF M)

/-- An input to the same internal code, possibly in a larger membership
structure. Only the ordinal-indexed syntax is fixed, not the input reals. -/
structure Context (A : Sets.{u}) where
  B : Sets.{u}
  j : Inner A B
  x : B.obj
  y : B.obj
  rx : real B x
  ry : real B y
abbrev Index (M : Sets.{u}) := O M
abbrev Family (M : Sets.{u}) := Context M → O M → Prop
variable {B : Sets.{u}} (j : Inner M B)
def num (c : Context M) := Bad.up c.j
def left (c : Context M) (i : O M) := onBit c.B c.x (num c i)
def right (c : Context M) (i : O M) := onBit c.B c.y (num c i)
def valAt (c : Context M) (U : c.B.obj) (i : O M) := Holds c.B U (num c i)
def output (L : Lists M) (V : O M → Prop) (i : O M) := ∃ k, L.out i k ∧ V k
def any (R : Wire M) (V : O M → Prop) (i : O M) := ∃ k, R i k ∧ V k
def reads (L : Lists M) (c : Context M) (U : c.B.obj) :=
  c.B.sub U c.B.omega ∧ ∀ i, valAt c U i ↔
    any L.X (left c) i ∨ any L.Y (right c) i ∨
    any L.pos (valAt c U) i ∨ any L.neg (fun k => ¬valAt c U k) i
def gives (L : Lists M) (F : Family M) :=
  ∀ (c : Context M) (U : c.B.obj), reads L c U → ∀ i, output L (valAt c U) i ↔ F c i
def coded (F : Family M) := ∃ L, stored L ∧ valid L ∧ gives L F
def matchesLists (L : Lists M) (K : Lists B) :=
  Layer.agrees j L.X K.X ∧ Layer.agrees j L.Y K.Y ∧
  Layer.agrees j L.pos K.pos ∧ Layer.agrees j L.neg K.neg ∧ Layer.agrees j L.out K.out

theorem any_up {R : Wire M} {S : Wire B} (e : Layer.agrees j R S) (v : O B → Prop) (i : O M) :
    any S v (Bad.up j i) ↔ any R (fun k => v (Bad.up j k)) i := by
  constructor
  · rintro ⟨y,a,b⟩
    obtain ⟨k,rfl⟩ := Bad.onto j y
    exact ⟨k,(e ..).mp a,b⟩
  · exact fun ⟨k,a,b⟩ => ⟨_,(e ..).mpr a,b⟩

theorem reads_iff {c : Context M} {L : Lists M} {K : Lists c.B} (e : matchesLists c.j L K)
    (U : c.B.obj) : solves K c.x c.y U ↔ reads L c U := by
  have a : ∀ i, clause K c.x c.y (Holds c.B U) (num c i) ↔
      any L.X (left c) i ∨ any L.Y (right c) i ∨
        any L.pos (valAt c U) i ∨ any L.neg (fun k => ¬valAt c U k) i :=
    fun i => or_congr (any_up c.j e.1 _ i)
      (or_congr (any_up c.j e.2.1 _ i) (or_congr (any_up c.j e.2.2.1 _ i)
        (any_up c.j e.2.2.2.1 (fun t => ¬Holds c.B U t) i)))
  constructor
  · exact fun r => ⟨r.1,fun i => (r.2 _).trans (a i)⟩
  · rintro ⟨s,t⟩
    refine ⟨s,?_⟩
    intro k
    obtain ⟨i,rfl⟩ := Bad.onto c.j k
    exact (t i).trans (a i).symm

theorem stored_lift {R : Wire M} (d : RelIn M R) :
    ∃ S, RelIn B S ∧ Layer.agrees j R S := by
  obtain ⟨E,e⟩ := d
  exact ⟨_,raw (j.i E),fun a b => (j.at_pair ..).trans (e a b)⟩

theorem wf_up {R : Wire M} {S : Wire B} (d : RelIn M R) (t : Layer.agrees j R S)
    (w : WF M R) : WF B S := by
  obtain ⟨E,e⟩ := d
  have b := (wf_iff E).mp (w.congr fun i k => (e i k).symm)
  have m := (j.wf_iff _ _).mpr b
  rw [j.omega] at m
  refine ((wf_iff (j.i E)).mpr m).congr ?_
  intro x y
  obtain ⟨i,rfl⟩ := Bad.onto j x
  obtain ⟨k,rfl⟩ := Bad.onto j y
  exact (j.at_pair ..).trans ((e i k).trans (t i k).symm)

theorem valid_up {L : Lists M} {K : Lists B} (e : matchesLists j L K)
    (d : stored L) (v : valid L) : valid K := by
  refine ⟨wf_up j (Indexed.union j.inside d.2.2.1 d.2.2.2.1)
    (fun i k => or_congr (e.2.2.1 i k) (e.2.2.2.1 i k)) v.1,?_⟩
  intro x
  obtain ⟨i,rfl⟩ := Bad.onto j x
  obtain ⟨k,r,t⟩ := v.2 i
  refine ⟨_,(e.2.2.2.2 i k).mpr r,?_⟩
  intro y z
  obtain ⟨l,rfl⟩ := Bad.onto j y
  exact congrArg _ (t _ ((e.2.2.2.2 ..).mp z))
end Brief824.Degree

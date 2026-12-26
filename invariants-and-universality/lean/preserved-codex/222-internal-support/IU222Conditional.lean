import IU222Language
open IU16410 IU823FO IU823FO.Machine
noncomputable section
namespace IU222FO
universe u
variable {M : Model.{u}}
open Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 3500
variable {Γ : Type u} {A : Ctx M Γ}

def Cone (M : Model.{u}) (x : Real M) (d : M.obj) :=
  ∃ y : Real M, degree y = d ∧ TLe x y

def unary (M : Model.{u}) (H : M.obj) :=
  ∀ x : Real M, FiniteIn M (read M H (degree x)) ∧ DegreeSet M (read M H (degree x))

def single (M : Model.{u}) (i : M.obj) := M.pair i i

theorem single_mem {i j : M.obj} : M.mem j (single M i) ↔ j = i := by
  rw [single,M.pair_spec,or_self]

/-- The independent finite-set clause of InvariantChoice, inv:t:slice,
    with the fair one-row law indexed by an arbitrary singleton. -/
def FiniteSlices (M : Model.{u}) :=
  ∀ H, unary M H → ∀ (a : Real M) (i : M.obj),
    ∃ K, FiniteIn M K ∧ DegreeSet M K ∧ Typical M (single M i) (fun t =>
      let x := join a (row M t i)
      let B := read M H (degree x)
      M.sub K B ∧ ∀ d, M.mem d B → ¬ M.mem d K → Cone M x d)

def pasteDegree (M : Model.{u}) (I a r i d : M.obj) :=
  array M I (fun j => if j=i then d else degree (X M a r j))
def degreeSpace (M : Model.{u}) := M.power (M.power M.omega)

theorem degree_bound (x : Real M) : M.mem (degree x) (degreeSpace M) := by
  apply (M.power_spec _ _).mpr
  intro z hz
  obtain ⟨y,rfl,_⟩ := (degree_spec _ _).mp hz
  exact (M.power_spec _ _).mpr y.sub

theorem d_paste {I a r i d : Γ → M.obj} (h : V A I) (v : V A a) (w : V A r)
    (q : V A i) (p : V A d) :
    V A (fun t => pasteDegree M (I t) (a t) (r t) (i t) (d t)) := by
  apply V.pick (r:=fun t => ArrayOf M (I t)
    (fun j => if j=i t then d t else degree (X M (a t) (r t) j))) (V.const _)
  unfold ArrayOf X row; fu

theorem paste_spec (M : Model.{u}) (I a r i d : M.obj) :
    ArrayOf M I (fun j => if j=i then d else degree (X M a r j)) (pasteDegree M I a r i d) :=
  array_spec (by unfold X row; fu)

theorem paste_degrees (M : Model.{u}) (I a r i : M.obj) (x : Real M) :
    DegreesAt M I (pasteDegree M I a r i (degree x)) := by
  have h := paste_spec M I a r i (degree x)
  constructor
  · intro z
    rw [h z]
    exact ⟨fun ⟨j,hj,t⟩ => ⟨j,hj,by rw [array_read h hj,t]⟩,
      fun ⟨j,hj,t⟩ => ⟨j,hj,by rw [array_read h hj] at t; exact t⟩⟩
  · intro j hj
    rw [array_read h hj]
    split <;> exact ⟨_,rfl⟩

theorem draw_redraw (M : Model.{u}) (I a r i : M.obj) (x : Real M) :
    draw M I a (redraw M I r i x) =
      pasteDegree M I a r i (degree (join (row M a i) x)) := by
  apply array_eq (drawn _ _ _ _) (paste_spec _ _ _ _ _ _)
  intro j hj
  unfold X
  rw [redraw_at hj]
  split
  next h => rw [h]
  next => rfl

theorem slice_graph {I H : M.obj} (h : FiniteOutput M I H) (a r i : M.obj) :
    ∃ q, unary M q ∧ ∀ x : Real M, read M q (degree x) = read M H (pasteDegree M I a r i (degree x)) := by
  let f := fun d => read M H (pasteDegree M I a r i d)
  have e : V (base M) f := (V.const _).rd (d_paste (V.const _) (V.const _) (V.const _)
    (V.const _) (V.root M))
  have z (x : Real M) := array_read (array_spec e) (degree_bound x)
  refine ⟨_,?_,z⟩
  intro x
  rw [z]
  exact h _ (paste_degrees _ _ _ _ _ _)

def Output (M : Model.{u}) (I a H r : M.obj) := read M H (draw M I a r)

/-- Conditional membership uses the whole fresh array on the complement.
    Here J is retained, U is the complement, and b is a degree tuple on J. -/
def mix (M : Model.{u}) (I J a b t : M.obj) :=
  array M I (fun j => if M.mem j J then read M b j else degree (X M a t j))

def Conditional (M : Model.{u}) (I J U a H b d : M.obj) :=
  Typical M U (fun t => M.mem d (read M H (mix M I J a b t)))

theorem mix_draw {I J : M.obj} (a r t : M.obj) :
    mix M I J a (draw M J a r) t = draw M I a (splice M I J r t) := by
  apply array_eq (f:=fun j => if M.mem j J then read M (draw M J a r) j else degree (X M a t j))
    (array_spec (by unfold X row; fc)) (drawn _ _ _ _)
  intro j hj
  unfold X
  rw [splice_at hj]
  split
  next h => exact array_read (drawn _ _ _ _) h
  next => rfl

theorem conditional_iff (M : Model.{u}) (I J U a H r d : M.obj) :
    Conditional M I J U a H (draw M J a r) d ↔
      Typical M U (fun t => M.mem d (Output M I a H (splice M I J r t))) := by
  unfold Conditional Output
  simp only [mix_draw]

theorem d_mix {i j a b r : Γ → M.obj} (u : V A i) (v : V A j) (w : V A a)
    (l : V A b) (p : V A r) : V A (fun t => mix M (i t) (j t) (a t) (b t) (r t)) := by
  apply V.pick (r:=fun t => ArrayOf M (i t)
    (fun z => if M.mem z (j t) then read M (b t) z else degree (X M (a t) (r t) z))) (V.const _)
  unfold ArrayOf X row; fu

theorem d_cond {i j a b r s d : Γ → M.obj} (u : V A i) (v : V A j) (w : V A a)
    (l : V A b) (p : V A r) (k : V A s) (e : V A d) :
    D A (fun t => Conditional M (i t) (j t) (a t) (b t) (r t) (s t) (d t)) := by
  unfold Conditional
  repeat' first | with_reducible apply d_mix | fc1

theorem d_cone {x : Γ → Real M} {d : Γ → M.obj} (h : RV A x) (e : V A d) :
    D A (fun t => Cone M (x t) (d t)) := by
  apply D.exR (r:=fun t y => degree y = d t ∧ TLe (x t) y)
  exact D.and (by fc) (D.TLe h.up (RV.view (V.last _)))

syntax "fs1" : tactic
macro_rules
 | `(tactic| fs1) => `(tactic| first
   | with_reducible apply d_mix | with_reducible apply d_paste
   | with_reducible apply d_cond | with_reducible apply d_cone | fc1)
macro "fs222" : tactic => `(tactic| repeat' fs1)

/-- All degree labels together form an actual internal set on each section. -/
theorem conditional_set (M : Model.{u}) (I J U a H b : M.obj) :
    ∃ C, ∀ d, M.mem d C ↔ (∃ x : Real M, degree x = d) ∧ Conditional M I J U a H b d := by
  obtain ⟨c,h⟩ := sep (degreeSpace M) (p:=fun d =>
    (∃ x : Real M, degree x = d) ∧ Conditional M I J U a H b d) (by fs222)
  refine ⟨c,fun d => (h d).trans ⟨And.right,?_⟩⟩
  rintro v
  obtain ⟨x,rfl⟩ := v.1
  exact ⟨degree_bound _,v⟩
end IU222FO

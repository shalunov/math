import Equations824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
open IU16410
namespace Brief824.Layer
open Indexed UnionCode Approx Syntax
universe u
variable {M : Sets.{u}} (h : ZF M) {D F : System M} {T P B : Wire M}
variable (l : layers h D F T P B)

include h in
theorem req_set {V : M.obj} (p : RelIn M P) (b : RelIn M B) :
    SetIn M (requiresAt P B (Holds M V)) := by
  obtain ⟨E,e⟩ := p
  obtain ⟨A,a⟩ := b
  refine set_by h _ (.all (.imp (.mem 0 2)
    (both (.imp (cell 3 1 0) (.mem 0 5)) (.imp (cell 4 1 0) (neg (.mem 0 5))))))
    (push M.omega (push E (push A fun _ => V))) ?_
  intro i
  simp only [all_ok,imp_ok,mem_ok,both_ok,neg_ok,cell_ok _ h,push]
  constructor
  · intro r
    exact ⟨fun j d => (r _ j.property).1 ((e i j).mpr d),fun j d =>
      (r _ j.property).2 ((a i j).mpr d)⟩
  · intro r j nj
    exact ⟨fun t => r.1 _ ((e i ⟨j,nj⟩).mp t),fun t => r.2 _ ((a i ⟨j,nj⟩).mp t)⟩

include l
theorem lower {U : M.obj} (s : sat F U) :
    ∃ V, sat D V ∧ cover T P B (Holds M V) := by
  obtain ⟨V,sub,c⟩ := sectionIn h (zero h) U
  have a : ∀ i, Holds M V i ↔ node h U (zero h) i := c
  have eq : Holds M V = node h U (zero h) := funext fun i => propext (a i)
  have g : ∀ k i, Holds M F.gates (pair h k i) →
      (node h U k i ↔ nor F U (pair h k i)) :=
    fun k i => (s.2 _ (pair h k i).property).2.2.2
  have u : ∀ i, node h U (one h) i ↔ ¬ node h U (zero h) i :=
    fun i => (g _ _ ((l.1 ..).mpr (.inr (.inl rfl)))).trans (opposite h l U i)
  refine ⟨V,⟨sub,?_⟩,?_⟩
  · intro x nx
    let i : O M := ⟨x,nx⟩
    have row := s.2 _ (pair h (zero h) i).property
    refine ⟨fun y => (a i).mpr (row.1 ((l.2.2.2.1 ..).mpr ⟨rfl,y⟩)),
      fun n v => row.2.1 ((l.2.2.2.2 ..).mpr (.inl ⟨rfl,n⟩)) ((a i).mp v),?_,?_⟩
    · intro y ny xy
      exact (a i).trans ((row.2.2.1 _ (pair h (zero h) ⟨y,ny⟩).property
        ((l.2.2.1 ..).mpr ⟨rfl,rfl,xy⟩)).trans (a ⟨y,ny⟩).symm)
    · intro m
      exact (a i).trans ((g (zero h) i ((l.1 ..).mpr (.inl ⟨rfl,m⟩))).trans (original h l a i))
  · rw [eq]
    intro i
    have v : ¬ node h U (three h) i :=
      (s.2 _ (pair h (three h) i).property).2.1 ((l.2.2.2.2 ..).mpr (.inr rfl))
    have r := (g (three h) i ((l.1 ..).mpr (.inr (.inr (.inr rfl))))).trans (missing h l U i)
    have ex : ∃ j, T i j ∧ node h U (two h) j :=
      Classical.byContradiction fun n => v (r.mpr n)
    obtain ⟨j,t,w⟩ := ex
    exact ⟨j,t,(word h l U u j).mp ((g _ _ ((l.1 ..).mpr (.inr (.inr (.inl rfl))))).mp w)⟩
end Brief824.Layer

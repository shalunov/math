import Principal824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
open IU16410
namespace Brief824.Game
open Indexed UnionCode Approx Syntax
universe u v
variable {M : Sets.{u}} {N : Sets.{v}} (h : ZF M)

def turns (M : Sets.{u}) (E : M.obj) :=
  M.sub E M.omega ∧ M.mem M.empty E ∧ ∀ n, nat M n → (M.mem (M.succ n) E ↔ ¬ M.mem n E)

def closed (M : Sets.{u}) (S : M.obj) :=
  M.mem M.empty S ∧ ∀ n, nat M n → M.mem n S → M.mem (M.succ (M.succ n)) S

include h
theorem evens : ∃ E, turns M E := by
  let q := both (.mem 2 0) (.all (.imp (.mem 0 4) (.imp (.mem 0 1)
    (someQ (someQ (both (Path.F.inc 2 1) (both (Path.F.inc 1 0) (.mem 0 3))))))))
  obtain ⟨E,p⟩ := h.separation (.all (.imp q (.mem 1 0))) (push M.empty fun _ => M.omega) M.omega
  have e : ∀ i, M.mem i E ↔ nat M i ∧ ∀ S, closed M S → M.mem i S := by
    intro i
    rw [p]
    simp only [q,both_ok,all_ok,mem_ok,imp_ok,some_ok,Path.F.inc_ok h _,push,nat,closed]
    refine and_congr Iff.rfl (forall_congr' fun S => imp_congr (and_congr Iff.rfl ?_) Iff.rfl)
    apply forall_congr'
    intro n
    refine imp_congr Iff.rfl (imp_congr Iff.rfl ?_)
    constructor
    · rintro ⟨_,_,rfl,rfl,z⟩
      exact z
    · exact fun z => ⟨_,_,rfl,rfl,z⟩
  have z : M.mem M.empty E := (e _).mpr ⟨h.zero_nat,fun _ s => s.1⟩
  have c : closed M E := by
    refine ⟨z,fun n nn g => (e _).mpr ⟨h.succ_nat (h.succ_nat nn),?_⟩⟩
    exact fun S cs => cs.2 _ nn (((e _).mp g).2 S cs)
  have inv : ∀ n, nat M n → M.mem (M.succ n) E →
      ∃ i, nat M i ∧ n = M.succ i ∧ M.mem i E := by
    intro n nn ne
    obtain ⟨D,f⟩ := h.separation (neg (.eq 0 1)) (fun _ => M.succ n) E
    have d : ∀ i, M.mem i D ↔ M.mem i E ∧ i ≠ M.succ n := fun i => f i
    apply Classical.byContradiction
    intro no
    have cd : closed M D := by
      refine ⟨(d _).mpr ⟨z,?_⟩,?_⟩
      · exact fun t => h.ne_empty ((h.succ_iff n n).mpr (.inl rfl)) t.symm
      intro i ni m
      have g := ((d i).mp m).1
      exact (d _).mpr ⟨c.2 _ ni g,fun t => no
        ⟨i,ni,(Path.succ_inj h (h.succ_nat ni) nn t).symm,g⟩⟩
    exact ((d _).mp (((e _).mp ne).2 D cd)).2 rfl
  refine ⟨E,fun i m => ((e _).mp m).1,z,?_⟩
  let f := someQ (both (Path.F.inc 1 0) (equiv (.mem 0 2) (neg (.mem 1 2))))
  refine inductionNat h _ f (fun _ => E) ?_ ?_ ?_
  · intro i _
    simp only [f,some_ok,both_ok,Path.F.inc_ok h _,equiv_ok,mem_ok,neg_ok,push,exists_eq_left]
  · constructor
    · intro t _
      obtain ⟨i,_,u,_⟩ := inv _ h.zero_nat t
      exact h.ne_empty ((h.succ_iff i i).mpr (.inl rfl)) u.symm
    · exact fun nz => False.elim (nz z)
  intro n nn ih
  constructor
  · intro t m
    obtain ⟨i,ni,u,g⟩ := inv _ (h.succ_nat nn) t
    rw [← Path.succ_inj h nn ni u] at g
    exact ih.mp m g
  · exact fun a => c.2 _ nn (Classical.byContradiction fun b => a (ih.mpr b))

omit h in
theorem turns_up (j : Inner N M) {E : N.obj} (e : turns N E) : turns M (j.i E) := by
  refine ⟨?_,j.empty ▸ (j.mem ..).mpr e.2.1,?_⟩
  · intro x t
    obtain ⟨n,m,rfl⟩ := j.unpack t
    exact (j.nat_iff n).mpr (e.1 n m)
  · intro x nx
    obtain ⟨n,m,rfl⟩ := j.nat_back nx
    rw [← j.succ,j.mem,j.mem,e.2.2 _ m]
end Brief824.Game

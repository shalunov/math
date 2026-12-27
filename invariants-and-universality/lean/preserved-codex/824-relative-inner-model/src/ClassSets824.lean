import Schemas824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410
namespace Brief824.Relative
open Syntax
universe u
variable {M : Sets.{u}} (h : ZF M)

variable {p X Y A B : M.obj}
include h
theorem empty_mem (p : M.obj) : inside M p M.empty :=
  all_ordinals h p (ZF.downward h.omega_ord h.zero_nat)
theorem omega_mem (p : M.obj) : inside M p M.omega := all_ordinals h p h.omega_ord

theorem pairing (a : inside M p A) (b : inside M p B) : inside M p (M.pair A B) := by
  obtain ⟨i,Z,o,l,u,v⟩ := common_level h a b
  obtain ⟨T,t⟩ := level_exists h p _ (h.succ_ord o)
  exact ⟨_,_,h.succ_ord o,t,(next h o l t _).mpr (pair_subset h p u v)⟩

theorem unions (a : inside M p A) : inside M p (M.sUnion A) := by
  obtain ⟨i,Z,o,l,u⟩ := a
  obtain ⟨T,t⟩ := level_exists h p _ (h.succ_ord o)
  refine ⟨_,_,h.succ_ord o,t,(next h o l t _).mpr ?_⟩
  have tr := transitive h o l
  refine bounded_subset h (someQ (both (.mem 0 2) (.mem 1 0))) (fun _ => A) (fun _ _ => u) ?_
  intro x
  rw [h.union_spec,interp_some]
  constructor
  · rintro ⟨y,m,e⟩
    have b := tr _ u _ m
    exact ⟨tr _ b _ e,y,b,(interp_both ..).mpr ⟨m,e⟩⟩
  · rintro ⟨_,y,_,v⟩
    exact ⟨_,(interp_both ..).mp v⟩

theorem stage_covers (p : M.obj) (sub : ∀ x, M.mem x A → inside M p x) :
    ∃ a X, M.Ordinal a ∧ level M p a X ∧ M.sub A X := by
  let P := fun x a => ∃ Y, level M p a Y ∧ M.mem x Y
  let q : RuleF := fun w z d i a =>
    someQ (both (F.levelF (w+1) (z+1) (d+1) (a+1) 0) (.mem (i+1) 0))
  have k : presents M p P q := by
    intro v w z d i a e u t
    unfold q
    rw [some_ok]
    refine exists_congr fun Y => ?_
    rw [both_ok,F.level_ok h (push Y v) (w+1) (z+1) (d+1) (a+1) 0 e u,mem_ok]
    simp only [push,t]
  obtain ⟨a,o,v⟩ := bound h (S := A) k (by
    intro x m
    obtain ⟨i,Y,r,t,y⟩ := sub x m
    exact ⟨i,r,Y,t,y⟩)
  obtain ⟨X,l⟩ := level_exists h p a o
  refine ⟨_,_,o,l,?_⟩
  intro x m
  obtain ⟨i,r,t,Y,y,u⟩ := v x m
  exact monotone h r o t y l _ u

theorem inner_power (a : inside M p A) :
    ∃ B, inside M p B ∧ ∀ x, M.mem x B ↔ inside M p x ∧ M.sub x A := by
  obtain ⟨B,e⟩ := h.separation (F.insideF 1 2 3 0)
    (push M.omega (push M.empty fun _ => p)) (M.power A)
  have k : ∀ x, M.mem x B ↔ inside M p x ∧ M.sub x A := by
    intro x
    rw [e,h.power_spec,F.inside_ok h _ _ _ _ _ rfl rfl]
    exact and_comm
  obtain ⟨i,X,o,l,b⟩ := stage_covers h p (A := B) (fun x m => ((k _).mp m).1)
  obtain ⟨j,Y,r,t,u,v⟩ := common_level h (level_inside h o l) a
  have tr := transitive h r t
  obtain ⟨Z,z⟩ := level_exists h p _ (h.succ_ord r)
  refine ⟨B,⟨_,_,h.succ_ord r,z,(next h r t z _).mpr ?_⟩,k⟩
  refine bounded_subset h (.all (.imp (.mem 0 1) (.mem 0 2))) (fun _ => A) (fun _ _ => v) ?_
  intro x
  constructor
  · intro m
    exact ⟨tr _ u _ (b _ m),fun y _ e => ((k _).mp m).2 y e⟩
  · rintro ⟨m,g⟩
    exact (k _).mpr ⟨⟨_,_,r,t,m⟩,fun y d => g y (tr _ m _ d) d⟩
end Brief824.Relative

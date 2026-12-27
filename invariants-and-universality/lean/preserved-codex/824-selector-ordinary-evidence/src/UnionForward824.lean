import UnionWire824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000
open IU16410
namespace Brief824.UnionCode
open Indexed
universe u
variable {M : Sets.{u}} (h : ZF M) {L : Lists M} {p x y V : M.obj}
  (v : Circuit.correct M p x y V)
  (e : ∀ i j : O M, edge M p i.val j.val ↔ wiring h L i j)
include v e

theorem opposite (i : O M) :
    Holds M V (pair h (four h) i) ↔ ¬ Holds M V (pair h (three h) i) := by
  have n := numbers h
  rw [nor h v e (three h) i (by grind) (by grind)]
  simp only [pos_wires,exists_eq_left,Classical.not_not]

theorem hit (i : O M) :
    (∃ j, wiring h L (pair h (four h) i) j ∧ Holds M V j) ↔
      clause L x y (fun k => Holds M V (pair h (three h) k)) i := by
  constructor
  · rintro ⟨j,ij,hj⟩
    obtain ⟨b,k,rfl⟩ := decompose h j
    rcases (neg_wires h ..).mp ij with ⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩
    · exact .inl ⟨_,t,(leaves h v k).1.mp hj⟩
    · exact .inr (.inl ⟨_,t,(leaves h v k).2.mp hj⟩)
    · exact .inr (.inr (.inl ⟨_,t,hj⟩))
    · exact .inr (.inr (.inr ⟨_,t,(opposite h v e k).mp hj⟩))
  · rintro (⟨k,t,u⟩|⟨k,t,u⟩|⟨k,t,u⟩|⟨k,t,u⟩)
    · exact ⟨_,(neg_wires h i (zero h) k).mpr (.inl ⟨rfl,t⟩),(leaves h v k).1.mpr u⟩
    · exact ⟨_,(neg_wires h i (one h) k).mpr (.inr (.inl ⟨rfl,t⟩)),(leaves h v k).2.mpr u⟩
    · exact ⟨_,(neg_wires h i (three h) k).mpr (.inr (.inr (.inl ⟨rfl,t⟩))),u⟩
    · exact ⟨_,(neg_wires h i (four h) k).mpr (.inr (.inr (.inr ⟨rfl,t⟩))),
        (opposite h v e k).mpr u⟩

theorem solution (validL : valid L) :
    ∃ W, solves L x y W ∧ ∀ k, (Holds M V (pair h (two h) k) ↔
      ∃ i, L.out k i ∧ Holds M W i) := by
  obtain ⟨W,sub,hw⟩ := sectionIn h (three h) V
  have ne := numbers h
  refine ⟨W,⟨sub,?_⟩,?_⟩
  · intro i
    rw [hw]
    have f := nor h v e (four h) i (by grind) (by grind)
    rw [hit h v e,opposite h v e] at f
    have eq : Holds M W = (fun k => Holds M V (pair h (three h) k)) :=
      funext fun k => propext (hw k)
    rw [eq]
    exact ⟨fun a => Classical.byContradiction fun n => f.mpr n a,
      fun b => Classical.byContradiction fun n => f.mp n b⟩
  · intro k
    obtain ⟨a,ha,uniq⟩ := validL.2 k
    rw [nor h v e (two h) k (by grind) (by grind)]
    constructor
    · intro n
      refine ⟨a,ha,(hw _).mpr (Classical.byContradiction ?_)⟩
      exact fun na => n ⟨_,(output_wires h ..).mpr ⟨a,rfl,ha⟩,(opposite h v e a).mpr na⟩
    · rintro ⟨i,hi,wi⟩ ⟨t,u,vt⟩
      obtain ⟨j,rfl,hj⟩ := (output_wires h ..).mp u
      have ij := (uniq _ hi).trans (uniq _ hj).symm
      subst j
      exact (opposite h v e i).mp vt ((hw _).mp wi)

omit v e in
include h in
theorem compile (s : stored L) (vl : valid L) :
    ∃ q, code M q ∧ ∀ a b, real M a → real M b →
      (∃ U, solves L a b U ∧ ∀ W, solves L a b W → W = U) ∧
      ∀ k : O M, (accepts L a b k ↔ eval M q a b k.val) := by
  obtain ⟨q,hq,recQ⟩ := record h (wiring_in h s) (wiring_wf h vl)
  refine ⟨q,hq,?_⟩
  intro a b ra rb
  obtain ⟨T,c,_⟩ := Circuit.semantics h hq ra rb
  obtain ⟨U,sol,result⟩ := solution h c recQ vl
  refine ⟨⟨U,sol,fun _ sw => unique h vl sw sol⟩,?_⟩
  intro k
  rw [emitted h hq ra rb c,result]
  constructor
  · rintro ⟨W,sw,ok⟩
    rw [unique h vl sw sol] at ok
    exact ok
  · exact fun ok => ⟨U,sol,ok⟩
end Brief824.UnionCode

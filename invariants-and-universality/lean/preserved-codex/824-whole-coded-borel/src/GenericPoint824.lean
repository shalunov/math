import GenericBits824
import GenericNor824
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
set_option maxRecDepth 5200
open IU16410
namespace Brief824.Degree
open Relative Game Indexed Approx
open Syntax UnionCode Run
open IU11121.Forcing (Generic Refines)
variable {V : ZFCModel.{0}} (h : ZF V.toSets) (z : choice V.toSets)
variable {G : Set V.obj} (g : Generic (coinOrder (V:=V) h z) G)
variable {p q f A i b k : V.obj}

variable {N : Sets.{0}} (j : Inner V.toSets N) {H U r : N.obj}
variable (l : ∀ x, N.mem (j.i x) H ↔ x ∈ G)
variable (wo : ∀ D, ∃ E, wellOrder V.toSets D E)
include g l wo in
theorem generic_point : ∃ r, randomPoint j H r := by
  obtain ⟨A,a,e⟩ := bit_events wo h
  obtain ⟨r,t,y⟩ := j.outside.characteristic membershipF (push (j.i A) fun _ => H)
  refine ⟨r,t,?_⟩
  intro i ni q cq d
  refine (y _ ((j.nat_iff _).mpr ni)).trans ((membership_ok j a H ni).trans ?_)
  rw [l,l]
  exact generic_equiv h z g (a.2 i ni) cq fun x rx => (e _ ni x rx).trans (d _ rx).symm

include h l in
theorem generic_input (r0 : randomPoint j H r)
    (e : nodeEvents V.toSets p f f A) (y : ∀ x, real V.toSets x → V.app f x = x)
    (v : idx V.toSets b k i) (s : V.mem b V.two) :
    V.app A i ∈ G ↔ N.app r (j.i k) = N.one := by
  rw [← l]
  apply Iff.symm
  refine r0.2 k v.2.1 _ (e.1.2 _ v.2.2.1) ?_
  intro x rx
  obtain ⟨T,t,m⟩ := e.2 x rx
  rw [m _ v.2.2.1,t.2 _ _ _ v,y _ rx]
  rcases h.bool_choice s with b0 | b1
  · exact ⟨fun a => a.elim And.right (fun d => d.elim And.right (fun n => (n.1 s).elim)),
      fun a => Or.inl ⟨b0,a⟩⟩
  · exact ⟨fun a => a.elim And.right (fun d => d.elim And.right (fun n => (n.1 s).elim)),
      fun a => Or.inr (.inl ⟨b1,a⟩)⟩

include g l wo in
theorem generic_correct (cp : code V.toSets p) (r0 : randomPoint j H r)
    (e : nodeEvents V.toSets p f f A) (y : ∀ x, real V.toSets x → V.app f x = x) :
    ∃ U, Circuit.correct N (j.i p) r r U ∧ ∀ i, nat V.toSets i →
      (N.mem (j.i i) U ↔ V.app A i ∈ G) := by
  obtain ⟨T,t,u⟩ := set_of_events j e.1 H
  have d (i) (ni : nat V.toSets i) := (u i ni).trans (l _)
  refine ⟨T,⟨t,?_⟩,d⟩
  intro a n m idx'
  obtain ⟨x,_,rfl⟩ := j.nat_back idx'.1
  obtain ⟨k,_,rfl⟩ := j.nat_back idx'.2.1
  obtain ⟨i,ni,rfl⟩ := j.nat_back idx'.2.2.1
  have v := (j.idx_iff ..).mp idx'
  rw [d i ni,← j.empty,← j.one,← j.two,j.eq_iff,j.eq_iff,j.mem]
  rw [j.one]
  by_cases s : V.mem x V.two
  · rw [generic_input h j l r0 e y v s]
    refine ⟨fun a => ?_,fun a => a.elim And.right (fun u => u.elim And.right (fun n => (n.1 s).elim))⟩
    exact (h.bool_choice s).elim (fun b => .inl ⟨b,a⟩) (fun b => .inr (.inl ⟨b,a⟩))
  rw [generic_nor h z g wo cp e v s]
  constructor
  · intro b
    refine .inr (.inr ⟨s,?_⟩)
    intro m em
    have mn : nat N m := by obtain ⟨_,i',_⟩ := em; exact i'.2.1
    obtain ⟨a,na,rfl⟩ := j.nat_back mn
    exact fun a' => b a ((j.edge_iff cp.1 ..).mp em) ((d a na).mp a')
  · rintro (⟨rfl,_⟩|⟨rfl,_⟩|⟨_,o⟩)
    · exact (s (h.zero_le (h.succ_nat h.zero_nat))).elim
    · exact (s ((h.succ_iff ..).mpr (.inl rfl))).elim
    intro a r' m
    have na : nat V.toSets a := by obtain ⟨_,i',_⟩ := r'; exact i'.2.1
    exact o _ ((j.edge_iff cp.1 ..).mpr r') ((d _ na).mpr m)

include g l wo in
/-- The generic real reads every ground Borel event in the extension. -/
theorem generic_real : ∃ r, real N r ∧ ∀ p, code V.toSets p →
    (event N (j.i p) r ↔ p ∈ G) := by
  obtain ⟨r,a⟩ := generic_point h z g j l wo
  obtain ⟨f,m,y⟩ := identity_reader h
  refine ⟨r,a.1,fun p cp => ?_⟩
  obtain ⟨A,e⟩ := node_events h wo cp m m
  obtain ⟨T,t,d⟩ := generic_correct h z g j l wo cp a e y
  obtain ⟨i,v⟩ := Address.index_total h (two h).property h.zero_nat
  have v' : idx N (j.i V.two) (j.i V.empty) (j.i i) := (j.idx_iff ..).mpr v
  rw [j.two,j.empty] at v'
  refine (event_at_node j.outside ((j.code_iff _).mpr cp) a.1 t v').trans
    ((d i v.2.2.1).trans (generic_equiv h z g (e.1.2 _ v.2.2.1) cp ?_))
  intro x rx
  obtain ⟨U,u,o⟩ := e.2 x rx
  rw [y _ rx] at u
  exact (o _ v.2.2.1).trans (event_at_node h cp rx u v).symm

end Brief824.Degree

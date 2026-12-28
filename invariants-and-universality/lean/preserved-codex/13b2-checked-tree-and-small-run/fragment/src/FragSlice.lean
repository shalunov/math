import FragRequirements
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open FirstTrace IU11121.Forcing
variable {l : List Formula} {p q r F E : V.obj}

def inclusionFormula : Formula := .all (.imp (.mem 0 1) (.mem 0 2))

structure Slice (V : ZFCModel.{0}) (H A T f : V.obj) (l : List Formula) : Prop where
  d : Collapse V H A T f l
  trans : V.isTrans H
  tests : Agrees V H inclusionFormula A
  requirements : Requirements V A
  firstSet : V.mem (pres V).carrier A
  tapes : V.mem (C V) A

namespace Slice
variable (u : Slice V H A T f l)
include u

theorem subset (a : V.mem x A) (b : V.mem y A) :
    V.sub (V.app f x) (V.app f y) ↔ V.sub x y := by
  constructor
  · intro k z c
    have w : ∀ z, V.mem z H → V.mem z x → V.mem z y := by
      apply (u.tests (push x (V.env y)) ?_).mp
      · intro i m n
        exact (u.d.reflects m b).mp (k _ ((u.d.reflects m a).mpr n))
      rintro (_|i)
      · exact a
      exact b
    exact w z (u.trans _ (u.d.hull.inside _ a) _ c) c
  intro k z c
  obtain ⟨i,m,g,rfl⟩ := (u.d.graph.image a).mp c
  exact (u.d.reflects m b).mpr (k i g)

theorem reals : V.mem x (V.app f (C V)) ↔ V.mem x T ∧ V.mem x (C V) := by
  rw [u.d.graph.image u.tapes]
  constructor
  · rintro ⟨i,m,n,rfl⟩
    exact ⟨(u.d.maps.1.2 _ m).1,by rwa [u.d.real n m]⟩
  rintro ⟨a,b⟩
  obtain ⟨i,m,rfl⟩ := u.d.maps.2 _ a
  have s := (V.laws.power_spec _ _).mp b
  rw [← u.d.omega] at s
  exact ⟨_,m,(V.laws.power_spec _ _).mpr ((u.subset m u.d.hull.nat).mp s),rfl⟩

theorem tapes_in : V.mem x (V.app f (C V)) → V.mem x A := by
  intro b
  obtain ⟨i,m,n,rfl⟩ := (u.d.graph.image u.tapes).mp b
  rwa [u.d.real n m]

theorem conditions (s : V.sub B (pres V).carrier) (m : V.mem B A) :
    V.mem x (V.app f B) ↔ V.mem x A ∧ V.mem x B := by
  rw [u.d.graph.image m]
  have w (i) (c : V.mem i A) (r : V.mem i B) :=
    u.d.assignment (((pres V).valid _).mp (s _ r)) c
  constructor
  · rintro ⟨i,c,r,rfl⟩
    rw [w _ c r]
    exact ⟨c,r⟩
  exact fun ⟨c,r⟩ => ⟨_,c,r,w _ c r⟩

theorem entry : V.mem p (V.app f (pres V).carrier) ↔ V.mem p A ∧ Valid V p :=
  (u.conditions (fun _ e => e) u.firstSet).trans (and_congr_right fun _ => (pres V).valid p)

theorem sub : V.sub (V.app f (pres V).carrier) (pres V).carrier :=
  fun _ m => ((pres V).valid _).mpr (u.entry.mp m).2

theorem dense (m : V.mem B A) (k : DenseIn V (pres V).carrier B) :
    DenseIn V (V.app f (pres V).carrier) (V.app f B) := by
  refine ⟨(u.subset m u.firstSet).mpr k.1,?_⟩
  intro p b
  obtain ⟨a,v⟩ := u.entry.mp b
  obtain ⟨q,c,t,z⟩ := u.requirements.2.2 p B a m v k
  exact ⟨_,(u.conditions k.1 m).mpr ⟨c,t⟩,z⟩

end Slice

end IU13B2.Dyadic.Fragment

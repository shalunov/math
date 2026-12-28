import FragBook
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

open FirstTrace IU11121.Forcing
variable {l : List Formula} {p q r F E : V.obj}

open StemCode FixLabels
variable {π e d r B₀ R I N : V.obj} {W : Stock V}

structure Record (W : Stock V) (f π e d r B₀ R I X K a : V.obj) : Prop where
  grid : V.app f π = π
  book : Book V (V.app f W.Q) (V.app f π) (V.app f e)
  tape : V.app f r = r
  range : V.app f B₀ = B₀
  rows : V.app f R = R
  support : V.app f I = I
  inputs : V.app f X = X
  labels : V.app f K = K
  assignment : V.app f a = a
  written : Written V π (V.app f e) R r
  pair : V.atPair (V.app f d) r R
  decode : V.app (V.app f d) r = R
  graph : V.Rel V.omega (V.app f W.Q) R
    (StemCode.Read V V.omega V.empty (V.app f (C V)) π (V.app f e) r)
  enumerates : ∀ q, V.mem q B₀ ↔ ∃ i, V.mem i V.omega ∧ V.atPair R i q
  marked : ∀ i s J x, V.mem i V.omega → V.atPair R i (V.ordered s J) → V.mem x J →
    V.atPair a x (V.app K x) ∧ ForcesValue V a x (V.app K x)

theorem Candidate.record (u : Candidate W H A T f l) (m : missing ∈ l)
    (b : Book V W.Q π e) (y : Decoder V W.Q π e d)
    (s : Stored W π e d r B₀ R) (w : Settled W N d r B₀ R I X K a)
    (z : V.mem π A) (h : V.mem e A) (j : V.mem d A) (v : V.mem r A)
    (n : V.mem B₀ A) (o : V.mem R A) (p : V.mem I A) (q : V.mem X A)
    (t : V.mem K A) (i : V.mem a A) :
    Record W f π e d r B₀ R I X K a := by
  have k := u.slice.d
  obtain ⟨eq,app⟩ := k.decoded (W := W) y s j v o
  obtain ⟨sub,wr⟩ := u.writing m b h s n
  have map := (u.codes m b h).1
  have books := u.book m b h z
  refine ⟨k.grid b.1 z,books,k.real s.real v,k.antichain (W := W) s.sub s.count n,
    k.rows (W := W) s.roster s.sub o,k.hands w.support p,k.scope w.support q,
    k.map_fixed w.support.count w.support.reals w.labels.1 t,k.assignment w.decision.1 i,
    wr,eq,app,⟨?_,?_⟩,s.roster.range_eq,?_⟩
  · intro x l
    have rel := y.2 r s.real
    rw [s.decode] at rel
    obtain ⟨i,q,m,_,rfl⟩ := rel.1 _ l
    exact ⟨_,_,m,sub _ ((s.roster.range_eq _).mpr ⟨_,m,l⟩),rfl⟩
  · intro i x hi hx
    rw [k.grid b.1 z] at books
    apply (read_entry books sub s.roster wr hi hx).symm.trans
    unfold StemCode.Read
    refine and_congr_right fun _ => exists_congr fun j => ?_
    constructor
    · rintro ⟨_,e,l⟩
      exact ⟨(pair_domain map e).2,e,l⟩
    exact fun ⟨z,e,l⟩ => ⟨(u.slice.reals.mp z).2,e,l⟩
  intro i s J x hi l hx
  have marks := w.forces_labels hi l hx
  exact ⟨marks.2.1,marks.2.2.1⟩

end IU13B2.Dyadic.Fragment

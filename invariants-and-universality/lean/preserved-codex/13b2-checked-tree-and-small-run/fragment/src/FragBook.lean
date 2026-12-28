import FragRegistry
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

namespace Candidate
variable (u : Candidate W H A T f l)
include u

theorem codes (m : missing ∈ l) (b : Book V W.Q π e) (h : V.mem e A) :
    V.Map (V.app f e) (V.app f W.Q) (V.app f (C V)) ∧
    ∀ q, V.mem q (V.app f W.Q) → V.app (V.app f e) q = V.app e q := by
  obtain ⟨p,w⟩ := u.slice.map_collapse m b.2.1 h u.second u.slice.tapes
  refine ⟨p,?_⟩
  intro q j
  obtain ⟨x,y⟩ := (u.slice.d.stock W u.second).mp j
  have z := w q y x
  rw [u.slice.d.second (W := W) x y,u.slice.d.real (b.2.1.2 q x).1
    (u.slice.app_closed m b.2.1 h y x)] at z
  exact z

theorem book (m : missing ∈ l) (b : Book V W.Q π e) (h : V.mem e A) (z : V.mem π A) :
    Book V (V.app f W.Q) (V.app f π) (V.app f e) := by
  obtain ⟨p,w⟩ := u.codes m b h
  rw [u.slice.d.grid b.1 z]
  refine ⟨b.1,⟨p.1,fun q n => ⟨(u.slice.reals.mp (p.2 _ n).1).2,(p.2 _ n).2⟩⟩,?_⟩
  intro x y a c eq
  rw [w x a,w y c] at eq
  have t (q) := u.slice.d.stock (x := q) W u.second
  exact b.2.2 _ _ (((t _).mp a).1) (((t _).mp c).1) eq

theorem code_edge (m : missing ∈ l) (b : Book V W.Q π e) (h : V.mem e A)
    (q0 : V.mem q (V.app f W.Q)) :
    V.atPair (V.app f e) q y ↔ V.atPair e q y := by
  obtain ⟨p,w⟩ := u.codes m b h
  have a := ((u.slice.d.stock W u.second).mp q0).1
  have z := w q q0
  constructor
  · intro n
    have k := z.symm.trans (map_at p n)
    exact k ▸ (b.2.1.2 _ a).2
  intro n
  have k := z.trans (map_at b.2.1 n)
  exact k ▸ (p.2 _ q0).2

theorem writing (m : missing ∈ l) (b : Book V W.Q π e) (h : V.mem e A)
    (s : Stored W π e d r B₀ R) (n : V.mem B₀ A) :
    V.sub B₀ (V.app f W.Q) ∧ Written V π (V.app f e) R r := by
  have t : V.sub B₀ (V.app f W.Q) :=
    fun x a => (u.slice.d.stock W u.second).mpr ⟨s.sub _ a,u.slice.d.hull.elements _ n s.count _ a⟩
  refine ⟨t,?_⟩
  intro i k a c
  apply (s.written i k a c).trans
  unfold Paint
  refine exists_congr fun q => exists_congr fun y => and_congr_right fun z => ?_
  exact and_congr (u.code_edge m b h (t q ((s.roster.range_eq q).mpr ⟨_,a,z⟩))).symm Iff.rfl

end Candidate

end IU13B2.Dyadic.Fragment

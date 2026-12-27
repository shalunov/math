import Complete824
import IU11121Truth
import Selection16410
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
open IU16410 IU16410.ZFCModel
namespace Brief824.Degree.ReadAny
open Relative
variable {V : ZFCModel.{0}} (h : ZF V.toSets) (z : choice V.toSets)

theorem orders (V : ZFCModel.{0}) : ∀ D, ∃ E, wellOrder V.toSets D E := by
  intro D
  obtain ⟨α,o,L,m,t,_⟩ := V.laws.choice D
  obtain ⟨E,e⟩ := V.relate D D (V.env L)
    (fun s => ∃ a b, V.atPair (s 2) (s 0) a ∧ V.atPair (s 2) (s 1) b ∧ V.mem b a) (by int16410)
  have l {x y : V.obj} (a : V.mem x D) (b : V.mem y D) :
      V.atPair E x y ↔ V.mem (V.app L y) (V.app L x) := by
    rw [e.2 x y a b]
    dsimp only [push,ZFCModel.env]
    exact ⟨fun ⟨_,_,p,q,g⟩ => by rw [map_at m p,map_at m q]; exact g,
      fun g => ⟨_,_,(m.2 _ a).2,(m.2 _ b).2,g⟩⟩
  refine ⟨E,?_,?_,?_⟩
  · intro S a ne
    obtain ⟨U,u⟩ := V.cut α (push S (V.env L))
      (fun s => ∃ x, V.mem x (s 1) ∧ V.atPair (s 2) x (s 0)) (by int16410)
    have st {x} (p : V.mem x S) : V.mem (V.app L x) U :=
      (u _).mpr ⟨(m.2 _ (a _ p)).1,x,p,(m.2 _ (a _ p)).2⟩
    have w : U ≠ V.empty := by
      intro eq
      exact ne (V.laws.ext _ _ fun x => iff_of_false
        (fun b => V.laws.empty_spec _ (eq ▸ st b)) (V.laws.empty_spec _))
    obtain ⟨i,k,f⟩ := V.laws.foundation U w
    obtain ⟨_,x,b,r⟩ := (u _).mp k
    refine ⟨x,b,fun y c q => f _ ?_ (st c)⟩
    dsimp only [push,ZFCModel.env] at r
    rw [← map_at m r]
    exact (l (a _ b) (a _ c)).mp q
  · intro x y a b
    rcases o.2.2 _ _ (m.2 _ a).1 (m.2 _ b).1 with g|g|g
    · exact .inl (t x y a b g)
    · exact .inr (.inr ((l b a).mpr g))
    exact .inr (.inl ((l a b).mpr g))
  · intro x y r a b c u v
    exact (l a c).mpr (o.2.1 _ (m.2 _ a).1 _ ((l a b).mp u) _ ((l b c).mp v))

def eventSup (V : ZFCModel.{0}) (P : V.obj → Prop) (s : V.obj) :=
  code V.toSets s ∧
  (∀ p, P p → aeLe V.toSets (event V.toSets p) (event V.toSets s)) ∧
  ∀ t, code V.toSets t →
    (∀ p, P p → aeLe V.toSets (event V.toSets p) (event V.toSets t)) →
    aeLe V.toSets (event V.toSets s) (event V.toSets t)

include h z in
theorem sup_exists (A : V.obj) (c : ∀ p, V.mem p A → code V.toSets p) :
    ∃ p, eventSup V (fun x => V.mem x A) p := by
  by_cases e : ∃ x, V.mem x A
  · obtain ⟨x,m⟩ := e
    obtain ⟨R,p,_,b,k,_,u,l⟩ := event_family_sup h z (orders V) m c
    exact ⟨p,k,u,fun t ct g => l t ct fun i ni => g _ (b i ni)⟩
  obtain ⟨p,m,b⟩ := bottom h
  exact ⟨p,m,fun x a => False.elim (e ⟨x,a⟩),fun _ _ _ =>
    ae_of h fun _ r i => False.elim (b _ r i)⟩

end Brief824.Degree.ReadAny

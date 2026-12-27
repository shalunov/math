import IU13BLRelClosed
import IU13BLTrCoverParameters

/-! The same map restricted to the elements of a set and its image is
elementary for the entire generated syntax, including internal arities. -/
namespace IU13B1.Large.Lift
open IU16410 IU16410.ZFCModel
variable {M : ZFCModel.{0}} {n X Y U V F H J A B D E R S i j s t a u v : M.obj}

theorem TruthAlgebra.restrict (h : TruthAlgebra M X Y J)
    (tx : M.isTrans X) (ty : M.isTrans Y) (ma : M.mem A X) :
    ∃ k, Elementary M A (M.app J A) k ∧ ∀ x, M.mem x A → M.app k x = M.app J x := by
  have mb := (h.1.2 _ ma).1
  obtain ⟨k,m,inj,eq⟩ := restrict_map h.1 h.2.1 (tx _ ma)
    (fun _ hx => (h.elementary.mem_iff (tx _ ma _ hx) ma).mpr hx)
  refine ⟨k,⟨m,inj,?_⟩,eq⟩
  intro n hn U V u v D E gen s t hs ht p
  obtain ⟨F,f⟩ := M.map_space (M.succ n) X
  obtain ⟨H,g⟩ := M.map_space (M.succ n) Y
  obtain ⟨O,o,w⟩ := h.2.2 _ (M.laws.infinity.1.2 _ hn) _ _ f g
  obtain ⟨L,l,r⟩ := rel_closed o tx ty ma mb u v f g
  obtain ⟨d,e,a,b,c⟩ := (r _ _).mp (gen _ l)
  have ms := (u _).mp hs
  have mt := (v _).mp ht
  obtain ⟨s',ms',b'⟩ := extend_tuple tx ma ms
  obtain ⟨t',mt',c'⟩ := extend_tuple ty mb mt
  have ss := (f _).mpr ms'
  have tt := (g _).mpr mt'
  refine (b.2.2 _ _ hs ss b').trans
    ((w _ _ a _ _ ss tt ?_).trans (c.2.2 _ _ ht tt c').symm)
  obtain ⟨r',x⟩ := (extends_iff ms ms').mp b'
  obtain ⟨q',y⟩ := (extends_iff mt mt').mp c'
  intro i hi
  rcases (M.mem_succ _ _).mp hi with l'|rfl
  · rw [← y _ l',← x _ l',p _ l',eq _ (ms.2 _ l').1]
  rw [r',q']

end IU13B1.Large.Lift

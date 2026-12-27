import IU11121Chains
set_option maxHeartbeats 6500000
set_option maxRecDepth 2500
open IU16410 IU16410.ZFCModel
namespace IU11121.ProductSpace
variable {V : ZFCModel.{0}} {j k x y b c u v w a d e f g p q r t s i n : V.obj}
noncomputable section
variable {A B C : N V}
variable {D E F K M L : N V} {l h o z : V.obj}

open IU11121.Forcing (Intersection intersection cap_event)
variable (P : Data V j x b c f g)

include P

theorem Data.clean_sigma (test : ∀ e, V.mem e l ↔ Clean V b g e) :
    Sigma V.toSets x l := by
  have sub : V.sub l b := fun z hz => ((test z).mp hz).1
  have full := (P.led.1 _).mpr (local_full V j x)
  refine ⟨fun z h => P.alg.2.1.1 z (sub z h),(test _).mpr (P.clean_field full),?_,?_⟩
  · intro a d t ha hd s
    exact (test _).mpr (P.clean_diff ((test _).mp ha) ((test _).mp hd) s)
  · intro p t m u
    obtain ⟨q,mq,iq,rd⟩ := prefix_maps (V := V) m
      (fun _ _ _ ha hd un => (test _).mpr (P.clean_join ((test _).mp ha) ((test _).mp hd) un))
    exact (test _).mpr (P.clean_increasing (map_widen (V := V) mq sub) iq (prefix_un (V := V) m u rd)
      (fun _ hn => (test _).mp (mq.2 _ hn).1))

theorem Data.measurable (he : V.mem e b) : Clean V b g e := by
  obtain ⟨l,test⟩ := P.test_family
  have gen := field_gen P.alg P.led.1
  exact (test e).mp (gen.2.2 l (P.clean_sigma test) (fun _ h => (test _).mpr (P.clean_field h)) _ he)

theorem Data.additive (ha : V.mem a b) (hd : V.mem d b) (dis : Disjoint V.toSets a d)
    (un : UnionOf V.toSets a d t) : Add V.toSets (V.app g a) (V.app g d) (V.app g t) := by
  apply (P.measurable ha).2 t a d (P.cup ha hd un)
  · intro z
    rw [un]; tauto
  · intro z
    rw [un]
    have := dis z
    tauto

theorem Data.full : UnitOne V.toSets (V.app g x) := by
  rw [P.same ((P.led.1 _).mpr (local_full V j x))]
  exact (norm P.alg.1 P.led).2

/-- Full probability for the actual ground extension map. -/
theorem Data.probability : Probability V.toSets x b g :=
  ⟨P.alg.2.1,P.ext.1,fun _ => P.cut,P.empty,P.full,fun _ _ _ => P.additive,
    fun _ _ => P.continuous⟩

omit P

theorem Construction.complete (h : Construction V k j x b c f g) :
    FairProduct V.toSets k j x b g := by
  obtain ⟨pr,alg,_,led,_,ext,_,_,_,_,_,cyl,_⟩ := h
  have d : Data V j x b c f g := ⟨alg,led,ext⟩
  exact ⟨pr,alg.1,alg.2,d.probability,fun _ _ _ _ _ fin ma md e t =>
    (cyl _ _ _ _ _ fin ma md e t).1⟩

theorem fair_product (V : ZFCModel.{0}) (k : V.obj) :
    ∃ j x b g, FairProduct V.toSets k j x b g := by
  obtain ⟨j,x,b,_,_,g,h⟩ := internal_product V k
  exact ⟨j,x,b,g,h.complete⟩

end
end IU11121.ProductSpace


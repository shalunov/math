import FragSuccessor
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.Fragment
variable {V : ZFCModel.{0}} {X Y U A B C₀ H K T S a b c f g i j k χ x y z : V.obj}

/-- Hereditary size at most k, equivalently below its successor. -/
def Hereditary (V : ZFCModel.{0}) (k x : V.obj) :=
  ∃ T, V.isTrans T ∧ V.mem x T ∧ V.AtMost T k

theorem size_of_range (m : V.Map f A B) (o : V.Onto f A B) : V.AtMost B A := by
  obtain ⟨r,h⟩ := V.relate B A (V.env f) (fun s => V.atPair (s 2) (s 1) (s 0)) (by int16410)
  change V.Rel B A r (fun x y => V.atPair f y x) at h
  refine disjoint_codes h ?_ (fun _ _ _ _ _ _ t l => (map_at m t).symm.trans (map_at m l))
  intro x hx
  obtain ⟨i,hi,rfl⟩ := o _ hx
  exact ⟨_,hi,(m.2 _ hi).2⟩

theorem indexing (h : V.AtMost T k) :
    ∃ D g, V.sub D k ∧ V.Map g D T ∧ V.Onto g D T ∧ V.InjOn g D := by
  obtain ⟨f,m,i⟩ := h
  obtain ⟨D,d⟩ := V.cut k (V.env f) (fun s => ∃ x, V.atPair (s 1) x (s 0)) (by int16410)
  change ∀ y, V.mem y D ↔ V.mem y k ∧ ∃ x, V.atPair f x y at d
  have t : V.Map f T D := ⟨m.1,fun x hx => ⟨(d _).mpr
    ⟨(m.2 _ hx).1,x,(m.2 _ hx).2⟩,(m.2 _ hx).2⟩⟩
  obtain ⟨g,p,j,o,_⟩ := inverse t i (fun y hy => by
    obtain ⟨x,l⟩ := ((d y).mp hy).2
    exact ⟨x,(pair_domain m l).1,map_at m l⟩)
  exact ⟨D,g,fun _ v => ((d _).mp v).1,p,o,j⟩

theorem stage_iff : StageMember V k x ↔ Hereditary V k x := by
  constructor
  · rintro ⟨D,R,i,f,T,s,_,_,⟨m,o,t,_⟩,l⟩
    have onto : V.Onto f D T := by
      intro y hy
      obtain ⟨j,hj,u⟩ := o _ hy
      exact ⟨_,hj,map_at m u⟩
    exact ⟨_,t,(pair_domain m l).2,ZFCModel.trans (size_of_range m onto) (sub_bound s)⟩
  · rintro ⟨T,h,hx,u⟩
    obtain ⟨D,g,s,m,o,_⟩ := indexing u
    obtain ⟨R,r⟩ := V.relate D D (V.env g)
      (fun t => ∃ p q, V.atPair (t 2) (t 0) p ∧ V.atPair (t 2) (t 1) q ∧ V.mem p q)
      (by int16410)
    change V.Rel D D R (fun i j => ∃ p q, V.atPair g i p ∧ V.atPair g j q ∧ V.mem p q) at r
    obtain ⟨i,hi,rfl⟩ := o _ hx
    refine ⟨_,_,_,_,_,s,hi,r.1,⟨m,?_,h,?_⟩,(m.2 _ hi).2⟩
    · intro y hy
      obtain ⟨j,hj,rfl⟩ := o _ hy
      exact ⟨_,hj,(m.2 _ hj).2⟩
    intro a b x y ha hb k l
    apply (r.2 _ _ ha hb).trans
    refine ⟨?_,fun e => ⟨_,_,k,l,e⟩⟩
    rintro ⟨p,q,t,v,w⟩
    exact (map_at m t).symm.trans (map_at m k) ▸ (map_at m v).symm.trans (map_at m l) ▸ w

structure Universe (V : ZFCModel.{0}) (k χ H : V.obj) : Prop where
  infinite : V.InfiniteCard k
  boundary : Boundary V k χ
  cofinality : V.Cofinality χ χ
  member : ∀ x, V.mem x H ↔ Hereditary V k x

theorem Universe.transitive (h : Universe V k χ H) : V.isTrans H := by
  intro x hx y hy
  obtain ⟨T,t,m,c⟩ := (h.member _).mp hx
  exact (h.member _).mpr ⟨T,t,t _ m _ hy,c⟩

end IU13B2.Dyadic.Fragment

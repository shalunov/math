import LoomCheck
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU16410.CohenRealization
namespace IU13B2.Dyadic.InternalTree.Loom
open IU11121.Forcing IU11121.Extension FirstTrace StemCode Cross Construction Reading Rise
variable {V E : ZFCModel.{0}} {X Y U A B H K T S a b c f g i j k x y z : V.obj}
variable {F R L P N D Q p q r d s t u v w n m l π τ : V.obj}
variable {W : Stock V} {e : Inclusion V E} {G : Set V.obj}

open Fragment
variable {J : V.obj}
theorem in_filter_hand (r : FirstTrace.Roster V U X P) (g : FilterOver V U P F)
    (s : V.sub J X) (f : FiniteSet V J) : ∃ a, V.mem a F ∧ ∀ x, V.mem x J → Has V a x := by
  obtain ⟨K,h⟩ := V.cut (V.power X) (V.env F)
    (fun e => ∃ p, V.mem p (e 1) ∧ ∀ x, V.mem x (e 0) → Has V p x) (by unfold Has; int16410)
  obtain ⟨p,i⟩ := g.nonempty
  have z : V.mem V.empty K := (h _).mpr
    ⟨(V.laws.power_spec _ _).mpr (fun _ u => (V.laws.empty_spec _ u).elim),_,i,
     fun _ u => (V.laws.empty_spec _ u).elim⟩
  refine ((h _).mp (closed_finite z ?_ s f)).2
  intro B x b y
  obtain ⟨u,_,e,l⟩ := (h _).mp b
  obtain ⟨D,d,k,den⟩ := r.hit_requirement y
  obtain ⟨_,j,v⟩ := g.meets D d den
  obtain ⟨_,m,c,t⟩ := g.directed _ _ e j
  refine (h _).mpr ⟨(V.laws.power_spec _ _).mpr ?_,_,m,?_⟩
  · intro w o
    exact ((V.adjoin_iff _ _ _).mp o).elim ((V.laws.power_spec _ _).mp u _) (fun eq => eq.symm ▸ y)
  intro w o
  rcases (V.adjoin_iff _ _ _).mp o with a|rfl
  · obtain ⟨_,f⟩ := l _ a
    exact ⟨_,c _ f⟩
  obtain ⟨_,f⟩ := ((k _).mp v).2
  exact ⟨_,t _ f⟩

theorem frozen_comparison (r : FirstTrace.Roster V U X P)
    (w : Portion V U W.Q Q) (g : FilterOver V U P F)
    (u : V.mem x Q) (v : V.mem y Q) :
    Edge V V.omega X (V.sUnion F) (V.ordered x y) ↔
      ∃ p, V.mem p F ∧ Edge V V.omega X p (V.ordered x y) := by
  obtain ⟨s,J,_,rfl⟩ := split_stock W ((w _).mp u).2
  obtain ⟨t,K,_,rfl⟩ := split_stock W ((w _).mp v).2
  obtain ⟨b,j⟩ := hands_inside r w v
  obtain ⟨a,i,l⟩ := in_filter_hand r g b j
  rw [edge_pair]
  constructor
  · rintro ⟨z,k,h⟩
    refine ⟨_,i,(edge_pair _ _ _ _ _ _ _ _).mpr ⟨z,k,?_⟩⟩
    intro x d
    obtain ⟨_,y,t,e⟩ := h _ d
    obtain ⟨_,m⟩ := l _ d
    exact ⟨_,y,(tape_unique r g (into_union i _ m) t) ▸ m,e⟩
  rintro ⟨p,m,h⟩
  obtain ⟨b,e,k⟩ := (edge_pair _ _ _ _ _ _ _ _).mp h
  refine ⟨b,e,?_⟩
  intro x d
  obtain ⟨_,y,t,l⟩ := k _ d
  exact ⟨_,y,into_union m _ t,l⟩

end IU13B2.Dyadic.InternalTree.Loom

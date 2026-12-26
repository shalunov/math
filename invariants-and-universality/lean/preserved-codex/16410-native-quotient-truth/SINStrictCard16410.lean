import SINWeightedJoin16410
import CardinalPreservation16410

/-! Strict comparison of internally finite cardinal slots. A strict
bound is enforced by an actual missed slot and the model's own finite
pigeonhole result, not by inequalities on external naturals. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

namespace IU16410.SINMetric
open ZFCModel
variable {M : ZFCModel.{0}}

def StrictCard (M : ZFCModel.{0}) (A B : M.obj) : Prop := M.AtMost A B ∧ ¬M.AtMost B A

theorem strict_card_transport {A B P Q : M.obj} (ab : StrictCard M A B)
    (ep : M.Equinum A P) (eq : M.Equinum B Q) : StrictCard M P Q :=
  ⟨ZFCModel.trans (sym_bound ep) (ZFCModel.trans ab.1 (small_of_equinum eq)),
    fun bad => ab.2 (ZFCModel.trans (small_of_equinum eq) (ZFCModel.trans bad (sym_bound ep)))⟩

theorem finite_product {A B P : M.obj} (h : M.Product A B P)
    (fa : FiniteSet M A) (fb : FiniteSet M B) : FiniteSet M P := by
  obtain ⟨a,ha,ea⟩ := fa
  obtain ⟨b,hb,eb⟩ := fb
  obtain ⟨Q,hQ⟩ := M.cartesian a b
  obtain ⟨c,hc,ec⟩ := finite_radius_product ha hb hQ
  exact ⟨c,hc,equinum_transitive (product_equinum h hQ ea eb) ec⟩

theorem strict_card_from_omission {A B C y : M.obj} (fB : FiniteSet M B)
    (sub : M.sub C B) (inside : M.mem y B) (outside : ¬M.mem y C) (embed : M.AtMost A C) :
    StrictCard M A B := by
  refine ⟨ZFCModel.trans embed (sub_bound sub),?_⟩
  intro bad
  obtain ⟨n,hn,eq⟩ := fB
  have nNonzero : n ≠ M.empty := by
    obtain ⟨f,fm,_,_⟩ := eq
    exact nonempty_set (fm.2 _ inside).1
  rcases M.pred n hn with z|⟨k,hk,rfl⟩
  · exact nNonzero z
  have small := delete_bound (small_of_equinum eq) inside sub outside
  exact smaller (M.finite_card hn) ((M.mem_succ k k).mpr (.inr rfl))
    (ZFCModel.trans (sym_bound eq) (ZFCModel.trans bad (ZFCModel.trans embed small)))

theorem strict_card_has_omission {A B : M.obj} (r : StrictCard M A B) :
    ∃ C y, M.sub C B ∧ M.mem y B ∧ ¬M.mem y C ∧ M.AtMost A C := by
  obtain ⟨f,fm,fi⟩ := r.1
  have miss : ∃ y, M.mem y B ∧ ¬∃ x, M.mem x A ∧ M.app f x = y := by
    apply Classical.byContradiction
    intro fail
    have onto : M.Onto f A B := fun y hy => Classical.byContradiction fun h => fail ⟨y,hy,h⟩
    exact r.2 (sym_bound ⟨f,fm,fi,onto⟩)
  obtain ⟨y,hy,nf⟩ := miss
  obtain ⟨C,hC⟩ := M.cut B (M.env y) (fun s => s 0 ≠ s 1) (by sets16410)
  exact ⟨C,y,fun x hx => ((hC _).mp hx).1,hy,fun h => ((hC _).mp h).2 rfl,
    f,⟨fm.1,fun x hx => ⟨(hC _).mpr ⟨(fm.2 _ hx).1,fun e => nf ⟨x,hx,e⟩⟩,(fm.2 _ hx).2⟩⟩,fi⟩

theorem product_strict_right {A B C P Q : M.obj} (p : M.Product A C P) (q : M.Product B C Q)
    (fB : FiniteSet M B) (fC : FiniteSet M C) (inh : ∃ x, M.mem x C)
    (lt : StrictCard M A B) : StrictCard M P Q := by
  obtain ⟨D,y,dB,yB,yD,inj⟩ := strict_card_has_omission lt
  obtain ⟨R,hR⟩ := M.cartesian D C
  obtain ⟨z,hz⟩ := inh
  have sub : M.sub R Q := by
    intro x hx
    obtain ⟨u,v,hu,hv,rfl⟩ := (hR _).mp hx
    exact (q _).mpr ⟨u,v,dB u hu,hv,rfl⟩
  have mQ := (q (M.ordered y z)).mpr ⟨y,z,yB,hz,rfl⟩
  have mR : ¬M.mem (M.ordered y z) R := by
    intro h
    obtain ⟨u,v,hu,_,eq⟩ := (hR _).mp h
    obtain ⟨rfl,rfl⟩ := ordered_inj eq
    exact yD hu
  exact strict_card_from_omission (finite_product q fB fC) sub mQ mR
    (product_atMost p hR inj (M.refl_bound C))

theorem tagged_atMost {A B P C D Q : M.obj} (p : Tagged M A B P) (q : Tagged M C D Q)
    (a : M.AtMost A C) (b : M.AtMost B D) : M.AtMost P Q := by
  obtain ⟨f,fm,fi⟩ := a
  obtain ⟨g,gm,gi⟩ := b
  let pairPred (x y : M.obj) :=
    (∃ u v, x = M.ordered M.empty u ∧ y = M.ordered M.empty v ∧ M.atPair f u v) ∨
    (∃ u v, x = M.ordered M.one u ∧ y = M.ordered M.one v ∧ M.atPair g u v)
  obtain ⟨r,hr⟩ := M.relate P Q (push M.empty (push M.one (push f (M.env g))))
    (fun s => (∃ u v, s 0 = M.ordered (s 2) u ∧ s 1 = M.ordered (s 2) v ∧ M.atPair (s 4) u v) ∨
      ∃ u v, s 0 = M.ordered (s 3) u ∧ s 1 = M.ordered (s 3) v ∧ M.atPair (s 5) u v)
    (by sets16410)
  change M.Rel P Q r pairPred at hr
  refine disjoint_codes hr (fun x hx => ?_) ?_
  · rcases (p x).mp hx with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
    · exact ⟨_,(q _).mpr (.inl ⟨_,(fm.2 _ hu).1,rfl⟩),.inl ⟨u,_,rfl,rfl,(fm.2 _ hu).2⟩⟩
    · exact ⟨_,(q _).mpr (.inr ⟨_,(gm.2 _ hu).1,rfl⟩),.inr ⟨u,_,rfl,rfl,(gm.2 _ hu).2⟩⟩
  · intro x y z _ _ _ px py
    rcases px with ⟨u,v,rfl,h,e⟩|⟨u,v,rfl,h,e⟩ <;>
      rcases py with ⟨u',v',rfl,h',e'⟩|⟨u',v',rfl,h',e'⟩
    · obtain ⟨_,rfl⟩ := ordered_inj (h.symm.trans h')
      rw [fi _ _ (pair_domain fm e).1 (pair_domain fm e').1 ((map_at fm e).trans (map_at fm e').symm)]
    · exact (M.succ_ne _ (ordered_inj (h.symm.trans h')).1.symm).elim
    · exact (M.succ_ne _ (ordered_inj (h.symm.trans h')).1).elim
    · obtain ⟨_,rfl⟩ := ordered_inj (h.symm.trans h')
      rw [gi _ _ (pair_domain gm e).1 (pair_domain gm e').1 ((map_at gm e).trans (map_at gm e').symm)]

theorem tagged_equinum {A B P C D Q : M.obj} (p : Tagged M A B P) (q : Tagged M C D Q)
    (a : M.Equinum A C) (b : M.Equinum B D) : M.Equinum P Q :=
  antisymm (tagged_atMost p q (small_of_equinum a) (small_of_equinum b))
    (tagged_atMost q p (sym_bound a) (sym_bound b))

theorem tagged_strict_left {A B P C D Q : M.obj} (p : Tagged M A B P) (q : Tagged M C D Q)
    (c : FiniteSet M C) (d : FiniteSet M D) (a : StrictCard M A C) (b : M.AtMost B D) :
    StrictCard M P Q := by
  obtain ⟨C',y,sub,yC,ny,emb⟩ := strict_card_has_omission a
  obtain ⟨Q',_,q'⟩ := finite_tagged_sum (finite_sub sub c) d
  obtain ⟨QQ,fQQ,hQQ⟩ := finite_tagged_sum c d
  have eq : QQ = Q := M.laws.ext _ _ fun z => (hQQ z).trans (q z).symm
  have subQ : M.sub Q' Q := by
    intro x hx
    rcases (q' x).mp hx with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩
    · exact (q _).mpr (.inl ⟨u,sub _ hu,rfl⟩)
    · exact (q _).mpr (.inr ⟨u,hu,rfl⟩)
  have no : ¬M.mem (M.ordered M.empty y) Q' := by
    intro h
    rcases (q' _).mp h with ⟨u,hu,e⟩|⟨u,hu,e⟩
    · exact ny ((ordered_inj e).2.symm ▸ hu)
    · exact M.succ_ne _ (ordered_inj e).1.symm
  exact strict_card_from_omission (eq ▸ fQQ) subQ ((q _).mpr (.inl ⟨y,yC,rfl⟩)) no
    (tagged_atMost p q' emb b)

end IU16410.SINMetric

#print axioms IU16410.SINMetric.strict_card_from_omission
#print axioms IU16410.SINMetric.product_strict_right
#print axioms IU16410.SINMetric.tagged_atMost
#print axioms IU16410.SINMetric.tagged_strict_left

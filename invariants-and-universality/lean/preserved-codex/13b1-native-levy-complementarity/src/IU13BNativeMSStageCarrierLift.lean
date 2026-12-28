import IU13BNativeMSBankReadback

namespace IU13B1.NativeProjection
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.InternalTree.Loom
open IU13B1.Large
variable {M E : ZFCModel.{0}}

theorem finitely_indexed_map_old (e : Inclusion M E) {A k i f : M.obj} {g : E.obj}
    (iw : M.mem i M.omega) (fm : M.Map f A i) (fi : M.InjOn f A)
    (gm : E.Map g (e.j A) (e.j k)) :
    ∃ g₀, M.Map g₀ A k ∧ e.j g₀ = g := by
  have fme := map_image e fm
  have fie : E.InjOn (e.j f) (e.j A) := by
    intro a b aa ba v
    obtain ⟨a,aa',rfl⟩ := (e.members _ _).mp aa
    obtain ⟨b,ba',rfl⟩ := (e.members _ _).mp ba
    rw [app_image e fm aa',app_image e fm ba'] at v
    exact congrArg e.j (fi _ _ aa' ba' (e.inj _ _ v))
  obtain ⟨R,r⟩ := E.relate g (e.j A) (E.env (e.j k))
    (fun s => ∃ u, E.mem u (s 2) ∧ s 0 = E.ordered (s 1) u) (by sets16410)
  change E.Rel g (e.j A) R (fun p x => ∃ u, E.mem u (e.j k) ∧ p = E.ordered x u) at r
  have small : E.AtMost g (e.j A) := by
    apply disjoint_codes r
    · intro p hp
      obtain ⟨x,xa,rfl⟩ := gm.1 _ hp
      exact ⟨x,xa,_,(gm.2 _ xa).1,rfl⟩
    · rintro t p a ta pa aa ⟨u,_,rfl⟩ ⟨v,_,rfl⟩
      rw [←map_at gm ta,←map_at gm pa]
  have fin : FiniteSet E g := finite_of_le (IU16410.ZFCModel.trans small ⟨_,fme,fie⟩)
    (e.natural ▸ (e.mem _ _).mpr iw)
  obtain ⟨P,p⟩ := M.cartesian A k
  have pe := inclusion_product e p
  have gsub : E.sub g (e.j P) := by
    intro a h
    obtain ⟨x,xa,rfl⟩ := gm.1 _ h
    exact (pe _).mpr ⟨x,_,xa,(gm.2 _ xa).1,rfl⟩
  obtain ⟨g₀,_,_,rfl⟩ := inclusion_finite_old e gsub fin
  exact ⟨g₀,inclusion_map_back e gm,rfl⟩

theorem exact_sorted_stage_carrier_and_graph_lift (e : Inclusion M E)
    {κ J i A B X Y p ν : M.obj} (iw : M.mem i M.omega)
    (s : SortedLabelStage M κ J i A B X Y p ν) :
    (∀ t, E.mem t (e.j X) ↔ E.Map t (e.j i) (e.j κ)) ∧
    (∀ a, E.mem a (e.j Y) ↔ E.Map a (e.j A) (e.j κ)) ∧
    E.Map (e.j p) (e.j X) (e.j Y) ∧
    ∃ f, E.Map f (e.j A) (e.j i) ∧ E.InjOn f (e.j A) ∧ E.Onto f (e.j A) (e.j i) ∧
      (∀ a b, E.mem a (e.j A) → E.mem b (e.j A) →
        (E.mem (E.app f a) (E.app f b) ↔ E.atPair (e.j B) a b)) ∧
      ∀ t, E.mem t (e.j X) → WordReindex E (e.j A) f t (E.app (e.j p) t) := by
  obtain ⟨f,fm,fi,fo,order,decode⟩ := s.sort
  have fme := map_image e fm
  have fie : E.InjOn (e.j f) (e.j A) := by
    intro a b aa ba p
    obtain ⟨a,ao,rfl⟩ := (e.members _ _).mp aa
    obtain ⟨b,bo,rfl⟩ := (e.members _ _).mp ba
    rw [app_image e fm ao,app_image e fm bo] at p
    exact congrArg e.j (fi _ _ ao bo (e.inj _ _ p))
  have foe : E.Onto (e.j f) (e.j A) (e.j i) := by
    intro t ti
    obtain ⟨t,tw,rfl⟩ := (e.members _ _).mp ti
    obtain ⟨a,aa,e'⟩ := fo _ tw
    exact ⟨_,(e.mem _ _).mpr aa,(app_image e fm aa).trans (congrArg e.j e')⟩
  refine ⟨?_,?_,map_image e s.labelMap,_,fme,fie,foe,?_,?_⟩
  · exact fun t => ⟨fun h => by
      obtain ⟨w,wx,rfl⟩ := (e.members _ _).mp h
      exact map_image e ((s.words _).mp wx),fun h => by
      obtain ⟨w,wm,rfl⟩ := inclusion_finite_map_old e iw h
      exact (e.mem _ _).mpr ((s.words _).mpr wm)⟩
  · exact fun t => ⟨fun h => by
      obtain ⟨a,ay,rfl⟩ := (e.members _ _).mp h
      exact map_image e ((s.labels _).mp ay),fun h => by
      obtain ⟨a,am,rfl⟩ := finitely_indexed_map_old e iw fm fi h
      exact (e.mem _ _).mpr ((s.labels _).mpr am)⟩
  · intro a b aa ba
    obtain ⟨a,ao,rfl⟩ := (e.members _ _).mp aa
    obtain ⟨b,bo,rfl⟩ := (e.members _ _).mp ba
    rw [app_image e fm ao,app_image e fm bo]
    exact (e.mem _ _).trans ((order _ _ ao bo).trans (e.graph _ _ _).symm)
  · intro t tx a aa
    obtain ⟨t,tOld,rfl⟩ := (e.members _ _).mp tx
    obtain ⟨a,ao,rfl⟩ := (e.members _ _).mp aa
    have tm := (s.words _).mp tOld
    have pm := (s.labels _).mp (s.labelMap.2 _ tOld).1
    rw [app_image e fm ao,app_image e tm (fm.2 _ ao).1,app_image e s.labelMap tOld,app_image e pm ao,
      decode _ tOld _ ao]

end IU13B1.NativeProjection

import IU13BNativeMSLabelRestrict

namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2
open IU13B2.Dyadic.InternalTree.Loom
variable {M : ZFCModel.{0}}

theorem internal_map_compose {A B C f g : M.obj} (fm : M.Map f A B) (gm : M.Map g B C) :
    ∃ H, M.Map H A C ∧ ∀ a, M.mem a A → M.app H a = M.app g (M.app f a) := by
  obtain ⟨H,r⟩ := M.relate A C (push f (M.env g))
    (fun s => ∃ b, M.atPair (s 2) (s 0) b ∧ M.atPair (s 3) b (s 1)) (by sets16410)
  change M.Rel A C H (fun a c => ∃ b, M.atPair f a b ∧ M.atPair g b c) at r
  obtain ⟨hm,h⟩ := r.map (by
    intro a ha
    have p := fm.2 _ ha
    have q := gm.2 _ p.1
    refine ⟨_,q.1,⟨_,p.2,q.2⟩,?_⟩
    rintro c _ ⟨b,fb,gc⟩
    rw [←map_at fm fb] at gc
    exact (map_at gm gc).symm)
  refine ⟨H,hm,fun a ha => ?_⟩
  obtain ⟨b,fb,gc⟩ := h _ ha
  rw [←map_at fm fb] at gc
  exact (map_at gm gc).symm

theorem rank_in_positive_set {k U H Q R g : M.obj}
    (hU : Ultra M k U) (hk : M.Ordinal k) (hH : M.mem H U) (gm : M.Map g Q k)
    (edge : ∀ a b, M.mem a Q → M.mem b Q → M.atPair R a b →
      M.mem (M.app g a) (M.app g b)) :
    ∃ G, M.Map G Q H ∧ ∀ a b, M.mem a Q → M.mem b Q → M.atPair R a b →
      M.mem (M.app G a) (M.app G b) := by
  obtain ⟨h,hm,hi⟩ := positive_set_order_embed hU hk hH
  obtain ⟨G,gm',gr⟩ := internal_map_compose gm hm
  exact ⟨G,gm',fun a b aq bq ab => by
    rw [gr _ aq,gr _ bq]
    exact hi _ _ (gm.2 _ aq).1 (gm.2 _ bq).1 (edge _ _ aq bq ab)⟩

theorem sorted_word_from_rank {k H Q R Q' R' g i f : M.obj}
    (gm : M.Map g Q H) (Hk : M.sub H k)
    (rank : ∀ a b, M.mem a Q → M.mem b Q → M.atPair R a b →
      M.mem (M.app g a) (M.app g b))
    (io : M.isTrans i) (sub : M.sub Q' Q) (fm : M.Map f Q' i) (fi : M.InjOn f Q') (fo : M.Onto f Q' i)
    (ord : ∀ a b, M.mem a Q' → M.mem b Q' →
      (M.mem (M.app f a) (M.app f b) ↔ M.atPair R' a b))
    (er : ∀ a b, M.mem a Q' → M.mem b Q' → M.atPair R' a b → M.atPair R a b) :
    ∃ t, M.Map t i k ∧ IncreasingWord M i t ∧ WordConcentrated M i H t ∧
      ∀ a, M.mem a Q' → M.app t (M.app f a) = M.app g a := by
  obtain ⟨e,em,_,_,inv⟩ := inverse fm fi fo
  obtain ⟨G,pG⟩ := M.relate Q' H (M.env g) (fun q => M.atPair (q 2) (q 0) (q 1)) (by sets16410)
  change M.Rel Q' H G (M.atPair g) at pG
  obtain ⟨mG,read⟩ := pG.map (by
    intro a aq
    have v := gm.2 _ (sub _ aq)
    exact ⟨_,v.1,v.2,fun _ _ e => (map_at gm e).symm⟩)
  obtain ⟨t,tm,read'⟩ := internal_map_compose em mG
  have value a (aq : M.mem a Q') : M.app t (M.app f a) = M.app g a := by
    rw [read' _ (fm.2 _ aq).1,inv _ aq]
    exact (map_at gm (read _ aq)).symm
  refine ⟨t,⟨tm.1,fun x hx => ⟨Hk _ (tm.2 _ hx).1,(tm.2 _ hx).2⟩⟩,
    ?_,fun x hx => (tm.2 _ hx).1,value⟩
  intro a b bi ab
  have ai : M.mem a i := io _ bi _ ab
  obtain ⟨x,xQ,rfl⟩ := fo _ ai
  obtain ⟨y,yQ,rfl⟩ := fo _ bi
  rw [value _ xQ,value _ yQ]
  exact rank _ _ (sub _ xQ) (sub _ yQ) (er _ _ xQ yQ ((ord _ _ xQ yQ).mp ab))

end IU13B1.Large

import InternalPerm16412

/-! Free actions of internal subgroups on K. No external permutation
or external subset is used as a witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1400000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {G P : GroupCode M} {A r f D : M.obj}

structure Action (G P : GroupCode M) (A r : M.obj) : Prop where
  sub : G.subgroup A
  graph : M.Map r A P.carrier
  unit : M.app r G.id = P.id
  mul : ∀ x y, M.mem x A → M.mem y A →
    M.app r (G.prod x y) = P.prod (M.app r x) (M.app r y)
  free : ∀ x y z, M.mem x A → M.mem y A → M.mem z M.K →
    M.app (M.app r x) z = M.app (M.app r y) z → x = y

theorem Action.inj (h : Action G P A r) : M.InjOn r A :=
  fun _ _ hx hy e => h.free _ _ _ hx hy (omega_lt_K M) (congrArg (fun g => M.app g M.omega) e)

theorem Action.perm (h : Action G P A r) (s : Symmetric P) {x} (hx : M.mem x A) :
    Bij M (M.app r x) M.K M.K := (s.perms _).mp (h.graph.2 _ hx).1

theorem Action.eval (h : Action G P A r) (s : Symmetric P)
    {x y z} (hx : M.mem x A) (hy : M.mem y A) (hz : M.mem z M.K) :
    M.app (M.app r (G.prod x y)) z = M.app (M.app r x) (M.app (M.app r y) z) := by
  rw [h.mul _ _ hx hy,s.comp _ _ _ (h.graph.2 _ hx).1 (h.graph.2 _ hy).1 hz]

theorem Action.undo (h : Action G P A r) (s : Symmetric P)
    {x z} (hx : M.mem x A) (hz : M.mem z M.K) :
    M.app (M.app r (G.inverse x)) (M.app (M.app r x) z) = z := by
  have e : G.prod (G.inverse x) x = G.id := (G.inv_law x (h.sub.1 _ hx)).1
  rw [← h.eval s (h.sub.2.2.1 _ hx) hx hz,e,h.unit,s.unit _ hz]

theorem cancel_right (G : GroupCode M) {a b x} (ha : M.mem a G.carrier)
    (hb : M.mem b G.carrier) (hx : M.mem x G.carrier) (h : G.prod a x = G.prod b x) :
    a = b := by
  have e := congrArg (fun t => G.prod t (G.inverse x)) h
  dsimp only [GroupCode.prod,GroupCode.inverse] at e
  rw [G.assoc _ _ _ ha hx (G.unary.2 _ hx).1,G.assoc _ _ _ hb hx (G.unary.2 _ hx).1,
    (G.inv_law _ hx).2,(G.unit_law _ ha).2,(G.unit_law _ hb).2] at e
  exact e

theorem cancel_left (G : GroupCode M) {a b x} (ha : M.mem a G.carrier)
    (hb : M.mem b G.carrier) (hx : M.mem x G.carrier) (h : G.prod x a = G.prod x b) :
    a = b := by
  have e := congrArg (fun t => G.prod (G.inverse x) t) h
  dsimp only [GroupCode.prod,GroupCode.inverse] at e
  rw [← G.assoc _ _ _ (G.unary.2 _ hx).1 hx ha,← G.assoc _ _ _ (G.unary.2 _ hx).1 hx hb,
    (G.inv_law _ hx).1,(G.unit_law _ ha).1,(G.unit_law _ hb).1] at e
  exact e

theorem copies (ha : G.subgroup A) (hc : M.AtMost A M.omega) (hd : M.Product A M.K D) :
    M.Equinum D M.K := by
  have h := M.laws.K_spec.1
  apply antisymm (M := M) (prod_le (M := M) h hd
    (trans (M := M) hc (sub_bound (M := M) (omega_sub h))) (M.refl_bound _))
  obtain ⟨r,hr⟩ := M.relate M.K D (M.env G.id)
    (fun s => s 1 = M.ordered (s 2) (s 0)) (by sets16410)
  exact disjoint_codes hr (fun _ hx => ⟨_,(hd _).mpr ⟨_,_,ha.2.1,hx,rfl⟩,rfl⟩)
    (fun _ _ _ _ _ _ h h' => (ordered_inj (M := M) (h.symm.trans h')).2)

structure Tiles (G P : GroupCode M) (A r T : M.obj) : Prop where
  inside : M.sub T M.K
  cover : ∀ z, M.mem z M.K →
    ∃ x t, M.mem x A ∧ M.mem t T ∧ M.app (M.app r x) t = z
  unique : ∀ x y t u, M.mem x A → M.mem y A → M.mem t T → M.mem u T →
    M.app (M.app r x) t = M.app (M.app r y) u → x = y ∧ t = u

theorem Action.tiles (h : Action G P A r) (s : Symmetric P) :
    ∃ T, Tiles G P A r T := by
  obtain ⟨p,hp⟩ := M.relate M.K M.K (M.env r)
    (fun v => ∃ x g, M.atPair (v 2) x g ∧ M.atPair g (v 0) (v 1)) (by sets16410)
  have iffAct (a b) (ha : M.mem a M.K) (hb : M.mem b M.K) :
      M.atPair p a b ↔ ∃ x, M.mem x A ∧ M.app (M.app r x) a = b := by
    rw [hp.2 _ _ ha hb]
    constructor
    · rintro ⟨x,g,hg,e⟩
      have hx := (pair_domain h.graph hg).1
      have eq : M.app r x = g := map_at h.graph hg
      subst g
      exact ⟨x,hx,map_at (h.perm s hx).map e⟩
    · rintro ⟨x,hx,rfl⟩
      exact ⟨_,_,(h.graph.2 _ hx).2,(h.perm s hx).entry ha⟩
  obtain ⟨T,sub,ind,cov⟩ := M.independent M.K p
    (fun a ha => (iffAct _ _ ha ha).mpr ⟨_,h.sub.2.1,by rw [h.unit,s.unit _ ha]⟩)
    (by
      intro a b ha hb e
      obtain ⟨x,hx,rfl⟩ := (iffAct _ _ ha hb).mp e
      exact (iffAct _ _ hb ha).mpr ⟨_,h.sub.2.2.1 _ hx,h.undo s hx ha⟩)
  refine ⟨T,sub,?_,?_⟩
  · intro z hz
    obtain ⟨t,ht,e⟩ := cov _ hz
    obtain ⟨x,hx,eq⟩ := (iffAct _ _ (sub _ ht) hz).mp e
    exact ⟨x,t,hx,ht,eq⟩
  · intro x y t u hx hy ht hu e
    have he : t = u := by
      apply ind _ _ ht hu
      apply (iffAct _ _ (sub _ ht) (sub _ hu)).mpr
      refine ⟨_,h.sub.2.2.2 _ _ (h.sub.2.2.1 _ hy) hx,?_⟩
      rw [h.eval s (h.sub.2.2.1 _ hy) hx (sub _ ht),e,h.undo s hy (sub _ hu)]
    subst u
    exact ⟨h.free _ _ _ hx hy (sub _ ht) e,rfl⟩

end IU16410.Spectrum

import AlignActions16412

/-! Extend a fixed action by conjugating a regular action on a larger subgroup. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
universe u
namespace IU16410.Spectrum
open ZFCModel
variable {M : ZFCModel.{u}} {G P : GroupCode M} {A B r q C D : M.obj}

theorem map_sub (hf : M.Map r A C) (hg : M.Map q B D) (le : M.sub A B)
    (eq : ∀ x, M.mem x A → M.app r x = M.app q x) : M.sub r q := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := hf.1 _ hp
  rw [eq _ hx]
  exact (hg.2 _ (le _ hx)).2

theorem Action.extend (h : Action G P A r) (s : Symmetric P)
    (hb : G.subgroup B) (hc : M.AtMost B M.omega) (le : M.sub A B) :
    ∃ q, Action G P B q ∧ M.sub r q := by
  obtain ⟨b,v⟩ := regular_action s hb hc
  obtain ⟨a,w,e⟩ := v.restrict h.sub le
  obtain ⟨j,hj,eq⟩ := w.align s h (subsmall (M := M) le hc)
  have u := (s.perms _).mp hj
  have hi : M.mem (P.inverse j) P.carrier := (P.unary.2 _ hj).1
  obtain ⟨t,ht⟩ := M.relate B P.carrier (push b (push P.mul (push j (M.env (P.inverse j)))))
    (fun p => ∃ x y, M.atPair (p 2) (p 0) x ∧ MulAt M (p 3) (p 4) x y ∧
      MulAt M (p 3) y (p 5) (p 1)) (by unfold MulAt; sets16410)
  obtain ⟨q,hq,g⟩ := select ht fun _ hx =>
    ⟨_,prod_mem P (prod_mem P hj (v.graph.2 _ hx).1) hi,_,_,(v.graph.2 _ hx).2,
      prod_graph P hj (v.graph.2 _ hx).1,prod_graph P (prod_mem P hj (v.graph.2 _ hx).1) hi⟩
  have ev (x z) (hx : M.mem x B) (hz : M.mem z M.K) :
      M.app (M.app q x) (M.app j z) = M.app j (M.app (M.app b x) z) := by
    obtain ⟨c,d,ec,ed,ef⟩ := g _ hx
    have ex : M.app b x = c := map_at v.graph ec
    subst c
    have ex' : P.prod j (M.app b x) = d := prod_unique P ed
    subst d
    have e' : P.prod (P.inverse j) j = P.id := (P.inv_law _ hj).1
    change MulAt M P.mul (P.prod j (M.app b x)) (P.inverse j) (M.app q x) at ef
    rw [← prod_unique P ef,s.comp _ _ _ (prod_mem P hj (v.graph.2 _ hx).1) hi (u.mem hz),
      ← s.comp _ _ _ hi hj hz,e',s.unit _ hz,s.comp _ _ _ hj (v.graph.2 _ hx).1 hz]
  have ext {f g} (hf : M.mem f P.carrier) (hg : M.mem g P.carrier)
      (k : ∀ z, M.mem z M.K → M.app f (M.app j z) = M.app g (M.app j z)) : f = g := by
    apply M.map_ext ((s.perms _).mp hf).map ((s.perms _).mp hg).map
    intro z hz
    obtain ⟨t',ht',rfl⟩ := u.onto _ hz
    exact k _ ht'
  refine ⟨q,⟨hb,hq,?_,?_,?_⟩,map_sub h.graph hq le ?_⟩
  · apply ext (hq.2 _ hb.2.1).1 P.unit_mem
    intro z hz
    rw [ev _ _ hb.2.1 hz,v.unit,s.unit _ hz,s.unit _ (u.mem hz)]
  · intro x y hx hy
    apply ext (hq.2 _ (hb.2.2.2 _ _ hx hy)).1 (prod_mem P (hq.2 _ hx).1 (hq.2 _ hy).1)
    intro z hz
    rw [ev _ _ (hb.2.2.2 _ _ hx hy) hz,v.eval s hx hy hz,
      s.comp _ _ _ (hq.2 _ hx).1 (hq.2 _ hy).1 (u.mem hz),ev _ _ hy hz,
      ev _ _ hx ((v.perm s hy).mem hz)]
  · intro x y z hx hy hz he
    obtain ⟨t',ht',rfl⟩ := u.onto _ hz
    rw [ev _ _ hx ht',ev _ _ hy ht'] at he
    exact v.free _ _ _ hx hy ht' (u.inj _ _ ((v.perm s hx).mem ht') ((v.perm s hy).mem ht') he)
  · intro x hx
    apply ext (h.graph.2 _ hx).1 (hq.2 _ (le _ hx)).1
    intro z hz
    rw [ev _ _ (le _ hx) hz,← eq _ _ hx hz,e _ hx]

end IU16410.Spectrum

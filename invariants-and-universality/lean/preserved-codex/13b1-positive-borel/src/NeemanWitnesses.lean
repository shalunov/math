import NeemanMarkedRows
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {P A e D ρ φ B σ j α H n U V τ k : M.obj}

theorem marked_row {W s : M.obj} (m : M.Map k A W) (sub : M.sub τ k) (markeq : M.app k ρ = φ)
    (u : codes M n A U) (v : codes M n W V) (su : M.mem s U) :
    ∃ t, M.mem t V ∧ ComposedGraph M s k t ∧ Marked M τ ρ φ s t := by
  have sm := (u s).mp su
  obtain ⟨_,prod⟩ := M.cartesian n W
  obtain ⟨t,tm,_,r⟩ := internal_compose_graph sm m prod
  refine ⟨t,(v _).mpr tm,r,?_⟩
  intro i x y p q
  obtain ⟨a,ia,ay⟩ := (r _ _).mp q
  have ax := (map_at sm ia).symm.trans (map_at sm p)
  subst a
  exact ⟨fun eq => (map_at m ay).symm.trans ((congrArg (M.app k) eq).trans markeq),
    fun z xz => (map_at m ay).symm.trans (map_at m (sub _ xz))⟩

/-- Every individual outer row is genuinely internal, even for an
internal nonstandard arity. Selection over all rows at one arity is
bounded, with the same marked graph and the same distinguished pair.
No coherence between different arities or internal copy map is inferred. -/
theorem Selected.local_witnesses (h : Selected M P A e D ρ φ B σ j α H) (ra : M.mem ρ A) :
    ∃ τ k, M.mem τ P ∧ M.Map τ D B ∧ M.sub τ σ ∧
      Elementary M A (M.app j A) k ∧ M.sub τ k ∧ M.app k ρ = φ ∧
      (∀ x, M.mem x A → M.app k x = M.app j x) ∧
      ∀ n, M.mem n M.omega → ∀ U V, codes M n A U → codes M n (M.app j A) V →
        M.mem U P ∧ M.mem V P ∧
        (∀ s, M.mem s U → ∃ t, M.mem t V ∧ M.mem t P ∧
          ComposedGraph M s k t ∧ Marked M τ ρ φ s t) ∧
        (∀ u, M.mem u P → ∀ w : Test M, AdmittedTest M w →
          (∀ s t, M.mem s U → M.mem t V → ComposedGraph M s k t → w P (mark M τ ρ φ u) s t) →
          ∃ f, M.mem f P ∧ M.Map f U V ∧ ∀ s, M.mem s U →
            Marked M τ ρ φ s (M.app f s) ∧ w P (mark M τ ρ φ u) s (M.app f s)) := by
  obtain ⟨τ,k,a,_,m,p,el,sub,eq,g,_⟩ := h.anchor
  have rp := h.stage.trans _ h.inside _ ra
  have fp := h.stage.trans _ h.strict _ (el.1.2 _ ra).1
  rw [eq] at fp
  refine ⟨_,_,a,m,p,el,sub,eq,g,?_⟩
  intro n nw U V x y
  have up := h.stage.codes_mem nw h.inside x
  have vp := h.stage.codes_mem nw h.strict y
  refine ⟨up,vp,?_,?_⟩
  · intro s su
    obtain ⟨t,tv,r⟩ := marked_row el.1 sub eq x y su
    exact ⟨_,tv,h.stage.trans _ vp _ tv,r⟩
  intro u pu w hw ok
  apply select_marked h.stage.toFragment a rp fp pu up vp hw
  intro s su
  obtain ⟨t,tv,c,d⟩ := marked_row el.1 sub eq x y su
  exact ⟨_,tv,d,ok s t su tv c⟩

end IU13B1.Neeman

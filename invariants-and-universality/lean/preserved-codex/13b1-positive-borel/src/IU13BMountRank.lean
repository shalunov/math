import IU13BMountHull
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb
namespace IU13B1.Neeman
variable {M : ZFCModel.{0}} {P D H K X B φ σ j Λ F A κ θ : M.obj}

theorem regular_lists (cf : M.Cofinality θ θ) (w : M.mem M.omega θ)
    (h : levels M θ H) : HasLists M (M.app H θ) (M.app H θ) := by
  intro f m
  obtain ⟨R,r⟩ := M.relate M.omega θ (push H (M.env f))
    (fun u => ∃ x A, M.atPair (u 3) (u 0) x ∧ M.atPair (u 2) (u 1) A ∧ M.mem x A)
    (by sets16410)
  change M.Rel M.omega θ R (fun i b => ∃ x A, M.atPair f i x ∧ M.atPair H b A ∧ M.mem x A) at r
  obtain ⟨s,ms,g⟩ := select r (by
    intro i iw
    obtain ⟨b,hb,l⟩ := (h.2 _ (at_top _ _) _).mp (m.2 _ iw).1
    have k := regular_limit cf w _ hb
    exact ⟨_,k,_,_,(m.2 _ iw).2,(h.1.choose_spec.2 _ (below_top k)).2,
      (h.2 _ (below_top k) _).mpr ⟨b,at_top M b,l⟩⟩)
  have b : ∃ a, M.mem a θ ∧ ∀ i, M.mem i M.omega → M.mem (M.app s i) a := by
    by_contra bad
    apply cf.2.2 _ w
    refine ⟨s,ms,fun x hx => ?_⟩
    by_contra no
    refine bad ⟨x,hx,fun i iw => ?_⟩
    rcases cf.1.1.2.2 x _ hx (ms.2 _ iw).1 with q|q|q
    · exact (no ⟨i,iw,.inl q⟩).elim
    · exact (no ⟨i,iw,.inr q⟩).elim
    exact q
  obtain ⟨a,ha,v⟩ := b
  have m' : M.Map f M.omega (M.app H a) := by
    refine ⟨m.1,fun i iw => ⟨?_,(m.2 _ iw).2⟩⟩
    obtain ⟨x,A,y,u,t⟩ := g i iw
    rw [←map_at m y,←map_at h.1.choose_spec u] at t
    exact h.mono cf.1.1 (below_top ha) (v i iw) _ t
  exact initial_lists cf w h ((h.2 _ (at_top _ _) _).mpr ⟨a,ha,fun _ x => x⟩) f m'

theorem RegularCut.lists (r : RegularCut M P φ H B) (w : M.mem M.omega φ)
    (h : Fragment M P) (c : HasLists M P P) : HasLists M B B := by
  intro f m
  obtain ⟨e,ep,v,o⟩ := h.identity h.nat
  exact r.graph h (r.ordinals _ w) ep v o (all_lists_below c (h.trans _ r.inner) _ m) m

theorem RegularCut.hull_lists (r : RegularCut M P φ H B) (w : M.mem M.omega φ)
    (h : Fragment M P) (c : HasLists M P P) (sh : Shell M B D K A)
    (e : Elementary M X B j) (ran : RangeOf M j X A) (tx : M.isTrans X)
    (loc : Local M B) (b : Bounds M B)
    {U : M.obj} (ut : M.isTrans U) (uw : M.mem M.omega U)
    (s : SourceClosed M U) (ud : M.sub U D) :
    Stage M X ∧ Bounds M X ∧ HasLists M X X ∧ ∀ i, M.mem i U → M.app j i = i :=
  sh.collapse_stock (r.lists w h c) e ran tx loc b ut uw s ud

end IU13B1.Neeman

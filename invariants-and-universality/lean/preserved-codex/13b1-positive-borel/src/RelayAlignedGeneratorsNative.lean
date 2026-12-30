import RelayAlignedPrincipalNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

/-- Where predecessor functions represent all classes, the preimages
of the support tuples under the principal evaluation form a basis.
Their existence comes from the graphs of the identity functions. -/
theorem actual_aligned_generators
    {δ W H κ ℓ θ A R Y j I O N D P F L J Q S T C B f : M.obj}
    (w : NominalIssuer M δ W H κ ℓ θ A R Y j)
    (o : SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f)
    (ta : M.isTrans A) (sub : ∀ s, M.mem s I → M.sub (M.app D s) A)
    (rep : ∀ s, M.mem s I → ∀ u, M.mem u (M.app L s) →
      ∃ g, M.mem g A ∧ M.mem g (M.app S s) ∧ M.app (M.app Q s) g = u) :
    ∃ G k, Elementary M T (M.app j A) k ∧
      (∀ t, M.mem t G ↔ M.mem t T ∧ M.mem (M.app k t) I) ∧
      M.Onto k G I ∧ NominalSpan M A T f G := by
  obtain ⟨k,ke,input,ev⟩ := actual_aligned_principal w o
  have inc : M.sub (M.app W δ) (M.app R θ) := by
    rw [← w.r.agree w.v w.θo (below_top w.δθ) (at_top _ _)]
    exact w.r.mono w.θo (at_top _ _) w.δθ
  have tr := w.r.trans w.θo (at_top _ _)
  have tq := w.el.map_trans w.ty (inc _ w.ax) ta
  have d := o.seeds.coordinates
  have dx s (si : M.mem s I) := inc _ (d.domains.2 _ si).1
  obtain ⟨G,gg⟩ := M.cut T (push I (M.env k))
    (fun z => ∃ s, M.mem s (z 1) ∧ M.atPair (z 2) (z 0) s) (by sets16410)
  change ∀ t, M.mem t G ↔ M.mem t T ∧ ∃ s, M.mem s I ∧ M.atPair k t s at gg
  have code t : M.mem t G ↔ M.mem t T ∧ M.mem (M.app k t) I := by
    rw [gg]
    exact and_congr_right fun tt => ⟨fun ⟨_,si,ts⟩ => (map_at ke.1 ts).symm ▸ si,
      fun si => ⟨_,si,(ke.1.2 _ tt).2⟩⟩
  have onto : M.Onto k G I := by
    intro s si
    obtain ⟨R₀,rr⟩ := M.relate (M.app D s) A (M.env M.empty)
      (fun v => v 0 = v 1) (by sets16410)
    change M.Rel (M.app D s) A R₀ (fun x y => x = y) at rr
    obtain ⟨g,gm,id⟩ := select rr (fun _ xd => ⟨_,sub _ si _ xd,rfl⟩)
    have adm : Adm M (fun X v => ∀ x, M.mem x X → M.mem x (v 0) →
        graphIn M X (v 1) x x) :=
      ((Emb.member M 3 0).imp (graphIn_adm M 1 3 3 (by decide) (by decide) (by decide))).all 3
    have gx := inc _ (rank_map_mem w.h w.v (d.domains.2 _ si).1 w.ax gm)
    have move := (w.el.transfer3 adm (dx _ si) gx gx).mp (by
      intro x xx xd
      apply (graphIn_iff tr gx xx xx).mpr
      exact Eq.mp (congrArg (M.atPair g x) (id _ xd).symm) (gm.2 _ xd).2)
    have sd := (o.sections _ si).1
    have sy := w.ty _ (w.el.1.2 _ (dx _ si)).1 _ sd
    have jm := elementary_literal_map_image w.el tr w.ty (dx _ si) (inc _ w.ax) gx gm
    have eq := map_at jm ((graphIn_iff w.ty (w.el.1.2 _ gx).1 sy sy).mp (move _ sy sd))
    have row := (o.diagrams.rows _ si).2
    have gs := (row.stock _).mpr gm
    have tt := ((o.mount.stage _ si).1.map.2 _ (row.map.2 _ gs).1).1
    have hit := (ev _ si _ gs).trans eq
    exact ⟨_,(code _).mpr ⟨tt,hit.symm ▸ si⟩,hit⟩
  refine ⟨G,k,ke,code,onto,?_⟩
  intro y yt
  obtain ⟨s,u,si,ul,rfl⟩ := o.mount.cover _ yt
  obtain ⟨g,ga,gs,rfl⟩ := rep _ si _ ul
  obtain ⟨t,tg,kt⟩ := onto _ si
  have tt := ((code _).mp tg).1
  have fg := (o.arrow.1.2 _ ga).1
  have gm := ((o.diagrams.rows _ si).2.stock _).mp gs
  have jm := elementary_literal_map_image w.el tr w.ty (dx _ si) (inc _ w.ax)
    (tr _ (inc _ w.ax) _ ga) gm
  refine .inr ⟨g,t,ga,tg,tt,?_,?_⟩
  · apply (graphIn_iff o.target fg tt yt).mp
    apply (ke.transfer3 (graphIn_adm M 0 1 2 (by decide) (by decide) (by decide)) fg tt yt).mpr
    apply (graphIn_iff tq (ke.1.2 _ fg).1 (ke.1.2 _ tt).1 (ke.1.2 _ yt).1).mpr
    rw [input _ ga,kt,ev _ si _ gs]
    exact (jm.2 _ (o.sections _ si).1).2
  · intro b tb
    have bt := Emb.edge_mem o.target fg tb
    have hit := elementary_atPair_image ke o.target tq fg tt bt tb
    rw [input _ ga,kt] at hit
    exact ke.2.1 _ _ bt yt ((map_at jm hit).symm.trans (ev _ si _ gs).symm)

end IU13B2.Dyadic.InternalTree.Loom.RankSets

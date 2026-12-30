import RelayAlignedGapNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

/-- The test concerns just the prescribed root and support generators
along the ancestors of i. It imposes no condition at discarded nodes. -/
def NominalHistory (e : Inclusion V M) (L O J I i : V.obj) (π c p : M.obj) :=
  (∀ g x, StageArrow V J V.empty i g → V.mem x (V.app L V.empty) →
    M.atPair π (e.j x) (M.app p (e.j (V.app g x)))) ∧
  ∀ v, V.mem v I → v ≠ V.empty → TreeStep V O v i →
    ∃ u ρ G, V.mem u I ∧ V.atPair O u v ∧ StageArrow V J u v ρ ∧
      NominalSpan V (V.app L u) (V.app L v) ρ G ∧
      ∀ g t, StageArrow V J v i g → V.mem t G → V.mem t (V.app L v) →
        M.app c (e.j (V.app g t)) = M.app p (e.j (V.app g t))

/-- Agreement on the root and generators propagates across an arbitrary
internal history by Foundation on the included indices. -/
theorem actual_aligned_history {L O J F U I i : V.obj} {X Y p π Q c : M.obj}
    (e : Inclusion V M) (orig : OriginalTreeDiagram V L O J F)
    (forward : ∀ a b, V.atPair O a b → V.mem a b)
    (trans : ∀ a b d, V.atPair O a b → V.atPair O b d → V.atPair O a d)
    (lm : V.Map L V.omega U) (sub : V.sub I V.omega) (ii : V.mem i I)
    (root : M.Map π (e.j (V.app L V.empty)) Q)
    (pos : CopyPosition M (e.j L) (e.j O) (e.j J) π Q (e.j i) c)
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (aq : M.atPair p (e.j (V.app L i)) Q) (hist : NominalHistory e L O J I i π c p) :
    M.sub c p := by
  have iw := sub _ ii
  have ce := pos.2.2.1
  rw [lift_app e lm iw] at ce
  have ax := (pair_domain el.1 aq).1
  have ta := orig.ranks _ iw
  have trA := trans_image e ta
  have tq : M.isTrans Q := (map_at el.1 aq) ▸ el.map_trans ty ax trA
  obtain ⟨D,di,dd⟩ := actual_aligned_gaps e orig lm sub iw tx el.1 aq ce.1
  have ok v (vi : V.mem v I) : ¬M.mem (e.j v) D := by
    intro bad
    obtain ⟨a,ad,minimal⟩ := M.laws.foundation D (nonempty_set bad)
    obtain ⟨j,ji,rfl⟩ := (e.members _ _).mp (di _ ad)
    obtain ⟨g,x,st,gg,xj,ne⟩ := (dd _ ji).mp ad
    apply ne
    have jw := sub _ ji
    have ge := orig.admissible _ _ _ jw iw st gg
    by_cases j0 : j = V.empty
    · subst j
      have pr := hist.1 _ _ gg xj
      obtain ⟨u,rfl,ug⟩ := gg
      have arrow : StageArrow M (e.j J) M.empty (e.j i) (e.j g) :=
        ⟨_,by rw [e.ordered,e.zero],(e.graph _ _ _).mpr ug⟩
      have old := pos.2.2.2 _ _ arrow (by
        rw [← e.zero,lift_app e lm jw]
        exact (e.mem _ _).mpr xj)
      rw [lift_app e ge.1 xj] at old
      exact (map_at root old).symm.trans (map_at root pr)
    obtain ⟨u,ρ,G,ui,uj,ur,span,labels⟩ := hist.2 _ ji j0 st
    have uw := sub _ ui
    have step : TreeStep V O u i :=
      .inr (st.elim (fun eq => eq ▸ uj) (fun edge => trans _ _ _ uj edge))
    obtain ⟨m,mm⟩ := orig.arrow _ _ uw iw step
    have agree z (zu : V.mem z (V.app L u)) :
        M.app c (e.j (V.app g (V.app ρ z))) = M.app p (e.j (V.app g (V.app ρ z))) := by
      rw [← orig.cocycle _ _ _ _ _ _ uw jw iw (.inr uj) st ur gg mm _ zu]
      exact Classical.byContradiction fun diff => minimal _ ((e.mem _ _).mpr (forward _ _ uj))
        ((dd _ ui).mpr ⟨m,z,step,mm,zu,diff⟩)
    rcases span _ xj with ⟨z,zu,rfl⟩|⟨z,t,zu,tg,tj,hit,unique⟩
    · exact agree _ zu
    have rz := ((orig.admissible _ _ _ uw jw (.inr uj) ur).1.2 _ zu).1
    have jt := orig.ranks _ jw
    have image := elementary_atPair_image ge jt ta rz tj xj hit
    have unique' b (gb : V.atPair (V.app g (V.app ρ z)) (V.app g t) b) :=
      actual_aligned_unique_at ge jt ta rz tj xj unique _ (Emb.edge_mem ta (ge.1.2 _ rz).1 gb) gb
    have rz' := (e.mem _ _).mpr (ge.1.2 _ rz).1
    have t' := (e.mem _ _).mpr (ge.1.2 _ tj).1
    have x' := (e.mem _ _).mpr (ge.1.2 _ xj).1
    have ch := elementary_atPair_image ce trA tq rz' t' x' ((e.graph _ _ _).mpr image)
    rw [agree _ zu,labels _ _ gg tg tj] at ch
    refine actual_aligned_unique_at el tx ty (tx _ ax _ rz') (tx _ ax _ t') (tx _ ax _ x')
      ?_ _ (ty _ (pair_domain el.1 aq).2 _ (ce.1.2 _ x').1) ch
    intro b gb
    obtain ⟨s,d,eq,rfl,sd⟩ := actual_inclusion_graph_entry e gb
    obtain rfl := e.inj _ _ eq
    exact congrArg e.j (unique' _ sd)
  intro u uc
  obtain ⟨x,xa,rfl⟩ := ce.1.1 _ uc
  obtain ⟨x₀,xi,rfl⟩ := (e.members _ _).mp xa
  obtain ⟨g,gg⟩ := orig.arrow _ _ iw iw (.inl rfl)
  have ge := orig.admissible _ _ _ iw iw (.inl rfl) gg
  have eq := ge.2.1 _ _ xi (ge.1.2 _ xi).1
    (orig.cocycle _ _ _ _ _ _ iw iw iw (.inl rfl) (.inl rfl) gg gg gg _ xi)
  have val : M.app c (e.j x₀) = M.app p (e.j x₀) := by
    apply Classical.byContradiction
    intro diff
    exact ok _ ii ((dd _ ii).mpr ⟨g,x₀,.inl rfl,gg,xi,by rwa [← eq]⟩)
  rw [val]
  exact (el.1.2 _ (tx _ ax _ xa)).2

end IU13B2.Dyadic.InternalTree.Loom.RankSets

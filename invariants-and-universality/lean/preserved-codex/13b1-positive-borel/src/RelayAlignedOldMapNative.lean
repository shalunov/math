import RelayAlignedOldEqualNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B2.Dyadic.StemCode IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {V M : ZFCModel.{0}}

/-- Use the old class graph to form a new internal function. -/
theorem actual_aligned_old_map
    {δ W A D S L q F : V.obj} {X Y p z : M.obj}
    (e : Inclusion V M) (h : Inaccessible V δ) (v : levels V δ W)
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (inc : M.sub (e.j (V.app W δ)) X) (ax : V.mem A (V.app W δ))
    (dx : V.mem D (V.app W δ)) (row : ExactSeedQuotient V D F A S L q)
    (zd : M.mem z (M.app p (e.j D)))
    (sec : ∀ a, V.sub a D → (V.mem a F ↔ M.mem z (M.app p (e.j a)))) :
    ∃ k, M.Map k (e.j L) (M.app p (e.j A)) ∧ M.InjOn k (e.j L) ∧
      ∀ g, V.mem g S → M.app k (e.j (V.app q g)) = M.app (M.app p (e.j g)) z := by
  have low u (ur : V.mem u (V.app W δ)) := inc _ ((e.mem _ _).mpr ur)
  have fx f (fs : V.mem f S) := low _ (rank_map_mem h v dx ax ((row.stock _).mp fs))
  have move f (fs : V.mem f S) := elementary_literal_map_image el tx ty
    (low _ dx) (low _ ax) (fx _ fs) (lift_map e ((row.stock _).mp fs))
  have same f g (fs : V.mem f S) (gs : V.mem g S) :=
    actual_aligned_old_equal e h v el tx ty inc ax dx row zd sec fs gs
  obtain ⟨k,rel⟩ := M.relate (e.j L) (M.app p (e.j A)) (push (e.j q) (push p (M.env z)))
    (fun r => ∃ g b, M.atPair (r 2) g (r 0) ∧ M.atPair (r 3) g b ∧ M.atPair b (r 4) (r 1))
    (by sets16410)
  change M.Rel (e.j L) (M.app p (e.j A)) k
    (fun x y => ∃ g b, M.atPair (e.j q) g x ∧ M.atPair p g b ∧ M.atPair b z y) at rel
  obtain ⟨km,_⟩ := rel.map (by
    intro x xl
    obtain ⟨u,ul,rfl⟩ := (e.members _ _).mp xl
    obtain ⟨f,fs,rfl⟩ := row.onto _ ul
    have atz := (move _ fs).2 _ zd
    refine ⟨_,atz.1,⟨_,_,(e.graph _ _ _).mpr (row.map.2 _ fs).2,
      (el.1.2 _ (fx _ fs)).2,atz.2⟩,?_⟩
    rintro y _ ⟨g,b,qg,pg,by'⟩
    obtain ⟨g₀,x,rfl,ex,gx⟩ := actual_inclusion_graph_entry e qg
    obtain rfl := e.inj _ _ ex
    have gs := (pair_domain row.map gx).1
    rw [← map_at el.1 pg] at by'
    exact (map_at (move _ gs) by').symm.trans ((same _ _ gs fs).mp (map_at row.map gx)))
  have val f (fs : V.mem f S) : M.app k (e.j (V.app q f)) = M.app (M.app p (e.j f)) z :=
    map_at km ((rel.2 _ _ ((e.mem _ _).mpr (row.map.2 _ fs).1) ((move _ fs).2 _ zd).1).mpr
      ⟨_,_,(e.graph _ _ _).mpr (row.map.2 _ fs).2,(el.1.2 _ (fx _ fs)).2,((move _ fs).2 _ zd).2⟩)
  refine ⟨k,km,?_,val⟩
  intro x y xl yl xy
  obtain ⟨u,ul,rfl⟩ := (e.members _ _).mp xl
  obtain ⟨t,tl,rfl⟩ := (e.members _ _).mp yl
  obtain ⟨f,fs,rfl⟩ := row.onto _ ul
  obtain ⟨g,gs,rfl⟩ := row.onto _ tl
  rw [val _ fs,val _ gs] at xy
  exact congrArg e.j ((same _ _ fs gs).mpr xy)

end IU13B2.Dyadic.InternalTree.Loom.RankSets

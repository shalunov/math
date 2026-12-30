import RelayDirectedFullCopyFromLocalMapsNative
import RelayScalarCopyGraphNaturalityNative
import RelayScalarCopyStockNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 26000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Data at one support. The support issuer and predecessor can differ.
The two quotient maps are the actual charts used by the directed diagrams. -/
structure CopySeed (M : ZFCModel.{0}) (X p A D S T T' q q' : M.obj) : Prop where
  dom : M.mem D X
  stock : M.mem S X
  evidence : ∃ Y Y' a F, Elementary M Y Y' a ∧ M.isTrans Y ∧
    M.mem (M.power D) Y ∧ M.mem F Y ∧ (∀ R, M.sub R D → M.app p R = M.app a R) ∧
    ExactSeedQuotient M D F A S T q ∧
    ExactSeedQuotient M (M.app p D) (M.app a F) (M.app p A) (M.app p S) T' q' ∧
    SeedUltra M D F ∧ SeedUltra M (M.app p D) (M.app a F)

/-- Build the roster and all comparison squares justified by the two
factor codes. No order on the set of stages is used here. -/
theorem actual_seed_chart_roster
    {κ η H H' p A I L Z L' Z' Q Q' V V' : M.obj}
    {D S : M.obj → M.obj}
    (h : Inaccessible M κ) (v : levels M κ H)
    (h' : Inaccessible M η) (v' : levels M η H')
    (pre : Elementary M (M.app H κ) (M.app H' η) p)
    (fix : ∀ n, M.mem n M.omega → M.app p n = n)
    (ax : M.mem A (M.app H κ)) (a0 : ∃ x, M.mem x A)
    (bd : ∀ i, M.mem i I → M.sub (M.app L i) Z)
    (bd' : ∀ i, M.mem i I → M.sub (M.app L' i) Z')
    (qm : M.Map Q I V) (qm' : M.Map Q' I V')
    (seeds : ∀ i, M.mem i I → CopySeed M (M.app H κ) p A (D i) (S i)
      (M.app L i) (M.app L' i) (M.app Q i) (M.app Q' i)) :
    ∃ W N, M.Map N I W ∧
      (∀ i, M.mem i I → Elementary M (M.app L i) (M.app L' i) (M.app N i)) ∧
      (∀ i, M.mem i I → ∀ a, M.mem a (S i) →
        M.app (M.app N i) (M.app (M.app Q i) a) = M.app (M.app Q' i) (M.app p a)) ∧
      ∀ i j f g P, M.mem i I → M.mem j I → M.mem P (M.app H κ) →
        M.Map P (D j) (D i) → M.Map f (M.app L i) (M.app L j) →
        M.Map g (M.app L' i) (M.app L' j) →
        SeedFactorCode M P (M.app Q i) (M.app Q j) f →
        SeedFactorCode M (M.app p P) (M.app Q' i) (M.app Q' j) g →
        ∀ x, M.mem x (M.app L i) →
          M.app (M.app N j) (M.app f x) = M.app g (M.app (M.app N i) x) := by
  have tx := v.trans h.1.1 (at_top _ _)
  have ty := v'.trans h'.1.1 (at_top _ _)
  have image i (ii : M.mem i I) a (ai : M.mem a (S i)) : M.mem (M.app p a) (M.app p (S i)) :=
    (pre.mem_iff (tx _ (seeds _ ii).stock _ ai) (seeds _ ii).stock).mpr ai
  obtain ⟨W,N,nm,copy⟩ := actual_indexed_scalar_copy_map_from_seed_quotients h v h' v'
      pre fix qm qm' bd bd' (by
        intro i ii
        obtain ⟨Y,Y',a,F,el,tr,dy,fy,agree,old,new,uf,uf'⟩ := (seeds _ ii).evidence
        exact ⟨Y,Y',a,D i,A,F,S i,el,tr,(seeds _ ii).dom,ax,(seeds _ ii).stock,
          dy,fy,agree,old,new,uf,uf',a0⟩)
  refine ⟨W,N,nm,fun _ ii => (copy _ ii).1,?_,?_⟩
  · intro i ii a ai
    obtain ⟨_,_,_,_,_,_,_,_,_,lo,lo',_⟩ := (seeds _ ii).evidence
    exact map_at (copy _ ii).1.1
      (((copy _ ii).2 _ _).mpr ⟨a,_,(lo.map.2 _ ai).2,
        (pre.1.2 _ (tx _ (seeds _ ii).stock _ ai)).2,(lo'.map.2 _ (image _ ii _ ai)).2⟩)
  · intro i j f g P ii ji px pm fm gm old new x xx
    obtain ⟨_,_,_,_,_,_,_,_,_,lo,lo',_⟩ := (seeds _ ii).evidence
    obtain ⟨_,_,_,_,_,_,_,_,_,hi,hi',_⟩ := (seeds _ ji).evidence
    have pulls a (ai : M.mem a (S i)) : ∃ b, M.mem b (S j) ∧ SeedPullFunc M P a b := by
      obtain ⟨b,bm,pull⟩ := actual_seed_pull_function pm ((lo.stock _).mp ai)
      exact ⟨b,(hi.stock _).mpr bm,pull⟩
    exact actual_scalar_code_square pre tx ty px rfl (tx _ (seeds _ ii).stock)
      (tx _ (seeds _ ji).stock) (image _ ii) (image _ ji) lo.map hi.map lo'.map hi'.map
      lo.onto pulls fm gm
      (copy _ ii).1.1 (copy _ ji).1.1 old new (copy _ ii).2 (copy _ ji).2 _ xx

/-- Copy a directed system of actual scalar quotients. Only the two factor
graphs and their underlying seed projection are needed on each comparison.
The local elementary maps, naturality, and the map on the limit are outputs. -/
theorem actual_full_directed_copy_from_seed_quotients
    {κ η H H' p A I O L J T C B U Z L' J' T' C' B' U' Z' Q Q' V V' i₀ : M.obj}
    {D S : M.obj → M.obj}
    (h : Inaccessible M κ) (v : levels M κ H)
    (h' : Inaccessible M η) (v' : levels M η H')
    (pre : Elementary M (M.app H κ) (M.app H' η) p)
    (fix : ∀ n, M.mem n M.omega → M.app p n = n)
    (ax : M.mem A (M.app H κ)) (a0 : ∃ x, M.mem x A)
    (dr : CodedDirected M I O) (start : M.mem i₀ I)
    (d : ActualDirectedElementaryDiagram M I O L J)
    (mount : ActualDirectedLimitMount M I O L J T C B)
    (d' : ActualDirectedElementaryDiagram M I O L' J')
    (mount' : ActualDirectedLimitMount M I O L' J' T' C' B')
    (lm : M.Map L I U) (bd : ∀ i, M.mem i I → M.sub (M.app L i) Z)
    (lm' : M.Map L' I U') (bd' : ∀ i, M.mem i I → M.sub (M.app L' i) Z')
    (qm : M.Map Q I V) (qm' : M.Map Q' I V')
    (seeds : ∀ i, M.mem i I → CopySeed M (M.app H κ) p A (D i) (S i)
      (M.app L i) (M.app L' i) (M.app Q i) (M.app Q' i))
    (factors : ∀ i j f g, M.mem i I → M.mem j I → M.atPair O i j →
      StageArrow M J i j f → StageArrow M J' i j g →
        ∃ P, M.mem P (M.app H κ) ∧ M.Map P (D j) (D i) ∧
          SeedFactorCode M P (M.app Q i) (M.app Q j) f ∧
          SeedFactorCode M (M.app p P) (M.app Q' i) (M.app Q' j) g) :
    ∃ K, Elementary M T T' K ∧
      (∀ i, M.mem i I → ∀ a, M.mem a (S i) →
        M.app K (M.app (M.app B i) (M.app (M.app Q i) a)) =
          M.app (M.app B' i) (M.app (M.app Q' i) (M.app p a))) ∧
      ∀ k, M.Map k T T' → (∀ i, M.mem i I → ∀ a, M.mem a (S i) →
        M.app k (M.app (M.app B i) (M.app (M.app Q i) a)) =
          M.app (M.app B' i) (M.app (M.app Q' i) (M.app p a))) → k = K := by
  obtain ⟨W,N,nm,el,ev,square⟩ := actual_seed_chart_roster
    h v h' v' pre fix ax a0 bd bd' qm qm' seeds
  have natural i j f g x (ii : M.mem i I) (ji : M.mem j I) (ij : M.atPair O i j)
      (ff : StageArrow M J i j f) (gg : StageArrow M J' i j g) (xx : M.mem x (M.app L i)) :
      M.app (M.app N j) (M.app f x) = M.app g (M.app (M.app N i) x) := by
    obtain ⟨P,px,pm,old,new⟩ := factors _ _ _ _ ii ji ij ff gg
    exact square _ _ _ _ _ ii ji px pm (d.admissible _ _ _ ii ji ij ff).1
      (d'.admissible _ _ _ ii ji ij gg).1 old new _ xx
  obtain ⟨K,ke,reads⟩ := actual_full_directed_copy_from_local_elementary_maps dr d mount d'
    mount' lm bd lm' bd' start nm el natural
  have eval i (ii : M.mem i I) a (ai : M.mem a (S i)) :
      M.app K (M.app (M.app B i) (M.app (M.app Q i) a)) =
        M.app (M.app B' i) (M.app (M.app Q' i) (M.app p a)) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,lo,lo',_⟩ := (seeds _ ii).evidence
    rw [reads _ ii _ (lo.map.2 _ ai).1,ev _ ii _ ai]
  refine ⟨K,ke,eval,?_⟩
  intro k km read
  have equal x (xt : M.mem x T) : M.app k x = M.app K x := by
    obtain ⟨i,b,ii,bi,rfl⟩ := mount.cover _ xt
    obtain ⟨_,_,_,_,_,_,_,_,_,lo,_⟩ := (seeds _ ii).evidence
    obtain ⟨a,ai,rfl⟩ := lo.onto _ bi
    exact (read _ ii _ ai).trans (eval _ ii _ ai).symm
  apply M.laws.ext
  intro z
  constructor
  · intro zk
    obtain ⟨x,xt,rfl⟩ := km.1 _ zk
    rw [equal _ xt]
    exact (ke.1.2 _ xt).2
  · intro zk
    obtain ⟨x,xt,rfl⟩ := ke.1.1 _ zk
    rw [← equal _ xt]
    exact (km.2 _ xt).2

end IU13B2.Dyadic.InternalTree.Loom.RankSets

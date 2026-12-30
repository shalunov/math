import RelayScalarTwoSourceCopyNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 19000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

theorem actual_scalar_original_copy_mount
    {κ η H J Y Y' p q D A F S : M.obj}
    (h : Inaccessible M κ) (v : levels M κ H)
    (h' : Inaccessible M η) (v' : levels M η J)
    (pre : Elementary M (M.app H κ) (M.app J η) p)
    (issuer : Elementary M Y Y' q) (yt : M.isTrans Y)
    (fix : ∀ n, M.mem n M.omega → M.app p n = n)
    (dx : M.mem D (M.app H κ)) (ax : M.mem A (M.app H κ)) (sx : M.mem S (M.app H κ))
    (dy : M.mem (M.power D) Y) (fy : M.mem F Y)
    (agree : ∀ R, M.sub R D → M.app p R = M.app q R)
    (uf : SeedUltra M D F) (uc : SeedOmegaIntersection M D F)
    (uf' : SeedUltra M (M.app p D) (M.app q F))
    (uc' : SeedOmegaIntersection M (M.app p D) (M.app q F))
    (stock : ∀ f, M.mem f S ↔ M.Map f D A)
    (tr : M.isTrans A) (a0 : ∃ a, M.mem a A) :
    ∃ T T' f f' i i' k, M.isTrans T ∧ M.isTrans T' ∧
      ExactSeedQuotient M D F A S T f ∧
      ExactSeedQuotient M (M.app p D) (M.app q F) (M.app p A) (M.app p S) T' f' ∧
      Elementary M A T i ∧ Elementary M (M.app p A) T' i' ∧ Elementary M T T' k ∧
      (∀ g, M.mem g S → M.app k (M.app f g) = M.app f' (M.app p g)) ∧
      (∀ a, M.mem a A → M.app k (M.app i a) = M.app i' (M.app p a)) := by
  have tx := v.trans h.1.1 (at_top _ _)
  have tx' := v'.trans h'.1.1 (at_top _ _)
  have aX' := (pre.1.2 _ ax).1
  have dX' := (pre.1.2 _ dx).1
  have a0' : ∃ a, M.mem a (M.app p A) := by
    obtain ⟨a,aa⟩ := a0
    exact ⟨_,(pre.mem_iff (tx _ ax _ aa) ax).mpr aa⟩
  have stock' g : M.mem g (M.app p S) ↔ M.Map g (M.app p D) (M.app p A) := by
    constructor
    · intro gg
      exact (elementary_full_function_space pre tx tx' dx ax sx stock _ (tx' _ (pre.1.2 _ sx).1 _ gg)).mp gg
    · intro gmap
      exact (elementary_full_function_space pre tx tx' dx ax sx stock _ (rank_map_mem h' v' dX' aX' gmap)).mpr gmap
  have transAdm : Adm M (fun X z => ∀ x, M.mem x X → M.mem x (z 0) →
      ∀ y, M.mem y X → M.mem y x → M.mem y (z 0)) := by
    exact ((Emb.member M 3 0).imp (((Emb.member M 4 3).imp (Emb.member M 4 0)).all 4)).all 3
  have tr' : M.isTrans (M.app p A) := fun x xa y yx =>
    (pre.transfer3 transAdm ax ax ax).mp (fun x _ xa y _ yx => tr _ xa _ yx)
      _ (tx' _ aX' _ xa) xa _ (tx' _ (tx' _ aX' _ xa) _ yx) yx
  obtain ⟨T,f,i,fm,fo,tt,ei,id,ft⟩ := intrinsic_seed_transitive_elementary uf uc stock tr a0
  obtain ⟨T',f',i',fm',fo',tt',ei',id',ft'⟩ := intrinsic_seed_transitive_elementary uf' uc' stock' tr' a0'
  have I : ExactSeedQuotient M D F A S T f := ⟨stock,fm,fo,by
    intro f g b fh gh
    cases b
    · exact (ft _ _ fh gh).2
    · exact (ft _ _ fh gh).1⟩
  have I' : ExactSeedQuotient M (M.app p D) (M.app q F) (M.app p A) (M.app p S) T' f' :=
    ⟨stock',fm',fo',by
      intro f g b fh gh
      cases b
      · exact (ft' _ _ fh gh).2
      · exact (ft' _ _ fh gh).1⟩
  obtain ⟨k,ek,read⟩ := actual_scalar_two_source_copy_from_quotients h v h' v' pre issuer yt fix dx ax sx
    dy fy agree I I' uf uf' a0
  refine ⟨T,T',f,f',i,i',k,tt,tt',I,I',ei,ei',ek,read,?_⟩
  intro a aa
  obtain ⟨g,cg⟩ := intrinsic_seed_constant_map (D := D) aa
  have gs := (stock _).mpr cg.1.map
  have gx := tx _ sx _ gs
  have aaX := tx _ ax _ aa
  have map' := elementary_literal_map_image pre tx tx' dx ax gx cg.1.map
  have moved : SeedConstant M (M.app p D) (M.app p A) (M.app p g) (M.app p a) := by
    refine ⟨LevyGraph.of_map map',?_⟩
    -- Uniform constancy of the original coded function, not just values
    -- at points in the predecessor embedding's range.
    have constAdm : Adm M (fun X z => ∀ x, M.mem x X → M.mem x (z 0) →
        graphIn M X (z 1) x (z 2)) := by
      have q := graphIn_adm_wide M 16 1 3 2 (by decide) (by decide) (by decide)
      exact ((Emb.member M 3 0).imp q).all 3
    have all := (pre.transfer3 constAdm dx gx aaX).mp (fun x xx xd =>
      (graphIn_iff tx gx xx aaX).mpr (cg.2 _ xd))
    intro x xd
    have xx := tx' _ dX' _ xd
    have xa := (pre.1.2 _ aaX).1
    exact (graphIn_iff tx' (pre.1.2 _ gx).1 xx xa).mp (all _ xx xd)
  rw [id _ _ aa cg,read _ gs,id' _ _ ((pre.mem_iff aaX ax).mpr aa) moved]

end IU13B2.Dyadic.InternalTree.Loom.RankSets

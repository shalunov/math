import RelaySelectedFactorDiagramNative
import RelaySelectedCoordinatesImageNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 18000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Transfer constancy on the entire image domain, including the elements
which have no predecessor under the embedding. -/
theorem actual_selected_constant_image {X Y p D A f x : M.obj}
    (pre : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (dx : M.mem D X) (ax : M.mem A X) (fx : M.mem f X)
    (xa : M.mem x A) (cf : SeedConstant M D A f x) :
    SeedConstant M (M.app p D) (M.app p A) (M.app p f) (M.app p x) := by
  have xx := tx _ ax _ xa
  have fm := elementary_literal_map_image pre tx ty dx ax fx cf.1.map
  refine ⟨LevyGraph.of_map fm,?_⟩
  have adm : Adm M (fun Z z => ∀ d, M.mem d Z → M.mem d (z 0) →
      graphIn M Z (z 1) d (z 2)) := by
    have g := graphIn_adm_wide M 16 1 3 2 (by decide) (by decide) (by decide)
    exact ((Emb.member M 3 0).imp g).all 3
  have moved := (pre.transfer3 adm dx fx xx).mp (fun d dd dD =>
    (graphIn_iff tx fx dd xx).mpr (cf.2 _ dD))
  intro d dD
  have dy := ty _ (pre.1.2 _ dx).1 _ dD
  exact (graphIn_iff ty (pre.1.2 _ fx).1 dy (pre.1.2 _ xx).1).mp (moved _ dy dD)

/-- Use the given quotient maps on both sides. The scalar reading on
representatives determines the square on every element of the base. -/
theorem actual_selected_anchors {δ W η R p D F F' A S T T' q q' m : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (h' : Inaccessible M η) (v' : levels M η R)
    (pre : Elementary M (M.app W δ) (M.app R η) p)
    (dx : M.mem D (M.app W δ)) (ax : M.mem A (M.app W δ))
    (I : ExactSeedQuotient M D F A S T q)
    (I' : ExactSeedQuotient M (M.app p D) F' (M.app p A) (M.app p S) T' q')
    (uf : SeedUltra M D F) (uf' : SeedUltra M (M.app p D) F')
    (a0 : ∃ x, M.mem x A)
    (read : ∀ f, M.mem f S → M.app m (M.app q f) = M.app q' (M.app p f)) :
    ∃ j j', Elementary M A T j ∧ Elementary M (M.app p A) T' j' ∧
      (∀ f x, M.mem x A → SeedConstant M D A f x → M.app j x = M.app q f) ∧
      (∀ f x, M.mem x (M.app p A) → SeedConstant M (M.app p D) (M.app p A) f x →
        M.app j' x = M.app q' f) ∧
      ∀ x, M.mem x A → M.app m (M.app j x) = M.app j' (M.app p x) := by
  have tx := v.trans h.1.1 (at_top _ _)
  have ty := v'.trans h'.1.1 (at_top _ _)
  have image x (xa : M.mem x A) : M.mem (M.app p x) (M.app p A) :=
    (pre.mem_iff (tx _ ax _ xa) ax).mpr xa
  have a0' : ∃ y, M.mem y (M.app p A) := by
    obtain ⟨x,xa⟩ := a0
    exact ⟨_,image _ xa⟩
  obtain ⟨j,el,val⟩ := intrinsic_seed_diagonal_elementary uf a0 I.stock I.map I.onto I.atomic
  obtain ⟨j',el',val'⟩ :=
    intrinsic_seed_diagonal_elementary uf' a0' I'.stock I'.map I'.onto I'.atomic
  refine ⟨j,j',el,el',val,val',?_⟩
  intro x xa
  obtain ⟨f,cf⟩ := intrinsic_seed_constant_map (D := D) xa
  have fx := rank_map_mem h v dx ax cf.1.map
  have moved := actual_selected_constant_image pre tx ty dx ax fx xa cf
  rw [val _ _ xa cf,read _ ((I.stock _).mpr cf.1.map),val' _ _ (image _ xa) moved]

/-- Pulling a constant function back along any support projection keeps
its value. Hence the diagonal at the larger support factors the smaller one. -/
theorem actual_selected_anchor_factor {D D' F F' A S S' T T' q q' P k j j' : M.obj}
    (I : ExactSeedQuotient M D F A S T q)
    (I' : ExactSeedQuotient M D' F' A S' T' q')
    (pm : M.Map P D' D) (km : M.Map k T T') (code : SeedFactorCode M P q q' k)
    (val : ∀ f x, M.mem x A → SeedConstant M D A f x → M.app j x = M.app q f)
    (val' : ∀ f x, M.mem x A → SeedConstant M D' A f x → M.app j' x = M.app q' f) :
    ∀ x, M.mem x A → M.app k (M.app j x) = M.app j' x := by
  intro x xa
  obtain ⟨f,cf⟩ := intrinsic_seed_constant_map (D := D) xa
  obtain ⟨g,gm,pull⟩ := actual_seed_pull_function pm cf.1.map
  have cg : SeedConstant M D' A g x := by
    refine ⟨LevyGraph.of_map gm,?_⟩
    intro d dd
    exact (pull _ _).mpr ⟨_,(pm.2 _ dd).2,cf.2 _ (pm.2 _ dd).1⟩
  rw [val _ _ xa cf,val' _ _ xa cg]
  exact (seed_factor_code_iff I I' pm km).mp code _ _ ((I.stock _).mpr cf.1.map)
    ((I'.stock _).mpr gm) pull

/-- Apply the anchor construction directly to one entry of the chart roster. -/
theorem CopySeed.anchors {δ W η R p D A S T T' q q' m : M.obj}
    (seed : CopySeed M (M.app W δ) p A D S T T' q q')
    (h : Inaccessible M δ) (v : levels M δ W)
    (h' : Inaccessible M η) (v' : levels M η R)
    (pre : Elementary M (M.app W δ) (M.app R η) p)
    (ax : M.mem A (M.app W δ)) (a0 : ∃ x, M.mem x A)
    (read : ∀ f, M.mem f S → M.app m (M.app q f) = M.app q' (M.app p f)) :
    ∃ j j', Elementary M A T j ∧ Elementary M (M.app p A) T' j' ∧
      (∀ f x, M.mem x A → SeedConstant M D A f x → M.app j x = M.app q f) ∧
      (∀ f x, M.mem x (M.app p A) → SeedConstant M (M.app p D) (M.app p A) f x →
        M.app j' x = M.app q' f) ∧
      ∀ x, M.mem x A → M.app m (M.app j x) = M.app j' (M.app p x) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,I,I',uf,uf'⟩ := seed.evidence
  exact actual_selected_anchors h v h' v' pre seed.dom ax I I' uf uf' a0 read

end IU13B2.Dyadic.InternalTree.Loom.RankSets

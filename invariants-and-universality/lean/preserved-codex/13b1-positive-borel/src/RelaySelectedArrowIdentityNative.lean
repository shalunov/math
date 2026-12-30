import RelaySelectedLiftNative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 28000000

open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
open IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- The domain guard on x is part of the formula even when the seed
domain is empty. -/
private def SelectedDiagonalIn (M : ZFCModel.{0}) (X D q B f A : M.obj) :=
  ∀ g, M.mem g X → ∀ x, M.mem x X → ∀ y, M.mem y X → ∀ z, M.mem z X →
    M.mem x A → graphIn M X q g y → graphIn M X B y z →
    (∀ d, M.mem d X → M.mem d D → graphIn M X g d x) → graphIn M X f x z

private theorem selected_diagonal_adm (M : ZFCModel.{0}) :
    Adm M (fun X s => SelectedDiagonalIn M X (s 0) (s 1) (s 2) (s 3) (s 4)) := by
  have gy := graphIn_adm_wide M 16 1 5 7 (by decide) (by decide) (by decide)
  have yz := graphIn_adm_wide M 16 2 7 8 (by decide) (by decide) (by decide)
  have dx := graphIn_adm_wide M 16 5 9 6 (by decide) (by decide) (by decide)
  have xz := graphIn_adm_wide M 16 3 6 8 (by decide) (by decide) (by decide)
  have constantRead := ((Emb.member M 9 0).imp dx).all 9
  have law := (Emb.member M 6 4).imp (gy.imp (yz.imp (constantRead.imp xz)))
  refine (law.all 8 |>.all 7 |>.all 6 |>.all 5).congr ?_
  intro X s
  simp (disch := decide) only [SelectedDiagonalIn,Function.update_self,Function.update_of_ne]

/-- The transferred diagonal law holds at every member of the new base,
including constants with no preimage under the embedding. -/
theorem actual_selected_diagonal_read_image {X Y p D A S L T q B f F F' : M.obj}
    (el : Elementary M X Y p) (tx : M.isTrans X) (ty : M.isTrans Y)
    (dx : M.mem D X) (ax : M.mem A X) (sx : M.mem S X) (lx : M.mem L X)
    (tt : M.mem T X) (qx : M.mem q X) (bx : M.mem B X) (fx : M.mem f X)
    (bm : M.Map B L T) (fm : M.Map f A T)
    (row : ExactSeedQuotient M D F A S L q)
    (read : ∀ g x, M.mem x A → SeedConstant M D A g x → M.app f x = M.app B (M.app q g))
    (row' : ExactSeedQuotient M (M.app p D) F' (M.app p A) (M.app p S)
      (M.app p L) (M.app p q)) :
    ∀ g x, M.mem x (M.app p A) → SeedConstant M (M.app p D) (M.app p A) g x →
      M.app (M.app p f) x = M.app (M.app p B) (M.app (M.app p q) g) := by
  have src : SelectedDiagonalIn M X D q B f A := by
    intro g gx x xx y yx z zx xa gy yz constantRead
    have qg := (graphIn_iff tx qx gx yx).mp gy
    have byz := (graphIn_iff tx bx yx zx).mp yz
    have gm := (row.stock _).mp (pair_domain row.map qg).1
    have cg : SeedConstant M D A g x :=
      ⟨LevyGraph.of_map gm,fun _ dd => (graphIn_iff tx gx (tx _ dx _ dd) xx).mp
        (constantRead _ (tx _ dx _ dd) dd)⟩
    have edge := (fm.2 _ xa).2
    rw [read _ _ xa cg,map_at row.map qg,map_at bm byz] at edge
    exact (graphIn_iff tx fx xx zx).mpr edge
  let args := push D (push q (push B (push f (M.env A))))
  have inside : ∀ i, i < 5 → M.mem (args i) X := by
    intro i hi
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl
    · exact dx
    · exact qx
    · exact bx
    · exact fx
    · exact ax
  have dst : SelectedDiagonalIn M Y (M.app p D) (M.app p q) (M.app p B)
      (M.app p f) (M.app p A) :=
    (elementary_transfer_parameters el (selected_diagonal_adm M) 5 args ax inside).mp src
  have ib := elementary_literal_map_image el tx ty lx tt bx bm
  have iff' := elementary_literal_map_image el tx ty ax tt fx fm
  intro g x xa cg
  have gs := (row'.stock _).mpr cg.1.map
  have qg := row'.map.2 _ gs
  have bq := ib.2 _ qg.1
  have gy := ty _ (el.1.2 _ sx).1 _ gs
  have xy := ty _ (el.1.2 _ ax).1 _ xa
  have yy := ty _ (el.1.2 _ lx).1 _ qg.1
  have zy := ty _ (el.1.2 _ tt).1 _ bq.1
  have law := dst _ gy _ xy _ yy _ zy xa
    ((graphIn_iff ty (el.1.2 _ qx).1 gy yy).mpr qg.2)
    ((graphIn_iff ty (el.1.2 _ bx).1 yy zy).mpr bq.2)
    (fun _ dy dd => (graphIn_iff ty gy dy xy).mpr (cg.2 _ dd))
  exact map_at iff' ((graphIn_iff ty (el.1.2 _ fx).1 xy zy).mp law)

/-- The copied diagonal is the literal image of the original graph. -/
theorem actual_selected_diagonal_image {δ W Y p D A S L T q B f F F' f' U : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W) (el : Elementary M (M.app W δ) Y p)
    (ty : M.isTrans Y) (dx : M.mem D (M.app W δ)) (ax : M.mem A (M.app W δ))
    (sx : M.mem S (M.app W δ)) (lx : M.mem L (M.app W δ)) (tx : M.mem T (M.app W δ))
    (qx : M.mem q (M.app W δ)) (bm : M.Map B L T) (fm : M.Map f A T)
    (row : ExactSeedQuotient M D F A S L q)
    (read : ∀ g x, M.mem x A → SeedConstant M D A g x → M.app f x = M.app B (M.app q g))
    (row' : ExactSeedQuotient M (M.app p D) F' (M.app p A) (M.app p S)
      (M.app p L) (M.app p q))
    (fm' : M.Map f' (M.app p A) U)
    (read' : ∀ g x, M.mem x (M.app p A) → SeedConstant M (M.app p D) (M.app p A) g x →
      M.app f' x = M.app (M.app p B) (M.app (M.app p q) g))
    (sub : M.sub U (M.app p T)) : f' = M.app p f := by
  have tw := v.trans h.1.1 (at_top _ _)
  have bx := rank_map_mem h v lx tx bm
  have fx := rank_map_mem h v ax tx fm
  have image := actual_selected_diagonal_read_image el tw ty dx ax sx lx tx qx bx fx bm fm row read row'
  have full : M.Map f' (M.app p A) (M.app p T) :=
    ⟨fm'.1,fun _ xa => ⟨sub _ (fm'.2 _ xa).1,(fm'.2 _ xa).2⟩⟩
  apply M.map_ext full (elementary_literal_map_image el tw ty ax tx fx fm)
  intro x xa
  obtain ⟨g,cg⟩ := intrinsic_seed_constant_map (D := M.app p D) xa
  exact (read' _ _ xa cg).trans (image _ _ xa cg).symm

end IU13B2.Dyadic.InternalTree.Loom.RankSets

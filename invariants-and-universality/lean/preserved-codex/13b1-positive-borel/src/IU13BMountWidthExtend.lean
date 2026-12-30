import IU13BMountWidthSpanned
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
open IU16410.ZFCModel.Bank13B2 IU13B1.RankClock
namespace Derived
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c δ W' : M.obj}
set_option maxHeartbeats 20000000
open RankSets
variable (b₀ : Bridge M α V Y j κ ρ L l r)
include b₀

theorem Bridge.region_image : M.sub L (M.app j (M.app V κ)) := by
  obtain ⟨U,g,ds,gm,read⟩ := b₀.spans
  have d := rank_subset_mem b₀.levels (b₀.levels.ordinals b₀.cut.1.1 (at_top _ _) _ b₀.small) ds
  have kr : M.mem (M.app V κ) (M.app V α) :=
    (b₀.levels.2 _ (at_top _ _) _).mpr ⟨κ,b₀.small,fun _ a => a⟩
  have gx := rank_map_mem b₀.cut b₀.levels d kr gm
  have im := elementary_literal_map_image b₀.elem
    (b₀.levels.trans b₀.cut.1.1 (at_top _ _)) b₀.trans d kr gx gm
  intro x xl
  obtain ⟨i,_,_,hit⟩ := read _ xl
  exact (pair_domain im hit).2

theorem Bridge.extend (a : Inaccessible M δ) (v : Large.levels M δ W)
    (ad : M.mem α δ) (rd : M.mem ρ δ)
    (cf : M.Cofinality θ θ) (lev : Large.levels M θ U) (at' : M.mem α θ) :
    ∃ E F H K T R P G f, SourceTables M (M.app W δ) κ ρ E F H K l r ∧
      Plane M (M.app U θ) κ ρ E F H T R P G ∧ Elementary M (M.app U θ) P f ∧
      Constants M (M.app U θ) κ G M.omega P f ∧
      (∀ i, M.mem i κ → M.app f i = i) ∧ M.sub ρ (M.app f κ) ∧
      M.sub L (M.app f (M.app V κ)) ∧
      ∀ x, M.mem x (M.app V α) → ∀ y, M.mem y L → (M.mem y (M.app f x) ↔ M.mem y (M.app j x)) := by
  obtain ⟨E,F,H,K,I,J,D,A,tab,kit⟩ := b₀.tables a v ad rd
  have src := initial_stock a.2.2.1 a.2.1 v
  have sub : M.sub (M.app V α) (M.app W δ) := by
    rw [←v.agree b₀.levels a.1.1 (below_top ad) (at_top _ _)]
    exact v.mono a.1.1 (at_top _ _) ad
  have inc : M.sub (M.app V α) (M.app U θ) := by
    rw [←lev.agree b₀.levels cf.1.1 (below_top at') (at_top _ _)]
    exact lev.mono cf.1.1 (at_top _ _) at'
  have self : M.sub (M.app V α) (M.app V α) := fun _ h => h
  have wk := b₀.crit.2.1
  have wr := (ord_mem a.1.1 rd).1 _ b₀.above _ wk
  have same := mixed_agree b₀.cut b₀.levels b₀.small kit.crit sub self
  have same' := mixed_agree b₀.cut b₀.levels b₀.small kit.crit sub inc
  obtain ⟨T,R,P,G,f,m,el,co⟩ := mixed_plane tab src b₀.cut.2.2.1 b₀.levels b₀.small wk wr same
  obtain ⟨T',R',P',G',f',m',el',co'⟩ := mixed_plane tab src cf lev (cf.1.1.1 _ at' _ b₀.small) wk wr same'
  have eq x (h : M.mem x (M.app V α)) := mixed_constants tab src b₀.cut b₀.levels b₀.small wr
    sub inc m m' el el' co co' h
  obtain ⟨fix,jump,_,test⟩ := b₀.local_test kit m el co wr
  refine ⟨E,F,H,K,T',R',P',G',f',tab,m',el',co',?_,?_,?_,?_⟩
  · intro i ik
    exact (eq _ (m.loc.trans _ kit.crit _ ik)).symm.trans (fix _ ik)
  · rwa [←eq _ kit.crit]
  · have vk := (b₀.levels.2 _ (at_top _ _) (M.app V κ)).mpr ⟨κ,b₀.small,fun _ h => h⟩
    rw [←eq _ vk]
    exact fun _ h => (test _ vk _ h).mpr (b₀.region_image _ h)
  intro x xx y yl
  rw [←eq _ xx]
  exact test _ xx _ yl
end Derived
end IU13B1.Neeman

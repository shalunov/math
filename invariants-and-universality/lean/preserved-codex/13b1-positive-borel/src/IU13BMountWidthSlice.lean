import IU13BMountWidthCarve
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
variable (iss : RankIssuer M α W Y j κ ρ E F H K l r)
include iss

theorem RankIssuer.smaller (az : M.mem z ρ) (kz : M.mem κ z)
    (cut : Inaccessible M z) (lev : levels M z V) :
    ∃ f, Bridge M z V (M.app j (M.app V z)) f κ ρ (M.app W ρ) l r ∧
      ∀ x, M.mem x (M.app V z) → M.app f x = M.app j x := by
  obtain ⟨f,el,tr,incl,eq,digits⟩ := iss.slice az kz cut lev
  have tx := iss.hierarchy.trans iss.cut.1.1 (at_top _ _)
  have ka := iss.cut.1.1.1 _ iss.below _ iss.past
  have ka' := lev.ordinals cut.1.1 (at_top _ _) _ kz
  have sub := iss.hierarchy.mono iss.cut.1.1 (at_top _ _) iss.below
  obtain ⟨D,g,ds,gm,cover⟩ := Rule5.unary_level_decoder iss.cut iss.hierarchy iss.strong ka iss.below
    iss.regular iss.elem tx iss.trans (fun _ a => a) (fun _ a => iss.inside _ (sub _ a)) iss.jump
  obtain ⟨U,b⟩ := iss.hierarchy.restrict iss.cut.1.1 iss.below
  have load := iss.hierarchy.agree b iss.cut.1.1 (below_top iss.below) (at_top _ _)
  refine ⟨f,⟨cut,lev,kz,iss.past,el,tr,?_,?_,?_,digits,iss.hierarchy.trans iss.cut.1.1
    (below_top iss.below),iss.hierarchy.ordinals iss.cut.1.1 (below_top iss.below),?_⟩,eq⟩
  · intro i ik
    exact (eq _ (lev.trans cut.1.1 (at_top _ _) _ ka' _ ik)).trans (iss.fixed _ ik)
  · rw [eq _ ka']
    exact (iss.elem.map_ordinal iss.trans iss.tables.crit iss.strong.1.1).1 _ iss.jump
  · intro g mg
    apply incl
    rw [load]
    exact regular_lists iss.regular.2.2.1 iss.regular.2.1 b g ⟨mg.1,fun _ h =>
      ⟨b.ordinals iss.regular.1.1 (at_top _ _) _ (mg.2 _ h).1,(mg.2 _ h).2⟩⟩
  rw [iss.hierarchy.agree lev iss.cut.1.1 (below_top (iss.cut.1.1.1 _ iss.below _ az))
    (below_top kz)] at gm
  have kr : M.mem (M.app V κ) (M.app V z) :=
    (lev.2 _ (at_top _ _) _).mpr ⟨κ,kz,fun _ h => h⟩
  have dx := rank_subset_mem lev ka' ds
  refine ⟨D,g,ds,gm,?_⟩
  rw [eq _ dx,eq _ (rank_map_mem cut lev dx kr gm)]
  exact cover
end Derived
end IU13B1.Neeman

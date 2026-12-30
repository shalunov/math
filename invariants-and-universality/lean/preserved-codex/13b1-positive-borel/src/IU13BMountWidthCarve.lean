import IU13BMountNearDuoSheetRespond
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

theorem RankIssuer.slice (az : M.mem z ρ) (kz : M.mem κ z)
    (cut : Inaccessible M z) (lev : levels M z V) :
    ∃ f, Elementary M (M.app V z) (M.app j (M.app V z)) f ∧
      M.isTrans (M.app j (M.app V z)) ∧ M.sub (M.app W ρ) (M.app j (M.app V z)) ∧
      (∀ x, M.mem x (M.app V z) → M.app f x = M.app j x) ∧ OnDigits M κ ρ f l r := by
  have za := iss.cut.1.1.1 _ iss.below _ az
  have ka := iss.cut.1.1.1 _ za _ kz
  have top := iss.hierarchy.agree lev iss.cut.1.1 (below_top za) (at_top _ _)
  have sz : M.mem (M.app V z) (M.app W α) :=
    (iss.hierarchy.2 _ (at_top _ _) _).mpr ⟨z,za,by rw [top]; exact fun _ h => h⟩
  have tx := iss.hierarchy.trans iss.cut.1.1 (at_top _ _)
  have alg : Large.Lift.TruthAlgebra M (M.app W α) Y j := by
    refine ⟨iss.elem.1,iss.elem.2.1,?_⟩
    intro n hn U V u v
    obtain ⟨K,hk,s⟩ := actual_least_closed_family u v
    exact ⟨K,hk,fun d b m => iss.elem.2.2 n hn U V u v d b ((s _ _).mp m)⟩
  obtain ⟨f,el,eq⟩ := alg.restrict tx iss.trans sz
  refine ⟨f,el,iss.elem.map_trans iss.trans sz (lev.trans cut.1.1 (at_top _ _)),?_,eq,?_⟩
  · have big := iss.hierarchy.mono iss.cut.1.1 (at_top _ _) iss.below
    have large := Rule5.Unary.image_rank_covers iss.cut iss.hierarchy ka iss.below
      iss.elem tx iss.trans (fun _ h => h) (fun _ h => iss.inside _ (big _ h)) iss.jump
    have kx : M.mem (M.app W κ) (M.app W α) :=
      (iss.hierarchy.2 _ (at_top _ _) _).mpr ⟨κ,ka,fun _ h => h⟩
    have under := iss.hierarchy.mono iss.cut.1.1 (below_top za) kz
    rw [top] at under
    have up := (iss.elem.sub_iff tx iss.trans kx sz).mpr under
    exact fun _ h => up _ (large _ h)
  obtain ⟨_,_,_,_,kit⟩ := iss.finite.kit
  obtain ⟨lm,rm,all⟩ := kit.on_digits iss.tables.coordinates
  have kx := lev.ordinals cut.1.1 (at_top _ _) _ kz
  refine ⟨lm,rm,?_⟩
  rw [eq _ (rank_map_mem cut lev kx kx lm),eq _ (rank_map_mem cut lev kx kx rm)]
  exact all
end Derived
end IU13B1.Neeman

import IU13BMountDeriveBelowCritical
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c : M.obj}
open RankSets IU16410.ZFCModel.Bank13B2
namespace Derived
variable (kit : Kit M X Y j κ ρ I J D A E F H)
variable (m : Plane M X κ ρ E F H T R P G)
variable (inc : Inaccessible M α) (lev : levels M α W) (ka : M.mem κ α)
    (el : Elementary M (M.app W α) Y j) (ty : M.isTrans Y) (move : M.mem κ (M.app j κ))
    (fixed : ∀ i, M.mem i κ → M.app j i = i)
include inc lev ka el ty move fixed

theorem regular_critical : M.Card κ ∧ M.mem M.omega κ ∧ M.Cofinality κ κ := by
  have o := ord_mem inc.1.1 ka
  have tx := lev.trans inc.1.1 (at_top _ _)
  have kx := lev.ordinals inc.1.1 (at_top _ _) _ ka
  obtain ⟨ωfix,nfix⟩ := actual_selected_omega_fixed el tx ty (rank_omega_mem inc lev)
  have kw : M.mem M.omega κ := by
    rcases ord_compare M.omega_ord o with s|k
    · rcases ord_compare o M.omega_ord with t|l
      · have eq : κ = M.omega := M.laws.ext _ _ fun z => ⟨s z,t z⟩
        rw [eq,ωfix] at move
        exact (not_self _ _ move).elim
      rw [nfix _ l] at move
      exact (not_self _ _ move).elim
    exact k
  obtain ⟨c,cf⟩ := regular_from_bounds o (by
    intro a ak f mf
    have ax := tx _ kx _ ak
    exact bounded_by_critical el tx ty kx move fixed ax (fixed _ ak)
      (fun z za => fixed _ (o.1 _ ak _ za)) mf (rank_map_mem inc lev ax kx mf))
  exact ⟨c,kw,cf⟩

end Derived
end IU13B1.Neeman

import IU13BMountDeriveTwoConstants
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
variable (h₀ : RankIssuer M α W Y j κ ρ E F H K l r)
include h₀
variable {T' R' P' G' f' : M.obj}
variable (m₀ : Plane M (M.app W α) κ ρ E F H T R P G) (m₁ : Plane M Z κ ρ E F H T' R' P' G')
  (el₀ : Elementary M (M.app W α) P f) (el₁ : Elementary M Z P' f')
  (co₀ : Constants M (M.app W α) κ G M.omega P f) (co₁ : Constants M Z κ G' M.omega P' f')
include m₀ m₁ el₀ el₁ co₀ co₁

theorem RankIssuer.common (inc : M.sub (M.app W α) Z) (xx : M.mem x (M.app W α)) :
    M.app f x = M.app f' x := by
  obtain ⟨L,lx,ul,tr⟩ := m₀.bounds _ (m₀.loc.pair h₀.tables.crit xx)
  have kl := tr _ ul κ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have xl := tr _ ul x ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨V,_,low⟩ := m₀.loc.bounded_chart m₀.bounds m₀.crit lx h₀.tables.supp
    h₀.tables.unary (tr _ kl)
  have high := agrees_chart low (h₀.agree inc lx)
  exact two_constants m₀ m₁ el₀ el₁ co₀ co₁ h₀.regular.2.1 inc lx tr low high xl

end Derived
end IU13B1.Neeman

import IU13BMountWidthMixed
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
variable {T' R' P' G' f' : M.obj}

theorem mixed_constants (tab : SourceTables M X κ ρ E F H K l r)
    (src : Stocked M X) (a : Inaccessible M α) (v : levels M α V)
    (ka : M.mem κ α) (wr : M.mem M.omega ρ)
    (sub : M.sub (M.app V α) X) (inc : M.sub (M.app V α) Z)
    (m₀ : Plane M (M.app V α) κ ρ E F H T R P G) (m₁ : Plane M Z κ ρ E F H T' R' P' G')
    (el₀ : Elementary M (M.app V α) P f) (el₁ : Elementary M Z P' f')
    (co₀ : Constants M (M.app V α) κ G M.omega P f) (co₁ : Constants M Z κ G' M.omega P' f')
    (xx : M.mem x (M.app V α)) : M.app f x = M.app f' x := by
  obtain ⟨L,lx,ul,tr⟩ := m₀.bounds _ (m₀.loc.pair m₀.crit xx)
  have kl := tr _ ul κ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have xl := tr _ ul x ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨B,_,chart⟩ := src.toLocal.bounded_chart src.bounds tab.crit (sub _ lx)
    tab.supp tab.unary (tr _ kl)
  have low := agrees_chart chart (mixed_agree a v ka lx sub (show M.sub (M.app V α) (M.app V α) from fun _ h => h))
  have high := agrees_chart chart (mixed_agree a v ka lx sub inc)
  exact two_constants m₀ m₁ el₀ el₁ co₀ co₁ wr inc lx tr low high xl
end Derived
end IU13B1.Neeman

import IU13BMountPolicyCodeEnter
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


variable {T' R' P' G' f' : M.obj}
variable (src : Extended M (M.app V θ) α W Y j κ ρ E F H K l r T R P G f)
  (dst : Extended M Z α W Y j κ ρ E F H K l r T' R' P' G' f')
include src dst

theorem Extended.stable (lev : levels M θ V) (cf : M.Cofinality θ θ)
    (wt : M.mem M.omega θ) (inc : M.sub (M.app V θ) Z)
    (xx : M.mem x (M.app V θ)) : M.app f x = M.app f' x := by
  have m := src.plane
  obtain ⟨L,lx,ul,tr⟩ := m.bounds _ (m.loc.pair m.crit xx)
  have kl := tr _ ul κ ((M.laws.pair_spec _ _ _).mpr (.inl rfl))
  have xl := tr _ ul x ((M.laws.pair_spec _ _ _).mpr (.inr rfl))
  obtain ⟨B,_,low⟩ := m.loc.bounded_chart m.bounds m.crit lx
    (src.inside _ src.source.tables.supp) (src.inside _ src.source.tables.unary) (tr _ kl)
  have agree : AgreeOn M (M.app V θ) Z κ L := by
    intro g sub
    exact ⟨inc _,fun _ => Large.Lift.has_tables cf.1.1 (regular_limit cf wt) lev m.crit lx g sub⟩
  exact two_constants m dst.plane src.arrow dst.arrow src.constants dst.constants
    src.source.regular.2.1 inc lx tr low (agrees_chart low agree) xl

end Derived
end IU13B1.Neeman

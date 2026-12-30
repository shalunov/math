import IU13BMountDeriveImages
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T : M.obj}
variable {G J μ p q x y a z : M.obj}
variable {N R G₀ T₀ R₀ π α e : M.obj}

open RankSets
variable {θ β f h b c A' R' W' N' p' q' : M.obj}

variable {O q₀ f₀ c₀ k k' s' H' X' Y' j' φ : M.obj}

namespace Derived
variable {I' J' D' C' B' d m a' b' n' δ γ : M.obj}
variable (w₀ : Kit M X Y j κ ρ I J D A E F H)
include w₀

theorem Kit.cylinders (fix : ∀ n, M.mem n M.omega → M.app j n = n)
    (keys : M.Product M.omega (M.power (M.power I')) D') (old : M.Product M.omega κ I')
    (stock : M.Product M.omega ρ A') (box : M.mem (M.power (M.power I')) X)
    (bk : LayerBook M j ρ D' A' K) : Cylinders M κ ρ F K := by
  have tx := w₀.core.trans
  have up {b f} (m : M.Map f b ρ) : M.Map f b (M.app j κ) :=
    ⟨m.1,fun z hz => ⟨w₀.below _ (m.2 _ hz).1,(m.2 _ hz).2⟩⟩
  constructor
  · intro n S nw _ c
    have sub : M.sub S (M.power I') := fun t h => Calculus.row_bound old nw ((c t).mp h)
    have sx := tx _ box _ ((M.laws.power_spec _ _).mpr sub)
    obtain ⟨B,b,z⟩ := bk.pick w₀.elem keys stock nw sx sub
    have v := all_under w₀.elem w₀.core w₀.trans w₀.crit sx nw (fix _ nw) c
    exact ⟨_,b,fun t => (z t).trans (and_iff_left_of_imp (fun m => (v _).mpr (up m)))⟩
  intro i S C U iw sc last
  have nw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ iw)
  have sub : M.sub U (M.power I') := fun t h => Calculus.row_bound old nw ((last t).mp h).1
  have ux := tx _ box _ ((M.laws.power_spec _ _).mpr sub)
  obtain ⟨B,b,z⟩ := bk.pick w₀.elem keys stock nw ux sub
  have v := last_under w₀.elem w₀.core w₀.trans w₀.crit ux (w₀.pair.edge sc tx).1 iw fix last
  refine ⟨_,b,?_⟩
  intro t
  rw [z,v]
  refine and_congr_right fun m => ?_
  rw [and_iff_right (up m)]
  exact exists_congr fun a => exists_congr fun b => and_congr_right fun u =>
    and_congr_right fun h => (w₀.pair.pair w₀.sq' sc tx (pair_domain m u).2 (pair_domain m h).2).symm

end Derived
end IU13B1.Neeman

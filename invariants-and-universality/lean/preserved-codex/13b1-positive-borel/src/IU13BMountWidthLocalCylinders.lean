import IU13BMountWidthActualLast
import IU13BMountDeriveCylinder
import IU13BMountNearDuoSheetReaderLayerRead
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
open Arena.Policies.NodeCode.Witness.Near.Branch.Duo.Sheet.Reader
variable (w₀ : LocalKit M P X Y j κ ρ I J D A E F H)
include w₀

open RankSets
theorem LocalKit.cylinders (fix : ∀ n, M.mem n M.omega → M.app j n = n)
    (bk : LayerRead M X j ρ K) : Cylinders M κ ρ F K := by
  have up {b f} (m : M.Map f b ρ) : M.Map f b (M.app j κ) :=
    ⟨m.1,fun z hz => ⟨w₀.below _ (m.2 _ hz).1,(m.2 _ hz).2⟩⟩
  constructor
  · intro n S nw _ c
    have sx := actual_codes w₀.source w₀.crit nw c
    obtain ⟨B,b⟩ := bk.pick _ nw _ sx
    have z := (bk.read _ nw _ _ b).2
    have v := all_under w₀.elem w₀.source.toFiniteCore w₀.trans w₀.crit sx nw (fix _ nw) c
    exact ⟨_,b,fun t => (z t).trans (and_iff_left_of_imp (fun m => (v _).mpr (up m)))⟩
  intro i S C U iw sc last
  have nw := M.laws.infinity.1.2 _ (M.laws.infinity.1.2 _ iw)
  have ux := actual_last w₀.source w₀.crit iw (w₀.pair.edge sc).1 last
  obtain ⟨B,b⟩ := bk.pick _ nw _ ux
  have z := (bk.read _ nw _ _ b).2
  have v := last_under w₀.elem w₀.source.toFiniteCore w₀.trans w₀.crit ux (w₀.pair.edge sc).1 iw fix last
  refine ⟨_,b,?_⟩
  intro t
  rw [z,v]
  refine and_congr_right fun m => ?_
  rw [and_iff_right (up m)]
  exact exists_congr fun a => exists_congr fun b => and_congr_right fun u =>
    and_congr_right fun h => (w₀.pair.pair w₀.sq' sc (pair_domain m u).2 (pair_domain m h).2).symm


end Derived
end IU13B1.Neeman

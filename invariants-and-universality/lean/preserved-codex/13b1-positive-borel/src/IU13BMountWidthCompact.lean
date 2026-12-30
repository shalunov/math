import IU13BMountPolicyCodeMatched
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
variable {I' D' A' : M.obj}
theorem Kit.compact_complete (kit : Kit M X Y j κ ρ I J D A E F H)
    (fix : ∀ n, M.mem n M.omega → M.app j n = n)
    (keys : M.Product M.omega (M.power (M.power I')) D') (bk : LayerBook M j ρ D' A' K)
    (pool : M.mem (M.power (M.power I')) X)
    (closed : HasLists M X (M.power (M.power I')))
    (lists : HasLists M Y ρ) (v : HasLists M N κ) :
    StageComplete M N κ ρ K := by
  intro C u l _ _ _ mu ml lift
  have small : M.Map u M.omega (M.power (M.power I')) := by
    refine ⟨mu.1,fun i iw => ⟨?_,(mu.2 _ iw).2⟩⟩
    obtain ⟨B,hit,_⟩ := lift _ iw
    exact ((bk.read kit.elem keys hit).1)
  obtain ⟨b,_,m,q⟩ := kit.reflect fix keys bk (closed u small) pool (lists l ml) small ml lift
  exact ⟨b,v b m,m,q⟩
end Derived
end IU13B1.Neeman

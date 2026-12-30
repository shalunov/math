import IU13BMountWidthLocalReflect
import IU13BMountWidthLocalCylinders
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
theorem LocalKit.complete (fix : ∀ n, M.mem n M.omega → M.app j n = n)
    (bk : LayerRead M X j ρ K) (bounds : Bounds M X) (closed : HasLists M X X)
    (lists : HasLists M Y ρ) (inc : M.sub X N) :
    StageComplete M N κ ρ K := by
  intro C u l _ _ _ mu ml lift
  have mx : M.Map u M.omega X := by
    refine ⟨mu.1,fun i iw => ⟨?_,(mu.2 _ iw).2⟩⟩
    obtain ⟨B,h,_⟩ := lift _ iw
    exact (bk.read _ iw _ _ h).1
  have ux := closed _ mx
  obtain ⟨D,dx,ud,t⟩ := bounds _ ux
  have md : M.Map u M.omega D :=
    ⟨mu.1,fun _ iw => ⟨edge_mem t ud (mu.2 _ iw).2,(mu.2 _ iw).2⟩⟩
  obtain ⟨v,vx,m,q⟩ := w₀.reflect fix bk ux dx (lists _ ml) md ml lift
  exact ⟨v,inc _ vx,m,q⟩
end Derived
end IU13B1.Neeman

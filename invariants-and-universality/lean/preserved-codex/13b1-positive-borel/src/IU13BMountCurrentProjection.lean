import IU13BMountCurrentForward
import IU13BMountCurrentReverse
import IU13BMountCurrentStock
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU16410.ZFCModel.Bank13B2
open IU13B.ModelBT.Wadge IU13B.ModelBT.Wadge.Projective
open IU13B2.Dyadic IU13B2.Dyadic.Cross IU13B2.Dyadic.StemCode IU13B1.NativeProjection
open IU11121.Forcing IU11121.Extension
namespace Arena
variable {M : ZFCModel.{0}} {δ κ F d T U W P Q A B D R S π x y l r a z f g h n p w t C H : M.obj}
open IU13B1.RankClock IU13B1.NativeGstar
namespace Current
variable {Clock Γ k i j m β s u v q e Z Y L N α γ b τ φ σ θ χ : M.obj}
set_option maxRecDepth 18000
set_option maxHeartbeats 42000000

/-- The same witness works at all natural words. The reverse implication
reads actual branches, with a single coherent witness at every length. -/
theorem projection (o : M.Ordinal κ) (hd : Inaccessible M δ)
    (dk : M.mem δ κ) (tree : OrdinalGameTree M F d κ C) (grid : Grid M π)
    (packed : PackedGameTree M π C T) (clk : GStarBinaryClock M Clock)
    (abc : Alphabet M δ Γ) (stock : Tree M Clock T δ Γ S)
    (read : Read M Clock p l r) :
    (GameTreeProjects M π κ C l r → ∃ f, ∀ t, M.Map t M.omega M.omega → Through M Γ S p t f) ∧
    (∀ t f, Through M Γ S p t f → GameTreeProjects M π κ C l r) := by
  have h := same_packed_play (l := l) (r := r) o hd dk tree grid packed
  exact ⟨fun b => forward tree packed clk abc stock read (h.mpr b),
    fun _ _ b => h.mp (b.packed clk abc stock read)⟩

theorem iff_project (o : M.Ordinal κ) (hd : Inaccessible M δ)
    (dk : M.mem δ κ) (tree : OrdinalGameTree M F d κ C) (grid : Grid M π)
    (packed : PackedGameTree M π C T) (clk : GStarBinaryClock M Clock)
    (abc : Alphabet M δ Γ) (stock : Tree M Clock T δ Γ S)
    (read : Read M Clock p l r) (tm : M.Map t M.omega M.omega) :
    GameTreeProjects M π κ C l r ↔ ∃ f, Through M Γ S p t f := by
  obtain ⟨b,c⟩ := projection o hd dk tree grid packed clk abc stock read
  exact ⟨fun h => (b h).imp fun _ u => u _ tm,fun ⟨f,u⟩ => c _ f u⟩
end Current
end Arena
end IU13B1.Neeman

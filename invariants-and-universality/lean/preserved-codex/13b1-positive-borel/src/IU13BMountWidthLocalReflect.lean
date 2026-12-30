import IU13BMountWidthActualLast
import IU13BMountDeriveReflect
import IU13BMountNearDuoSheetReaderLayerRead
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
open IU16410 IU16410.ZFCModel IU13B1.Large IU13B1.Large.Emb IU13B1.Large.Emb.BisimTest
open IU13B2.Dyadic.InternalTree.Loom
namespace IU13B1.Neeman
open IU13B2.Dyadic.InternalTree IU13B2.Dyadic.InternalTree.SyntaxAll
open IU16410.ZFCModel.Bank13B2 IU13B1.RankClock
open RankSets
namespace Derived
variable {M : ZFCModel.{0}} {P H X Y n V s t i j A D E F C I K g : M.obj}
variable {κ Λ ρ σ Q L Z W U B l r u w v : M.obj}
variable {S T G J μ p q x y a z N R π α e θ β f h b c δ W' : M.obj}
set_option maxHeartbeats 20000000
open Arena.Policies.NodeCode.Witness.Near.Branch.Duo.Sheet.Reader
variable (w₀ : LocalKit M P X Y j κ ρ I J D A E F H)
include w₀

theorem LocalKit.reflect (fix : ∀ n, M.mem n M.omega → M.app j n = n)
    (bk : LayerRead M X j ρ K)
    (ux : M.mem u X) (cx : M.mem C X) (ly : M.mem l Y)
    (mu : M.Map u M.omega C) (ml : M.Map l M.omega ρ)
    (lift : ∀ n, M.mem n M.omega → ∃ B, M.atPair K (M.ordered n (M.app u n)) B ∧ PrefixIn M ρ l n B) :
    ∃ v, M.mem v X ∧ M.Map v M.omega κ ∧ ∀ n, M.mem n M.omega → PrefixIn M κ v n (M.app u n) := by
  have tx := w₀.source.toFiniteCore.trans
  have e := w₀.elem
  have ty := w₀.trans
  have up {b f} (m : M.Map f b ρ) : M.Map f b (M.app j κ) :=
    ⟨m.1,fun z hz => ⟨w₀.below _ (m.2 _ hz).1,(m.2 _ hz).2⟩⟩
  have r := elementary_literal_map_image e tx ty w₀.source.toFiniteCore.nat cx ux mu
  rw [image_omega e tx ty w₀.source.toFiniteCore.nat] at r
  refine (realize_iff w₀.source.toFiniteCore w₀.crit ux cx mu).mp
    ((meet_transfer e w₀.source.toFiniteCore ty w₀.crit ux).mpr
      ((realize_iff (w₀.source.toFiniteCore.up e ty) (e.1.2 _ w₀.crit).1 (e.1.2 _ ux).1 (e.1.2 _ cx).1 r).mpr
        ⟨l,ly,up ml,?_⟩))
  intro n nw
  obtain ⟨B,h,t,t₀,t₁,t₂⟩ := lift n nw
  have eq := elementary_atPair_image e tx ty ux (tx _ w₀.source.toFiniteCore.nat _ nw)
    (tx _ cx _ (mu.2 _ nw).1) (mu.2 _ nw).2
  rw [fix _ nw] at eq
  rw [map_at r eq]
  exact ⟨t,up t₀,t₁,(((bk.read n nw _ _ h).2 _).mp t₂).2⟩


end Derived
end IU13B1.Neeman

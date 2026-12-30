import IU13BMountDeriveSameTower
import RelaySelectedChosenIssuerNative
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
open IU13B1.RankClock
variable {Signed Ambient Wr : M.obj}

theorem Selected.predecessor
    (s : Selected M Ambient δ W θ κ ρ Signed L B K R Y j E F H)
    (a : Inaccessible M δ) (v : levels M δ W) (cf : M.Cofinality θ θ)
    (dt : M.mem δ θ) (kd : M.mem κ δ) (k : Inaccessible M κ)
    (kr : M.mem κ ρ) (rd : M.mem ρ δ)
    (ax : M.mem A (M.app W δ)) (tr : M.isTrans A) (a₀ : M.mem b A) :
    ∃ I O N D P Z L' J Q S T C B' f,
      SelectedOriginal M (M.app W δ) Signed κ ρ θ A R Y j I O N D P Z L' J Q S T C B' f :=
  actual_selected_chosen_issuer a v kd k.2.1 kr rd cf.1.1 dt s.height s.trans s.arrow
    s.fixed s.jump s.inside s.agreement ax tr a₀

theorem Selected.initial
    (s : Selected M Ambient δ W θ κ ρ Signed L B K R Y j E F H)
    (a : Inaccessible M δ) (v : levels M δ W) (cf : M.Cofinality θ θ)
    (dt : M.mem δ θ) (kd : M.mem κ δ) (k : Inaccessible M κ)
    (kr : M.mem κ ρ) (rd : M.mem ρ δ) :
    ∃ I O N D P Z L' J Q S T C B' f,
      SelectedOriginal M (M.app W δ) Signed κ ρ θ (M.app W κ) R Y j I O N D P Z L' J Q S T C B' f := by
  have ax : M.mem (M.app W κ) (M.app W δ) :=
    (v.2 _ (at_top _ _) _).mpr ⟨_,kd,fun _ h => h⟩
  exact s.predecessor a v cf dt kd k kr rd ax (v.trans a.1.1 (below_top kd))
    (v.ordinals a.1.1 (below_top kd) _ k.2.1)

end Derived
end IU13B1.Neeman

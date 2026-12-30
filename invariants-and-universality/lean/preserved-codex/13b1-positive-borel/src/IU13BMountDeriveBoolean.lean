import IU13BMountDeriveKit
import IU13BMountDeriveSelect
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

theorem Kit.display (p : Shape) (sx : M.mem S X) (ux : M.mem U X)
    (pass : ∀ t, Within M ρ t → (p.test M (M.app j S) (M.app j U) t ↔ p.test M B C t)) :
    Lift3 M κ ρ H (p.test M S U) (p.test M B C) := by
  obtain ⟨V,v,read⟩ := select_shape p S U w₀.sq w₀.tri
  have z := (M.laws.power_spec _ _).mpr v
  have pair := (w₀.row.map.2 _ z).2
  have tx := w₀.core.trans
  have law := under_shape w₀.elem w₀.core w₀.trans w₀.crit (tx _ w₀.row.bound _ z) sx ux p read
  exact ⟨_,_,pair,read,fun t h => (w₀.row.row w₀.sq' w₀.tri' pair tx h).trans
    ((law _ (fun i => w₀.below _ (h i))).trans (pass _ h))⟩

theorem Kit.boolean : Cube M κ ρ E F H := by
  have tx := w₀.core.trans
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro S C sc none t h
    have z := under_void w₀.elem w₀.core w₀.trans w₀.crit (w₀.row.edge sc tx).1 none
    exact fun hit => z _ (fun i => w₀.below _ (h i)) ((w₀.row.row w₀.sq' w₀.tri' sc tx h).mp hit)
  · intro S C sc
    have sx := (w₀.row.edge sc tx).1
    exact w₀.display (B := C) (C := C) .negative sx sx
      (fun _ h => not_congr (w₀.row.row w₀.sq' w₀.tri' sc tx h).symm)
  · intro S C U V sc uv
    exact w₀.display (B := C) (C := V) .joint (w₀.row.edge sc tx).1 (w₀.row.edge uv tx).1
      (fun _ h => and_congr (w₀.row.row w₀.sq' w₀.tri' sc tx h).symm
        (w₀.row.row w₀.sq' w₀.tri' uv tx h).symm)
  · intro S C sc i
    have z := w₀.unary.edge sc tx
    exact w₀.display (B := C) (C := C) (.unary i) z.1 z.1 (fun _ h => (z.2 _ (h i)).symm)
  · intro S C sc i k
    have sx := (w₀.pair.edge sc tx).1
    exact w₀.display (B := C) (C := C) (.binary i k) sx sx
      (fun _ h => (w₀.pair.pair w₀.sq' sc tx (h i) (h k)).symm)

theorem Kit.full : M.atPair E κ ρ := by
  have v : M.sub κ κ := fun _ l => l
  have eq := M.laws.ext (M.app E κ) ρ (fun i =>
    (w₀.unary.read κ i v).trans (and_iff_left_of_imp (w₀.below i)))
  exact eq ▸ (w₀.unary.map.2 _ ((M.laws.power_spec _ _).mpr v)).2

end Derived
end IU13B1.Neeman

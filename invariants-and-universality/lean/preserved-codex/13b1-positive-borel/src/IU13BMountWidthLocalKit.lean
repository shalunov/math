import IU13BMountWidthLocalShape
import IU13BMountNearDuoSheetReaderSliceEntry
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

structure LocalKit (M : ZFCModel.{0}) (P X Y j κ ρ I J D A E F H : M.obj) : Prop where
  source : Local M X
  elem : Elementary M X Y j
  trans : M.isTrans Y
  crit : M.mem κ X
  square : M.mem I X
  cube : M.mem D X
  small : M.isTrans κ
  big : M.isTrans ρ
  below : M.sub ρ (M.app j κ)
  sq : M.Product κ κ I
  sq' : M.Product ρ ρ J
  tri : M.Product I κ D
  tri' : M.Product J ρ A
  unary : SliceTable M X P j κ ρ E
  pair : SliceTable M X P j I J F
  row : SliceTable M X P j D A H

variable (w₀ : LocalKit M P X Y j κ ρ I J D A E F H)
include w₀

theorem LocalKit.display (p : Shape) (sx : M.mem S X) (ux : M.mem U X)
    (pass : ∀ t, Within M ρ t → (p.test M (M.app j S) (M.app j U) t ↔ p.test M B C t)) :
    Lift3 M κ ρ H (p.test M S U) (p.test M B C) := by
  obtain ⟨V,vx,v,read⟩ := local_shape p w₀.source w₀.crit w₀.cube sx ux w₀.sq w₀.tri
  have pair := w₀.row.apply vx v
  have law := under_shape w₀.elem w₀.source.toFiniteCore w₀.trans w₀.crit vx sx ux p read
  exact ⟨_,_,pair,read,fun t h => (w₀.row.row w₀.sq' w₀.tri' pair h).trans
    ((law _ (fun i => w₀.below _ (h i))).trans (pass _ h))⟩

theorem LocalKit.boolean : Cube M κ ρ E F H := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro S C sc none t h
    have z := under_void w₀.elem w₀.source.toFiniteCore w₀.trans w₀.crit (w₀.row.edge sc).1 none
    exact fun hit => z _ (fun i => w₀.below _ (h i)) ((w₀.row.row w₀.sq' w₀.tri' sc h).mp hit)
  · intro S C sc
    have sx := (w₀.row.edge sc).1
    exact w₀.display (B := C) (C := C) .negative sx sx
      (fun _ h => not_congr (w₀.row.row w₀.sq' w₀.tri' sc h).symm)
  · intro S C U V sc uv
    exact w₀.display (B := C) (C := V) .joint (w₀.row.edge sc).1 (w₀.row.edge uv).1
      (fun _ h => and_congr (w₀.row.row w₀.sq' w₀.tri' sc h).symm
        (w₀.row.row w₀.sq' w₀.tri' uv h).symm)
  · intro S C sc i
    have z := w₀.unary.edge sc
    exact w₀.display (B := C) (C := C) (.unary i) z.1 z.1 (fun _ h => (z.2 _ (h i)).symm)
  · intro S C sc i k
    have sx := (w₀.pair.edge sc).1
    exact w₀.display (B := C) (C := C) (.binary i k) sx sx
      (fun _ h => (w₀.pair.pair w₀.sq' sc (h i) (h k)).symm)


end Derived
end IU13B1.Neeman

import GreedyLevels16410
import OrderIso16410
/-! Restrictions of the uniformly defined level enumerations give actual
constructible ordinal isomorphisms. -/
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true
noncomputable section
namespace IU16410.Construct
open ZFCModel Test
variable {M : ZFCModel.{0}}

theorem IWOrder.on_subset {A B r : M.obj} (w : IWOrder M B r) (s : M.sub A B) :
    IWOrder M A r :=
  ⟨fun _ m => w.1 _ (s _ m),fun _ _ _ i j k => w.2.1 _ _ _ (s _ i) (s _ j) (s _ k),
    fun _ _ i j => w.2.2.1 _ _ (s _ i) (s _ j),
    fun S h b => w.2.2.2 S h (fun _ m => s _ (b _ m))⟩

theorem wellorder_level (M : ZFCModel.{0}) (a : M.obj) (o : M.Ordinal a) :
    ∃ r, InL M r ∧ IWOrder M (L M a) r := by
  obtain ⟨rel,_,h⟩ := GreedyOrder.literal_order M
  obtain ⟨r,w,_⟩ := h ⟨_,inL_ordinal o⟩ o
  exact ⟨r.val,r.2,w⟩

theorem stage_choice (M : ZFCModel.{0}) (x : Obj M) :
    ∃ i : Obj M, M.Ordinal i.val ∧ equiL M x.val i.val := by
  obtain ⟨a,o,m⟩ := x.2
  obtain ⟨r,h,w⟩ := wellorder_level M a o
  exact wellorder_iso_inner x.2 h (w.on_subset (L_trans o x.val m))

end IU16410.Construct

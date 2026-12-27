import IU13BWDecode
import IU13BEmbLevelsTotal
import IU13BEmbImage

/-! Make room for the entire ground name hierarchy as a parameter,
at an arbitrarily high actual rank. -/
namespace IU13B1.Large
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Reflection
universe u
variable {M : ZFCModel.{u}} {δ θ H V A B C X N j κ l β x y z : M.obj}

def room (M : ZFCModel.{u}) (δ θ : M.obj) :=
  ∃ c b a, M.mem c θ ∧ M.mem b c ∧ M.mem a b ∧ M.mem δ a

theorem room.above (o : M.Ordinal θ) (d : M.mem δ θ) :
    ∃ t, M.Ordinal t ∧ M.mem θ t ∧ room M δ t := by
  let b := M.succ θ
  let c := M.succ b
  have a : M.mem θ b := at_top _ _
  have u : M.mem θ c := below_top a
  exact ⟨M.succ c,next_ordinal (next_ordinal (next_ordinal o)),below_top u,
    c,b,θ,at_top _ _,at_top _ _,a,d⟩

theorem room.first (r : room M δ θ) (o : M.Ordinal θ) : M.mem δ θ := by
  obtain ⟨c,b,a,w,t,u,d⟩ := r
  exact o.1 _ (o.1 _ (o.1 _ w _ t) _ u) _ d

theorem room.graph_mem (r : room M δ θ) (o : M.Ordinal θ)
    (h : levels M θ H) (v : levels M δ V) : M.mem V (M.app H θ) := by
  have d := r.first o
  obtain ⟨c,b,a,w,t,u,p⟩ := r
  have bt := o.1 _ w _ t
  have ah := below_top (o.1 _ bt _ u)
  obtain ⟨_,m⟩ := v.1
  refine (h.2 _ (at_top _ _) _).mpr ⟨_,w,?_⟩
  intro z hz
  obtain ⟨i,hi,rfl⟩ := m.1 _ hz
  have ia : M.mem i a := ((M.mem_succ _ _).mp hi).elim
    (fun f => (ordinal_le o ah).1 _ p _ f) (fun f => f.symm ▸ p)
  rw [← h.agree v o (below_top d) hi]
  exact Emb.ordered_at h (below_top bt) (below_top w) u t
    (h.ordinals o ah _ ia) (Emb.level_mem h ah ia)

end IU13B1.Large

import IU632Sparse
import IU632Uniform
import IU632Blocks
import IU632Color

/-! The arbitrary-model tree and coloring theorems, using only internal AD. -/
open IU16410 IU823FO IU823FO.TraceP
noncomputable section
namespace InvariantsUniversality.Chapter6.InternalJ
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

theorem full_tree (ad : AD M) {s : M.obj} (h : full M.mem s (quot M)) :
    ContainsTree (M:=M) (M.sUnion s) := by
  obtain ⟨R,hr,hs⟩ := lift_relation h
  obtain ⟨t,ht⟩ := lift_game ad hr
  obtain ⟨H,d,c,e,u⟩ := sparse_reduction hr ht
  apply blocks d c e (tail_refine d c e)
  intro r
  obtain ⟨x,hx⟩ := u r
  exact lift_mem hs x (H r) hx

theorem chan_meehan_orbits (ad : AD M) :
    hits M.mem (quot M) (fun c => M.mem c (space M)) := by
  obtain ⟨g,hg,h⟩ := tree_color M
  exact ⟨g,hg,fun s hs => h s hs.1 (full_tree ad hs)⟩

end InvariantsUniversality.Chapter6.InternalJ

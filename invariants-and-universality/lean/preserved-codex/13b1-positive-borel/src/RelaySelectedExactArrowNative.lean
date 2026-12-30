import RelaySelectedMappedNative
import RelaySelectedArrowIdentityNative
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
open IU16410 IU16410.ZFCModel IU16410.ZFCModel.Bank13B2 IU13B1.Large
namespace IU13B2.Dyadic.InternalTree.Loom.RankSets
variable {M : ZFCModel.{0}}

/-- Identify the copied diagonal on the whole image domain. -/
theorem actual_selected_exact_arrow
    {δ W η R' p H κ ℓ θ A R Y j I O N D P F L J Q S T C B f D' P' F' L' J' Q' S' U C' B' k f' c : M.obj}
    (h : Inaccessible M δ) (v : levels M δ W)
    (h' : Inaccessible M η) (v' : levels M η R')
    (pre : Elementary M (M.app W δ) (M.app R' η) p)
    (ax : M.mem A (M.app W δ)) (a0 : ∃ b, M.mem b A)
    (orig : SelectedOriginal M (M.app W δ) H κ ℓ θ A R Y j I O N D P F L J Q S T C B f)
    (copy : SelectedMapped M (M.app R' η) κ ℓ A p I O N D P F L J Q S T B f
      D' P' F' L' J' Q' S' U C' B' k f' c) :
    Elementary M (M.app p A) U (M.app p f) ∧
      ∀ x, M.mem x A → M.app c x = M.app (M.app p f) (M.app p x) := by
  have tw := v.trans h.1.1 (at_top _ _)
  have tr := v'.trans h'.1.1 (at_top _ _)
  obtain ⟨b,ba⟩ := a0
  have image x (xa : M.mem x A) := (pre.mem_iff (tw _ ax _ xa) ax).mpr xa
  obtain ⟨g,eg,read⟩ := actual_selected_diagonal tr ⟨_,image _ ba⟩ copy.seeds copy.diagram copy.mount
  have base := orig.seeds.coordinates.start
  have eq := read _ base
  rw [copy.domains _ base,copy.charts _ base,copy.quotients _ base] at eq
  have row := (copy.diagram.rows _ base).2
  rw [copy.domains _ base,copy.stocks _ base,copy.models _ base,copy.quotients _ base] at row
  have d := orig.diagrams
  have ge := actual_selected_diagonal_image h v pre tr
    (orig.seeds.coordinates.domains.2 _ base).1 ax (d.stocks.2 _ base).1
    (d.models.2 _ base).1 orig.small (d.quotients.2 _ base).1 (orig.mount.stage _ base).1.map
    orig.arrow.1 (d.rows _ base).2 (orig.constants _ base) row eg.1 eq copy.sub
  subst g
  refine ⟨eg,?_⟩
  intro x xa
  have fx := rank_map_mem h v ax orig.small orig.arrow.1
  have val := elementary_atPair_image pre tw tr fx (tw _ ax _ xa)
    (tw _ orig.small _ (orig.arrow.1.2 _ xa).1) (orig.arrow.1.2 _ xa).2
  exact (copy.input _ xa).trans (map_at eg.1 val).symm

end IU13B2.Dyadic.InternalTree.Loom.RankSets

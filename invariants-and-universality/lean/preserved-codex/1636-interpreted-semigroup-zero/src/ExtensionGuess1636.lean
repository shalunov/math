import ExtensionLadders1636

/-! One actual interpreted matrix works simultaneously for all clubs. -/
noncomputable section
namespace IU.Model1636.Extension
open Cardinal EastonBV EastonBV.Name IU1632 DeltaCount
open scoped Classical
variable {A : Type} [CompleteBooleanAlgebra A] (U : Ultra A)

def RowInside {U : Ultra A} (G i Y C : Obj U) := ∀ j ∈ Y, ∃ a ∈ C, Entry G i j a
def hitB (G C i j : Name A) := ⨆ a, mem a C ⊓ atB G i j a
def rowB (G C i : Name A) := ⨅ j : Stage nu, hitB G C i (tag j)
theorem hit_stable (G C i : Name A) : Stable (hitB G C i) :=
  Stable.any fun _ => (Stable.const _).and (fun _ _ =>
    member (paired (paired reflN inf_le_left) reflN) inf_le_right)
theorem row_stable (G C : Name A) : Stable (rowB G C) :=
  Stable.all fun _ => Stable.any fun _ => (Stable.const _).and (fun _ _ =>
    member (paired (paired inf_le_left reflN) reflN) inf_le_right)
theorem row_iff (G C i : Name A) :
    RowInside (obj U G) (obj U i) (card U nu) (obj U C) ↔ U.holds (rowB G C i) := by
  unfold RowInside
  refine all_stage U nu (hit_stable G C i) fun j => ?_
  refine ex_iff U ((Stable.inside C).and (stable_edge₂ G i j)) fun a => ?_
  rw [mem_obj,entry_iff,both]

def Guessing (U : Ultra A) :=
  ∃ G, LadderMatrix G (card U lam) (card U nu) ∧
    ∀ C, Club (card U lam) C → ∃ i ∈ card U lam, RowInside G i (card U nu) C

theorem guessing {L : Hosts.Ladder} (h : GuessTruth A L) : Guessing U := by
  refine ⟨_,ladder_matrix U L,fun C hc => ?_⟩
  obtain ⟨c,rfl⟩ := onto U C
  refine (some_stage U lam (row_stable _ _) (row_iff U _ _)).mpr
    (U.up ((h c).trans ?_) (club_value U c hc))
  exact iSup_mono fun i => iInf_mono fun j => le_iSup_of_le (place L (i,j))
    (le_inf le_rfl (zip_one key (place L) (i,j) _ _ reflN reflN))
end IU.Model1636.Extension

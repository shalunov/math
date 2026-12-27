import IU881ShiftGraph
/-! The exact lift. Both laws are realized by the same internal graph
on vectors, leaving the outer point unchanged on the product. -/
open IU16410 IU823FO Classical
noncomputable section
namespace IU881.Shift
universe u
variable {M : Model.{u}}
set_option maxHeartbeats 2400000
set_option maxRecDepth 4000

variable {Γ : Type u} {A : Ctx M Γ} {f g h : Γ → M.obj}
  {r s : Γ → Real M} {i j : Γ → N M}
variable {P Q R X Y O t w u v : M.obj} {k n m l : N M}

variable {I J a b σ : M.obj}

theorem shifted_law (ia : lists M I a) (jb : lists M J b)
    (g : Maps M J I σ)
    (inj : ∀ j k, M.mem j J → M.mem k J → read M σ j = read M σ k → j = k)
    (h : ∀ j, M.mem j J → TLe (view M (read M a (read M σ j))) (view M (read M b j))) :
    let F := shiftGraph M I J b σ
    Maps M (vectors M I) (vectors M J) F ∧
    (∀ B, M.sub B (vectors M J) →
      (M.mem B (coins M J b) ↔ M.mem (pull M (vectors M I) F B) (coins M I a))) ∧
    Maps M (source M I) (source M J) (keepFirst M I F) ∧
    ∀ B, M.sub B (source M J) →
      (M.mem B (outer M J b) ↔
       M.mem (pull M (source M I) (keepFirst M I F) B) (outer M I a)) := by
  have r := row_partial ia jb g inj
  have e := shift_maps g b
  refine ⟨e,fun B hB => ?_,keep_maps e,fun B hB => ?_⟩
  · rw [mem_coins,mem_coins,and_iff_right hB,and_iff_right (pull_sub _ _ _)]
    symm
    apply fair_transport r
    intro x y w
    rw [mem_pull,and_iff_right (vector_in _ _ _),shift_rel g h w]
  · rw [mem_outer,mem_outer,and_iff_right hB,and_iff_right (pull_sub _ _ _)]
    apply cone_congr
    intro d hd
    symm
    apply fair_transport r
    intro x y w
    rw [mem_pull,and_iff_right (in_cross hd (vector_in _ _ _)),
      keep_read _ hd (vector_in _ _ _),shift_rel g h w]

theorem matched_realization (ia : lists M I a) (jb : lists M J b)
    (h : hasMatching M I a J b) :
    RK M (vectors M J) (coins M J b) (vectors M I) (coins M I a) ∧
    RK M (source M J) (outer M J b) (source M I) (outer M I a) := by
  obtain ⟨σ,g,i,l⟩ := h
  obtain ⟨u,v,t⟩ := shifted_law ia jb g i l
  exact ⟨⟨_,u,v⟩,⟨_,t⟩⟩

theorem no_failed_lift (ia : lists M I a) (jb : lists M J b) :
    ¬ failedLift M I a J b := by
  rintro ⟨h,c⟩
  obtain ⟨F,g,e⟩ := (matched_realization ia jb h).1
  obtain ⟨B,hB,no⟩ := c F g
  exact no (e B hB)

theorem matched_cancellation (ia : lists M I a) (jb : lists M J b)
    (h : hasMatching M I a J b) : cancellation M I a J b := by
  obtain ⟨p,q⟩ := matched_realization ia jb h
  exact iff_of_true q p

def missing (M : Model.{u}) :=
  ∃ I a J b, lists M I a ∧ lists M J b ∧ I ≠ M.empty ∧ J ≠ M.empty ∧
    unmatched M I a J b

theorem necessary_failure (M : Model.{u}) (bad : ¬ Printed M) :
    AD M ∧ ¬ Fair M (fun _ => False) ∧ (missing M ∨ BadSections M ∨ BadSlice M) := by
  obtain ⟨ad,pr,h|h⟩ := counterexample_reduction M bad
  · obtain ⟨I,a,J,b,ia,jb,u,v,w⟩ := h
    exact ⟨ad,pr,.inl ⟨I,a,J,b,ia,jb,u,v,w.resolve_right (no_failed_lift ia jb)⟩⟩
  · exact ⟨ad,pr,.inr h⟩

end IU881.Shift

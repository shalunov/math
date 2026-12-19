module
public import Reduce12
@[expose] public section
noncomputable section
open Set Polynomial
namespace EAC.ResultI.Count.HP.Path.RealSigns
variable {α : Type} {u v : α × ℝ → ℝ}

theorem index_query (x : α) {p q : ℝ[X]} (hp : ∀ t, u (x,t) = p.eval t)
    (hq : ∀ t, v (x,t) = q.eval t) {n : ℝ}
    (h : Index (ratio (derivative p * q) p) n) : n = query u v x := by
  by_cases hz : p = 0
  · subst p
    have hi : n = 0 := by
      apply Index.unique_zero
      rwa [show ratio (derivative (0:ℝ[X]) * q) 0 = fun _ => 0 by funext t; simp [ratio]] at h
    have he : {t | u (x,t) = 0} = univ := by ext t; simp [hp]
    have hem : roots u x = ∅ := by simp [roots,he,Set.infinite_univ]
    rw [hi,query,hem,Finset.sum_empty]
  have hf : {t | u (x,t) = 0}.Finite := by
    simpa only [hp,IsRoot] using finite_setOfPred_isRoot hz
  have hs (t : ℝ) : t ∈ roots u x ↔ p.IsRoot t := by
    rw [roots,dite_eq_left hf]
    simp [hp,IsRoot]
  simpa only [query,hq] using tally hz hs h

/-- Exact uniform query of Pass 11, including the empty sum on a zero fiber. -/
theorem tarski_query : TarskiQuery := by
  intro α A u v hu hv
  obtain ⟨p,hp,ep⟩ := present hu
  obtain ⟨q,hq,eq⟩ := present hv
  obtain ⟨d,hd⟩ := hp.bd
  obtain ⟨s,hs,hi⟩ := index_step _ _ (hp.diff.mul hq) hp d
  have e : s = query u v := funext fun x => index_query x (ep x) (eq x) (hi x (hd x))
  exact e ▸ hs
end EAC.ResultI.Count.HP.Path.RealSigns

namespace EAC.ResultI.Count.HP.Path

theorem graph_signs : GraphSigns := signs_of_query RealSigns.tarski_query

theorem period_signs : PeriodSigns := signs_of_plane graph_signs

theorem parent12 (charts : ChartInput) : ¬Geo.Parent9 := parent11 charts graph_signs

theorem conditional12 (charts : ChartInput) (sp : RelativeGeometry) (win : StrictGeometry) :
    Target := conditional11 charts graph_signs sp win

end EAC.ResultI.Count.HP.Path
end

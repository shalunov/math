import IU1077RoutePropagation
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

namespace IU1077.Cap.Development.Incidence.Sewing.Pattern
variable {G : Type} [Group G] {f : E →* G} {x : Node f} {r : List (Dart f)}
variable {P : PreDiagram f x r} (D : Pattern P)
noncomputable section

theorem site_visited (a : D.Address) : ∃! s : D.Survivor, D.site a ∈ D.routeOcc s := by
  obtain ⟨s,h,_⟩ := D.pair_orientation a
  have hm : D.site a ∈ D.routeOcc s := by
    rcases h with h|h
    · rw [h]; exact D.route_start s
    rw [h]; exact D.route_finish s
  exact ⟨s,hm,fun _ he => D.common_occurrence he hm⟩

def unusedOcc : Set D.Occ := (⋃ s : D.Survivor, {i | i ∈ D.routeOcc s})ᶜ

theorem unused_iff (i : D.Occ) : i ∈ D.unusedOcc ↔ ∀ s : D.Survivor, i ∉ D.routeOcc s := by
  simp only [unusedOcc,Set.mem_compl_iff,Set.mem_iUnion,Set.mem_ofPred_eq,not_exists]

theorem unused_stem {i : D.Occ} (hi : i ∈ D.unusedOcc) : D.StemOcc i := by
  rcases D.stem_or_site i with h|⟨a,rfl⟩
  · exact h
  obtain ⟨s,hs,_⟩ := D.site_visited a
  exact ((D.unused_iff _).mp hi s hs).elim

theorem unused_stroke {i j : D.Occ} {c : Hue} (e : D.Stroke c i j) :
    i ∈ D.unusedOcc ↔ j ∈ D.unusedOcc := by
  rw [D.unused_iff,D.unused_iff]
  exact forall_congr' (fun s => not_congr (D.route_step_iff s e))

theorem unused_neighbor {i : D.Occ} (hi : i ∈ D.unusedOcc) (c : Hue) :
    ∃! j : D.Occ, D.Stroke c i j ∧ j ∈ D.unusedOcc := by
  have ex : ∃ j, D.Stroke c i j := by
    cases c with
    | raw => exact (D.raw_total i).exists
    | bank => exact ((D.bank_degree i).mpr (D.unused_stem hi)).exists
  obtain ⟨j,e⟩ := ex
  exact ⟨j,⟨e,(D.unused_stroke e).mp hi⟩,fun _ h => h.1.unique e⟩

theorem unused_readback (i : D.Occ) (hi : i ∈ D.unusedOcc) :
    D.StemOcc i ∧ (∀ c : Hue, ∃! j, D.Stroke c i j ∧ j ∈ D.unusedOcc) ∧
    ∃ j k : D.Occ, D.port j = mate (D.port i) ∧ D.bankMate i = some k ∧
      j ∈ D.unusedOcc ∧ k ∈ D.unusedOcc ∧ (Hue.raw,j) ≠ (Hue.bank,k) := by
  obtain ⟨j,⟨hj,hu⟩,_⟩ := D.unused_neighbor hi .raw
  obtain ⟨k,⟨hk,hv⟩,_⟩ := D.unused_neighbor hi .bank
  exact ⟨D.unused_stem hi,D.unused_neighbor hi,j,k,hj,(D.bank_some _ _).mpr hk,hu,hv,
    fun e => by cases e⟩

theorem no_survivors (h : IsEmpty D.Address) :
    IsEmpty D.Survivor ∧ D.unusedOcc = Set.univ := by
  have hs : IsEmpty D.Survivor := ⟨fun s => h.false s.val⟩
  refine ⟨hs,Set.eq_univ_of_forall fun i => (D.unused_iff i).mpr ?_⟩
  intro s
  exact (hs.false s).elim

end
end IU1077.Cap.Development.Incidence.Sewing.Pattern

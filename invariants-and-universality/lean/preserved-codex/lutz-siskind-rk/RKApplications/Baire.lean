import IUPrintedDegreeLaws855Fused

/-!
# Lutz–Siskind Question 5, Baire case

The category law is nonprincipal for every fixed join parameter.
At the computable zero tape it is exactly the law of the raw degree.
-/

namespace InvariantsUniversality.InvariantChoice.LutzSiskind

open Set Function Filter Topology
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.EventualIdealMembership (actual_turing_join)
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.Chapter8.MissingMass (split_join)
open InvariantsUniversality.InvariantChoice.ConeDichotomy
open InvariantsUniversality.InvariantChoice.TranslatedObstruction (translatedDraw Reducible Nonprincipal)
open InvariantsUniversality.InvariantChoice.DisjointPredecessors

private theorem tape_singleton_meagre (x : Tape) : IsMeagre ({x} : Set Tape) := by
  apply IsNowhereDense.isMeagre
  change interior (closure ({x} : Set Tape)) = ∅
  rw [isClosed_singleton.closure_eq]
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro y hy
  have e : y = x := Set.mem_singleton_iff.mp (interior_subset hy)
  subst y
  obtain ⟨I, hI⟩ := exists_finset_piecewise_mem_of_mem_nhds
    (mem_interior_iff_mem_nhds.mp hy) (fun n => !(x n))
  obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset I
  have he : I.piecewise x (fun i => !(x i)) = x := hI
  have bad := congrFun he n
  simp [hn] at bad

theorem translatedDraw_singleton_countable (a : Tape) (d : Degree) :
    (translatedDraw a ⁻¹' {d}).Countable := by
  let J (r : Tape) := InvariantsUniversality.Chapter8.MissingMass.join (a, r)
  have inj : Injective J := by
    intro r s h
    exact congrArg Prod.snd ((split_join (a, r)).symm.trans
      ((congrArg InvariantsUniversality.Chapter8.MissingMass.split h).trans (split_join (a, s))))
  exact (actualDegree_fibres_countable d).preimage inj

theorem baireDegreeLaw_nonprincipal (ad : NaturalAD) (a : Tape) :
    Nonprincipal (baireDegreeLaw ad a) := by
  intro d h
  unfold baireDegreeLaw at h
  rw [categoryImage_mem] at h
  have hres : translatedDraw a ⁻¹' {d} ∈ residual Tape := h
  apply not_isMeagre_of_mem_residual hres
  have hm := isMeagre_biUnion (translatedDraw_singleton_countable a d)
    (f := fun x => ({x} : Set Tape)) (fun x _ => tape_singleton_meagre x)
  exact hm.mono (fun x hx => mem_iUnion₂.mpr ⟨x, hx, Set.mem_singleton x⟩)

/-- The parameterized category degree law is never a pushforward of Martin measure. -/
theorem question5_baire (ad : FullHistoryNaturalAD) (a : Tape) :
    ¬ Reducible (baireDegreeLaw (naturalAD_of_fullHistory ad) a)
      (martin (actualConeGames_of_fullHistoryAD ad)) := by
  intro h
  exact (printed_disjoint_predecessors_8_5_5 ad a).1
    ⟨_, baireDegreeLaw_nonprincipal _ a, ⟨id, Ultrafilter.map_id _⟩, h⟩

/-- Joining the computable zero tape leaves the actual degree unchanged. -/
theorem baire_zero_mem (ad : NaturalAD) (A : Set Degree) :
    A ∈ baireDegreeLaw ad (fun _ => false) ↔ actualDegree ⁻¹' A ∈ residual Tape := by
  have eq : translatedDraw (fun _ => false) = actualDegree := by
    funext r
    apply (actualDegree_eq_iff _ _).mpr
    have hzero : ActualTuringLe (fun _ => false) r :=
      Nat.RecursiveIn.zero
    exact ⟨actual_turing_join hzero (ActualTuringLe.refl r), join_tape_right_reducible _ _⟩
  unfold baireDegreeLaw
  rw [categoryImage_mem]
  change translatedDraw (fun _ => false) ⁻¹' A ∈ residual Tape ↔ _
  rw [eq]

/-- No degree map realizes the unparameterized Baire law on all sets of degrees. -/
theorem question5_baire_raw (ad : FullHistoryNaturalAD) :
    let M := martin (actualConeGames_of_fullHistoryAD ad)
    ¬ ∃ F : DegreeMap, ∀ A : Set Degree,
      A ∈ M.map F ↔ actualDegree ⁻¹' A ∈ residual Tape := by
  intro M
  rintro ⟨F, hF⟩
  apply question5_baire ad (fun _ => false)
  refine ⟨F, Ultrafilter.coe_injective (Filter.ext fun A => ?_)⟩
  exact (hF A).trans (baire_zero_mem _ A).symm

end InvariantsUniversality.InvariantChoice.LutzSiskind

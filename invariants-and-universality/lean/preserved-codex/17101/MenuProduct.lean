import Menu
import ProductMetric

/-!
Finite menus of exact contractions give one compact host. Each level carries the finite
sup metric and each map into a single slot is padded with the identity elsewhere.
-/

namespace IU17101

open InvariantsUniversality.LCLower

/-- A finite product of compact metric groups receives each factor isometrically. -/
theorem finite_product_host {I : Type} [Fintype I] (F : I → MG)
    [∀ i, CompactSpace (F i)] :
    ∃ K : MG, CompactSpace K ∧ ∀ i, Receives K (F i) := by
  classical
  have he : Eligible (∀ i, F i) := by
    refine ⟨inferInstance, inferInstance, inferInstance, ?_, ?_, ?_⟩
    · intro x y
      exact (dist_pi_le_iff zero_le_one).mpr fun i => (F i).eligible.bounded _ _
    · intro a x y
      exact (Isometry.piMap (fun i (u : F i) => a i * u)
        (fun i => isometry_iff_dist_eq.mpr ((F i).eligible.left (a i)))).dist_eq x y
    · intro a x y
      exact (Isometry.piMap (fun i (u : F i) => u * a i)
        (fun i => isometry_iff_dist_eq.mpr ((F i).eligible.right (a i)))).dist_eq x y
  refine ⟨⟨(∀ i, F i), inferInstance, inferInstance, he⟩,
    (inferInstance : CompactSpace (∀ i, F i)), ?_⟩
  intro i
  refine ⟨MonoidHom.mulSingle (fun j => (F j).carrier) i, isometry_iff_dist_eq.mpr ?_⟩
  intro x y
  change dist (Pi.mulSingle i x : ∀ j, F j) (Pi.mulSingle i y) = dist x y
  apply le_antisymm
  · refine (dist_pi_le_iff dist_nonneg).mpr fun j => ?_
    by_cases h : j = i
    · subst j
      simp
    · simp only [Pi.mulSingle_eq_of_ne h, dist_self, dist_nonneg]
  · simpa only [Pi.mulSingle_eq_same] using
      (dist_le_pi_dist (Pi.mulSingle i x : ∀ j, F j) (Pi.mulSingle i y) i)

/-- Combine a finite menu into one target without changing its loss. -/
theorem level_of_menus {C : Set MG} (hm : FiniteMenus C) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : MG, CompactSpace K ∧ ∀ G ∈ C, Contracts ε K G := by
  obtain ⟨T, hT⟩ := hm ε hε
  let e := T.equivFin
  let F (i : Fin T.card) := (e.symm i).val.val
  have : ∀ i, CompactSpace (F i) := fun i => (e.symm i).val.property
  obtain ⟨K, hc, hk⟩ := finite_product_host F
  refine ⟨K, hc, ?_⟩
  intro G hG
  obtain ⟨Q, hQ, f, hf⟩ := hT G hG
  have hr : Receives K Q.val := by
    simpa only [F, Equiv.symm_apply_apply] using hk (e ⟨Q, hQ⟩)
  obtain ⟨j, hj⟩ := hr
  refine ⟨j.comp f, fun x y => ?_⟩
  simpa only [MonoidHom.comp_apply, hj.dist_eq] using hf x y

/-- The exact compact host from §17.10.2. -/
theorem host_of_menus {C : Set MG} (hm : FiniteMenus C) : CommonHost C := by
  choose P hp hcontract using fun n : ℕ => level_of_menus hm (rad_pos (n + 1))
  obtain ⟨m, htop, hel, hexact⟩ :=
    exists_product_metric P rad rad_pos rad_zero rad_anti rad_limit
  let K : MG := ⟨(∀ i, P i), inferInstance, m, hel⟩
  have hc : @CompactSpace (∀ i, P i) m.toUniformSpace.toTopologicalSpace := by
    rw [htop]
    infer_instance
  refine ⟨K, hc, ?_⟩
  intro G hG
  choose f hf using fun n => hcontract n G hG
  refine ⟨MonoidHom.pi f, isometry_iff_dist_eq.mpr ?_⟩
  intro x y
  exact hexact (fun n => f n x) (fun n => f n y) (dist x y) (G.eligible.bounded x y)
    (fun n => (hf n x y).1) (fun n => (hf n x y).2)

end IU17101

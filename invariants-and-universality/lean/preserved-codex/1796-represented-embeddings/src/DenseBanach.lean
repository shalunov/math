import Upper

/-!
# Banach lists at arbitrary infinite density

Record the norms of all formal rational linear combinations of a dense
family. Equal records give the same kernel and induce an isometry on
the dense rational spans. Completeness extends this isometry.
-/

namespace FixedCardinal

open Cardinal Topology

universe u

private abbrev NormRecord (κ : Cardinal.{u}) := (κ.out →₀ ℚ) → ℝ

private theorem records_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) :
    #(NormRecord κ) ≤ 2 ^ κ := by
  have : Infinite κ.out := aleph0_le_mk_iff.mp (hκ.trans_eq (mk_out κ).symm)
  let cut (x : ℝ) := {q : ℚ | (q : ℝ) < x}
  have hinj : Function.Injective cut := by
    intro x y h
    by_contra hne
    rcases lt_or_gt_of_ne hne with hxy|hyx
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hxy
      exact hq.not_ge (show (q : ℝ) < x from (show q ∈ cut x from h.symm ▸
        (show q ∈ cut y from hq'))).le
    · obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hyx
      exact hq.not_ge (show (q : ℝ) < y from (show q ∈ cut y from h ▸
        (show q ∈ cut x from hq'))).le
  have hr : Cardinal.lift.{u} #ℝ ≤ 2 ^ κ := by
    refine (Cardinal.lift_le.{u}.mpr (mk_le_of_injective hinj)).trans ?_
    rw [mk_set, lift_power, lift_ofNat]
    exact power_le_power_left two_ne_zero ((lift_le_aleph0.mpr mk_le_aleph0).trans hκ)
  unfold NormRecord
  rw [mk_arrow, lift_uzero, mk_finsupp_lift_of_infinite, lift_uzero, mk_out,
    max_eq_left ((lift_le_aleph0.mpr mk_le_aleph0).trans hκ)]
  exact (power_le_power_right hr).trans_eq (by rw [← power_mul, Cardinal.mul_eq_self hκ])

private def RecordedBy {κ : Cardinal.{u}} (G : Banach.{u}) (r : NormRecord κ) : Prop :=
  let _ := NormedSpace.restrictScalars ℚ ℝ G.X
  ∃ e : (κ.out →₀ ℚ) →ₗ[ℚ] G.X, DenseRange e ∧ ∀ x, ‖e x‖ = r x

private theorem recorded {κ : Cardinal.{u}} {p : ℝ} (G : Banach.{u})
    (hG : Banach.Eligible κ p G) : ∃ r : NormRecord κ, RecordedBy G r := by
  obtain ⟨S, hd, hc⟩ := hG.1
  let _ := NormedSpace.restrictScalars ℚ ℝ G.X
  have : Nonempty S := hd.nonempty.to_subtype
  obtain ⟨j⟩ := (Cardinal.le_def _ _).mp (hc.trans_eq (mk_out κ).symm)
  let v (i : κ.out) : G.X := (Function.invFun j i).val
  let e := Finsupp.linearCombination ℚ v
  refine ⟨fun x => ‖e x‖, e, hd.mono ?_, fun _ => rfl⟩
  intro x hx
  refine ⟨Finsupp.single (j ⟨x,hx⟩) 1, ?_⟩
  unfold e v
  rw [Finsupp.linearCombination_single, one_smul, Function.leftInverse_invFun j.injective]

private theorem receives_of_record {κ : Cardinal.{u}} {G H : Banach.{u}} {r : NormRecord κ}
    (hG : RecordedBy G r) (hH : RecordedBy H r) : H.Receives G := by
  let _ := NormedSpace.restrictScalars ℚ ℝ G.X
  let _ := NormedSpace.restrictScalars ℚ ℝ H.X
  obtain ⟨e, hd, he⟩ := hG
  obtain ⟨f, _, hf⟩ := hH
  let F : G.X →ₗᵢ[ℚ] H.X := f.extendOfIsometry hd fun x => (hf x).trans (he x).symm
  apply Banach.receives_iff.mpr
  change ∃ g : Multiplicative G.X →* Multiplicative H.X, IsEmbedding g
  exact ⟨AddMonoidHom.toMultiplicative F.toLinearMap.toAddMonoidHom, F.isometry.isEmbedding⟩

/-- Choose one eligible Banach space for each realized record. The list
has length at most 2^κ even when κ^ℵ₀ is strictly larger than κ. -/
theorem banach_upper_infinite {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (p : ℝ) :
    Upper (Banach.Eligible κ p) Banach.Receives (2 ^ κ) := by
  let J := {G : Banach.{u} // Banach.Eligible κ p G}
  choose r hr using fun G : J => recorded G.val G.property
  let I := Set.range r
  let H (i : I) : J := Classical.choose i.property
  have hH (i : I) : r (H i) = i.val := Classical.choose_spec i.property
  refine ⟨I, fun i => (H i).val, (mk_subtype_le _).trans (records_le hκ),
    fun i => (H i).property, ?_⟩
  intro G hG
  let j : J := ⟨G, hG⟩
  let i : I := ⟨r j, j, rfl⟩
  refine ⟨i, receives_of_record (hr j) ?_⟩
  have he : r (H i) = r j := hH i
  exact he ▸ hr (H i)

end FixedCardinal

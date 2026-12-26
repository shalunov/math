import IU931PairMeagre

/-! Simultaneous choice of a generic tail for countably many Baire tests. -/
namespace InvariantsUniversality.ProductsAndOrbit931

open Set Filter
open JPCube (Cantor)

private theorem prefix_hits (k : ℕ → ℕ) (s : ℕ → Cantor)
    (dense : ∀ (i a : ℕ) (x : Cantor), ∃ n ≥ a, k n = i ∧ ∀ j < a, s n j = x j)
    (i a : ℕ) :
    ∀ᶠ x in residual Cantor, ∃ n ≥ a, k n = i ∧ ∀ j < n, s n j = x j := by
  let H := ⋃ n ∈ {n | a ≤ n ∧ k n = i}, PiNat.cylinder (s n) n
  have op : IsOpen H :=
    isOpen_iUnion fun n => isOpen_iUnion fun _ => PiNat.isOpen_cylinder _ _ _
  have hd : Dense H := by
    apply dense_iff_inter_open.mpr
    rintro U hU ⟨x, hx⟩
    obtain ⟨b, hab, sub⟩ := JPCube.exists_prefix hU hx a
    obtain ⟨n, hbn, hn, agree⟩ := dense i b x
    exact ⟨s n, sub (PiNat.mem_cylinder_iff.mpr agree),
      mem_iUnion₂.mpr ⟨n, ⟨hab.trans hbn, hn⟩, PiNat.self_mem_cylinder _ _⟩⟩
  filter_upwards [residual_of_dense_open op hd] with x hx
  obtain ⟨n, ⟨le, eq⟩, h⟩ := mem_iUnion₂.mp hx
  exact ⟨n, le, eq, fun j hj => (PiNat.mem_cylinder_iff.mp h j hj).symm⟩

/-- The common Gδ set contains every finite prefix replacement of α.
Around α each cover admits a single member valid throughout that Gδ
set on a sufficiently long cylinder. -/
theorem generic_thin {I : Type} [Countable I] (C : I → ℕ → Set Cantor)
    (bp : ∀ i m, BaireMeasurableSet (C i m)) (cover : ∀ i x, ∃ m, x ∈ C i m)
    (k : ℕ → ℕ) (s : ℕ → Cantor)
    (dense : ∀ (i a : ℕ) (x : Cantor), ∃ n ≥ a, k n = i ∧ ∀ j < a, s n j = x j) :
    ∃ (α : Cantor) (U : ℕ → Set Cantor), (∀ n, IsOpen (U n)) ∧
      (∀ a (b : Cantor) n, (fun j => if j < a then b j else α j) ∈ U n) ∧
      (∀ i, ∃ (m N : ℕ), ∀ x ∈ ⋂ n, U n, (∀ j < N, x j = α j) → x ∈ C i m) ∧
      (∀ i a, ∃ n ≥ a, k n = i ∧ ∀ j < n, s n j = α j) := by
  choose O op eq using fun i m => (bp i m).residualEq_isOpen
  have agree : {x : Cantor | ∀ i m, x ∈ C i m ↔ x ∈ O i m} ∈ residual Cantor :=
    eventually_countable_forall.mpr fun i => eventually_countable_forall.mpr fun m =>
      eventuallyEqSet_iff.mp (eq i m)
  obtain ⟨D, sub, gd, hd⟩ := mem_residual.mp agree
  have res : D ∈ residual Cantor := mem_residual.mpr ⟨D, subset_rfl, gd, hd⟩
  have edits : ∀ᶠ x in residual Cantor, ∀ F : Finset ℕ, JPCube.flip F x ∈ D :=
    eventually_countable_forall.mpr fun F =>
      tendsto_residual_of_isOpenMap (JPCube.continuous_flip F)
        (JPCube.flipHomeomorph F).isOpenMap res
  have hits : ∀ᶠ x in residual Cantor, ∀ i a, ∃ n ≥ a, k n = i ∧ ∀ j < n, s n j = x j :=
    eventually_countable_forall.mpr fun i =>
      eventually_countable_forall.mpr (prefix_hits k s dense i)
  obtain ⟨α, hα, matchα⟩ := (dense_of_mem_residual (edits.and hits)).nonempty
  obtain ⟨U, hU, hD⟩ := gd.eq_iInter_nat
  refine ⟨α, U, hU, ?_, ?_, matchα⟩
  · intro a b n
    let F := (Finset.range a).filter fun j => α j ≠ b j
    have changed : (fun j => if j < a then b j else α j) = JPCube.flip F α := by
      funext j
      by_cases hj : j < a
      · by_cases he : α j = b j
        · simp [JPCube.flip, F, hj, he]
        · simp [JPCube.flip, F, hj, he, Bool.not_eq_iff.mpr he]
      · simp [JPCube.flip, F, hj]
    rw [changed]
    exact mem_iInter.mp (show JPCube.flip F α ∈ ⋂ n, U n from hD ▸ hα F) n
  · intro i
    obtain ⟨m, hm⟩ := cover i α
    have hαD : α ∈ D := by
      have empty : JPCube.flip ∅ α = α := by funext j; simp [JPCube.flip]
      exact empty ▸ hα ∅
    obtain ⟨N, _, inside⟩ := JPCube.exists_prefix (op i m) ((sub hαD i m).mp hm) 0
    refine ⟨m, N, fun x hx h => ?_⟩
    exact (sub (show x ∈ D from hD.symm ▸ hx) i m).mpr (inside (PiNat.mem_cylinder_iff.mpr h))

end InvariantsUniversality.ProductsAndOrbit931

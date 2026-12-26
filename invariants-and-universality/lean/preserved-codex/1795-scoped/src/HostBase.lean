import TestDefs
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Metrizable.Basic
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
Small identity tests in both host classes of §17.9.

Use closed normal subgroups cut out by countably many neighborhoods.
For the weight estimate it suffices to code a coset representative by one
basis element per neighborhood. The quotient topology then gives a continuous
test, without requiring a metrization theorem for the quotient.
-/

namespace IU179

universe u
open Function Filter Set TopologicalSpace
open scoped Topology Cardinal Pointwise

theorem hasInvBase_of_commGroup (H : Type u) [CommGroup H] [TopologicalSpace H] :
    HasInvBase H := by
  intro U hU
  refine ⟨U, hU, Subset.rfl, fun g x hx => ?_⟩
  rwa [mul_comm g x, mul_inv_cancel_right]

variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {κ : Cardinal.{u}}

/-- A countable intersection of neighborhoods inside a subgroup suffices
for an index bound. The neighborhoods need not be subgroups. -/
theorem smallIndex (hW : WeightAtMost H κ) (N : Subgroup H)
    (W : ℕ → Set H) (hWn : ∀ n, W n ∈ 𝓝 1)
    (hN : ∀ x : H, (∀ n, x ∈ W n) → x ∈ N) :
    #(H ⧸ N) ≤ κ ^ ℵ₀ := by
  obtain ⟨B, hB, hcard⟩ := hW
  obtain ⟨rep, hrep⟩ := (QuotientGroup.mk_surjective (s := N)).hasRightInverse
  have picks (x : H) (n : ℕ) :
      ∃ b : B, x ∈ b.val ∧ b.val ⊆ (fun y => x⁻¹ * y) ⁻¹' W n := by
    have hc : Continuous (fun y => x⁻¹ * y) := continuous_const.mul continuous_id
    have hn : W n ∈ 𝓝 (x⁻¹ * x) := by rw [inv_mul_cancel]; exact hWn n
    obtain ⟨b, hb, hx, hs⟩ := hB.mem_nhds_iff.mp (hc.continuousAt.preimage_mem_nhds hn)
    exact ⟨⟨b, hb⟩, hx, hs⟩
  choose b hb hs using picks
  have hinj : Injective (fun i => b (rep i)) := by
    intro i j he
    change b (rep i) = b (rep j) at he
    have h : (rep i : H ⧸ N) = (rep j : H ⧸ N) := by
      apply QuotientGroup.eq.mpr
      apply hN
      intro n
      apply hs (rep i) n
      rw [congrFun he n]
      exact hb _ _
    exact (hrep i).symm.trans (h.trans (hrep j))
  calc
    #(H ⧸ N) ≤ #(ℕ → B) := Cardinal.mk_le_of_injective hinj
    _ = #B ^ ℵ₀ := by simp
    _ ≤ κ ^ ℵ₀ := Cardinal.power_le_power_right hcard

/-- Starting inside any prescribed identity neighborhood, find a closed
normal subgroup cut out by a countable sequence of neighborhoods. -/
theorem normalInside (hI : HasInvBase H) {U : Set H} (hU : U ∈ 𝓝 (1 : H)) :
    ∃ N : Subgroup H, N.Normal ∧ IsClosed (N : Set H) ∧ (N : Set H) ⊆ U ∧
      ∃ W : ℕ → Set H, (∀ n, W n ∈ 𝓝 1) ∧ (N : Set H) = ⋂ n, W n := by
  let D := {V : Set H // V ∈ 𝓝 (1 : H)}
  have step (V : D) :
      ∃ Z : D, IsClosed Z.val ∧ Z.val⁻¹ = Z.val ∧ Z.val * Z.val ⊆ V.val ∧
        ∀ g x : H, x ∈ Z.val → g * x * g⁻¹ ∈ V.val := by
    obtain ⟨A, hA, hAV, hi⟩ := hI _ V.property
    obtain ⟨Z, hZ, hc, hs, hm⟩ := exists_closed_nhds_one_inv_eq_mul_subset hA
    have hZA : Z ⊆ A := fun x hx =>
      hm (Set.mem_mul.mpr ⟨x, hx, 1, mem_of_mem_nhds hZ, mul_one x⟩)
    exact ⟨⟨Z, hZ⟩, hc, hs, hm.trans hAV, fun g x hx => hAV (hi g x (hZA hx))⟩
  choose nextSet hc hs hm hi using step
  let V : ℕ → D := Nat.rec ⟨U, hU⟩ (fun _ => nextSet)
  let W (n : ℕ) := (V (n+1)).val
  let N : Subgroup H :=
    { carrier := ⋂ n, W n
      one_mem' := mem_iInter.mpr fun n => mem_of_mem_nhds (V (n+1)).property
      mul_mem' := by
        intro x y hx hy
        exact mem_iInter.mpr fun n => hm (V (n+1)) (Set.mem_mul.mpr
          ⟨x, mem_iInter.mp hx (n+1), y, mem_iInter.mp hy (n+1), rfl⟩)
      inv_mem' := by
        intro x hx
        apply mem_iInter.mpr
        intro n
        have h : x⁻¹ ∈ (nextSet (V n)).val⁻¹ := Set.inv_mem_inv.mpr (mem_iInter.mp hx n)
        rw [hs (V n)] at h
        exact h }
  have hn : N.Normal := by
    constructor
    intro x hx g
    exact mem_iInter.mpr fun n => hi (V (n+1)) g x (mem_iInter.mp hx (n+1))
  have hsub : (N : Set H) ⊆ U := by
    intro x hx
    exact hm (V 0) (Set.mem_mul.mpr
      ⟨x, mem_iInter.mp hx 0, 1, mem_of_mem_nhds (V 1).property, mul_one x⟩)
  exact ⟨N, hn, isClosed_iInter (fun n => hc (V n)), hsub, W, fun n => (V (n+1)).property, rfl⟩

/-- The metrizable case uses the trivial subgroup. In the invariant case
the subgroup may depend on the required accuracy U. -/
theorem existsQuotientTest [T2Space H] (hκ : κ ^ ℵ₀ = κ)
    (hW : WeightAtMost H κ) (hH : MetrizableSpace H ∨ HasInvBase H)
    {U : Set H} (hU : U ∈ 𝓝 (1 : H)) :
    ∃ (N : Subgroup H) (V : Set H), N.Normal ∧ IsClosed (N : Set H) ∧
      #(H ⧸ N) ≤ κ ∧ V ∈ 𝓝 1 ∧ V * (N : Set H) ⊆ U := by
  obtain ⟨V, hV, -, -, hm⟩ := exists_closed_nhds_one_inv_eq_mul_subset hU
  rcases hH with hM | hI
  · obtain ⟨W, hWn⟩ := exists_antitone_basis (𝓝 (1 : H))
    have hbot : ∀ x : H, (∀ n, x ∈ W n) → x ∈ (⊥ : Subgroup H) := by
      intro x hx
      change x ∈ ({1} : Set H)
      rw [← ker_nhds, Filter.mem_ker]
      intro s hs
      obtain ⟨n, hn⟩ := hWn.mem_iff.mp hs
      exact hn (hx n)
    have hsub : ((⊥ : Subgroup H) : Set H) ⊆ V :=
      singleton_subset_iff.mpr (mem_of_mem_nhds hV)
    exact ⟨⊥, V, inferInstance, isClosed_singleton,
      (smallIndex hW ⊥ W hWn.mem hbot).trans_eq hκ, hV, (mul_subset_mul Subset.rfl hsub).trans hm⟩
  · obtain ⟨N, hn, hc, hsub, W, hWn, hEq⟩ := normalInside hI hV
    have hx : ∀ x : H, (∀ n, x ∈ W n) → x ∈ N := by
      intro x hx
      change x ∈ (N : Set H)
      rw [hEq]
      exact mem_iInter.mpr hx
    exact ⟨N, V, hn, hc, (smallIndex hW N W hWn hx).trans_eq hκ,
      hV, (mul_subset_mul Subset.rfl hsub).trans hm⟩

/-- The only host hypotheses are the two alternatives of the printed
result, Hausdorffness, and the bound on weight. -/
theorem hasTests [T2Space H] (hκ : κ ^ ℵ₀ = κ)
    (hW : WeightAtMost H κ) (hH : MetrizableSpace H ∨ HasInvBase H) :
    Nonempty (Tests H κ) := by
  obtain ⟨B, hB, hb⟩ := hW
  let J := {b : B // (1 : H) ∈ b.val}
  have loc (j : J) := hB.mem_nhds j.val.property j.property
  choose N V hn _hc hCard hV hsub using fun j : J =>
    existsQuotientTest hκ ⟨B, hB, hb⟩ hH (loc j)
  let (j : J) : (N j).Normal := hn j
  refine ⟨{
    keys := J
    targets := fun j => H ⧸ N j
    groups := fun _ => inferInstance
    keyCard := (Cardinal.mk_subtype_le _).trans hb
    targetCard := hCard
    homs := fun j => QuotientGroup.mk' (N j)
    sets := fun j => QuotientGroup.mk '' V j
    topologies := fun _ => inferInstance
    topGroups := fun _ => inferInstance
    continuous := fun _ => QuotientGroup.continuous_mk
    neighborhoods := ?_
    base := ?_ }⟩
  · intro U hU
    obtain ⟨s, hs, h1, hsU⟩ := hB.mem_nhds_iff.mp hU
    let j : J := ⟨⟨s, hs⟩, h1⟩
    refine ⟨j, ?_, ?_⟩
    · exact mem_of_superset (hV j) fun _ hx => mem_image_of_mem _ hx
    · change ((QuotientGroup.mk : H → H ⧸ N j) ⁻¹' (QuotientGroup.mk '' V j)) ⊆ U
      rw [QuotientGroup.preimage_image_mk_eq_mul]
      exact (hsub j).trans hsU
  · intro j
    change (QuotientGroup.mk '' V j) ∈ 𝓝 (1 : H ⧸ N j)
    rw [← QuotientGroup.mk_one (N j)]
    exact QuotientGroup.isOpenMap_coe.image_mem_nhds (hV j)

end IU179

#print axioms IU179.hasInvBase_of_commGroup
#print axioms IU179.smallIndex
#print axioms IU179.normalInside
#print axioms IU179.existsQuotientTest
#print axioms IU179.hasTests

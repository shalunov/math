import PowerDefs
import Mathlib.Topology.Algebra.Group.Basic

/-! §2.4.2, lines 982–984 and 994–997. Finite product bases and right translates. -/
namespace InvariantsUniversality.ThirdOrbit
open Set TopologicalSpace
universe v

/-- An enumeration (possibly with repetitions) of each nonempty-open prefix basis. -/
theorem prefix_bases (G : ℕ → Type v) [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, PolishSpace (G i)] :
    ∃ U : (k : ℕ) → ℕ → Set ((i : Fin k) → G i),
      (∀ k, IsTopologicalBasis (range (U k))) ∧ ∀ k n, (U k n).Nonempty := by
  have h (k : ℕ) : ∃ u : ℕ → Set ((i : Fin k) → G i),
      IsTopologicalBasis (range u) ∧ ∀ n, (u n).Nonempty := by
    obtain ⟨B, hc, he, hb⟩ := exists_countable_basis ((i : Fin k) → G i)
    obtain ⟨W, hw, _, _⟩ := hb.exists_subset_of_mem_open (mem_univ 1) isOpen_univ
    obtain ⟨u, rfl⟩ := hc.exists_eq_range ⟨W, hw⟩
    refine ⟨u, hb, fun n => nonempty_iff_ne_empty.mpr fun h0 => he ?_⟩
    exact ⟨n, h0⟩
  choose U hU hne using h
  exact ⟨U, hU, hne⟩

/-- Every nonempty open contains a cylinder with a fixed length k. After any right
translation we can shrink its prefix to a member of the same length-k basis. -/
theorem cylinders (G : ℕ → Type v) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
    [∀ i, PolishSpace (G i)] [∀ i, IsTopologicalGroup (G i)] :
    ∃ V : ℕ → ℕ → Set (∀ i, G i),
      (∀ k n, IsOpen (V k n)) ∧
      (∀ k n, (V k n).Nonempty) ∧
      (∀ k n (h : ∀ i, G i), (∀ i, i < k → h i = 1) →
        ∀ g : (∀ i, G i), g * h ∈ V k n ↔ g ∈ V k n) ∧
      ∀ O : Set (∀ i, G i), IsOpen O → O.Nonempty →
        ∃ k, ∀ h : (∀ i, G i), ∃ n, ∀ g ∈ V k n, g * h ∈ O := by
  obtain ⟨U, basis, hne⟩ := prefix_bases G
  let pre (k : ℕ) (g : ∀ i, G i) (i : Fin k) : G i := g i
  refine ⟨fun k n => pre k ⁻¹' U k n, ?_, ?_, ?_, ?_⟩
  · intro k n
    exact ((basis k).isOpen (mem_range_self n)).preimage
      (continuous_pi fun i => continuous_apply i.val)
  · intro k n
    obtain ⟨p, hp⟩ := hne k n
    let g : ∀ i, G i := fun i => if hi : i < k then p ⟨i, hi⟩ else 1
    have he : pre k g = p := by
      funext i
      simp only [pre, g, dite_eq_left i.isLt]
    exact ⟨g, show pre k g ∈ U k n by rwa [he]⟩
  · intro k n h hh g
    have he : pre k (g * h) = pre k g := by
      funext i
      change g i * h i = g i
      rw [hh i i.isLt, mul_one]
    exact iff_of_eq (congrArg (fun p => p ∈ U k n) he)
  · rintro O hO ⟨x, hx⟩
    obtain ⟨I, W, hW, hsub⟩ := isOpen_pi_iff.mp hO x hx
    let k := I.sup id + 1
    have hk (i : I) : i.val < k := Nat.lt_succ_of_le (Finset.le_sup (f := id) i.property)
    refine ⟨k, fun h => ?_⟩
    let E (i : I) (p : (j : Fin k) → G j) : G i := p ⟨i.val, hk i⟩ * h i
    let T := ⋂ i : I, E i ⁻¹' W i
    have hT : IsOpen T := by
      apply isOpen_iInter_of_finite
      intro i
      have cE : Continuous (E i) :=
        (continuous_apply (⟨i.val, hk i⟩ : Fin k)).mul continuous_const
      exact (hW i i.property).1.preimage cE
    let q (i : Fin k) : G i := x i * (h i)⁻¹
    have hq : q ∈ T := by
      refine mem_iInter.mpr fun i => ?_
      change x i * (h i)⁻¹ * h i ∈ W i
      rw [inv_mul_cancel_right]
      exact (hW i i.property).2
    obtain ⟨_, ⟨n, rfl⟩, _, hs⟩ := (basis k).exists_subset_of_mem_open hq hT
    refine ⟨n, fun g hg => hsub ?_⟩
    intro i hi
    exact mem_iInter.mp (hs hg) ⟨i, hi⟩

end InvariantsUniversality.ThirdOrbit


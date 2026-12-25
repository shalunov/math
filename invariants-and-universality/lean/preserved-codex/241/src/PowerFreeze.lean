import PowerDefs
import TauKU

/-! §2.4.1, lines 936–943. Freeze finitely many whole blocks after choosing a
nonmeagre Borel test. The free coordinates are indexed by a single copy of ℕ. -/
namespace InvariantsUniversality.ThirdPower
open Set Filter Topology TopologicalSpace
open scoped Classical
universe u
variable {X : Type u} [TopologicalSpace X] [PolishSpace X]
  [MeasurableSpace X] [BorelSpace X] [Nonempty X] {E : X → X → Prop}

/-- A comeagre section of one of the tests, in the coordinates of the original power.
The finite set of frozen blocks includes those read by the first `k` slots. -/
theorem freeze (e : Equivalence E) (A : ℕ → Set (ℕ → ℕ → X))
    (mA : ∀ n, MeasurableSet (A n)) (cover : ∀ x, ∃ n, x ∈ A n) (slot : ℕ → ℕ) :
    ∃ (k : ℕ) (g : (ℕ → X) → ℕ → ℕ → X), Continuous g ∧ Red (power E) (power (power E)) g ∧
      (∀ x y i, i < k → g x (slot i) = g y (slot i)) ∧ g ⁻¹' A k ∈ residual _ := by
  have h : ∃ k, ¬IsMeagre (A k) := by
    by_contra! hm
    apply not_isMeagre_of_mem_residual (univ_mem : univ ∈ residual (ℕ → ℕ → X))
    exact (isMeagre_iUnion hm).mono fun x _ => mem_iUnion.mpr (cover x)
  obtain ⟨k, hk⟩ := h
  obtain ⟨O, oO, hEq⟩ := (mA k).baireMeasurableSet.residualEq_isOpen
  have hn : O.Nonempty := by
    by_contra h0
    apply hk
    dsimp [IsMeagre]
    filter_upwards [hEq.mem_iff] with x hx
    exact fun hA => h0 ⟨x, hx.mp hA⟩
  obtain ⟨z, hz⟩ := hn
  have hO := oO.mem_nhds hz
  rw [nhds_pi, Filter.mem_pi] at hO
  obtain ⟨I, finI, T, hT, sub⟩ := hO
  let L := I ∪ slot '' Iio k
  have finL : L.Finite := finI.union ((finite_Iio k).image slot)
  let : Finite L := finL.to_subtype
  let : Infinite ↥(Lᶜ : Set ℕ) := infinite_coe_iff.mpr finL.infinite_compl
  -- Pull the product apart and reindex all unfrozen pairs (block, coordinate).
  obtain ⟨p⟩ : Nonempty ((↥(Lᶜ : Set ℕ) × ℕ) ≃ ℕ) := nonempty_equiv_of_countable
  let R : (ℕ → X) ≃ₜ (↥(Lᶜ : Set ℕ) → ℕ → X) :=
    (Homeomorph.piCongrLeft (Y := fun _ => X) p).symm.trans Homeomorph.piCurry
  let S := Homeomorph.piEquivPiSubtypeProd (· ∈ L) (fun _ => ℕ → X)
  let B : (L → ℕ → X) × (ℕ → X) ≃ₜ (ℕ → ℕ → X) :=
    ((Homeomorph.refl _).prodCongr R).trans S.symm
  have fixed (a : L → ℕ → X) (x : ℕ → X) (j : ℕ) (hj : j ∈ L) : B (a,x) j = a ⟨j,hj⟩ :=
    congrFun (congrArg Prod.fst (S.apply_symm_apply (a,R x))) ⟨j,hj⟩
  have free (a : L → ℕ → X) (x : ℕ → X) (j : ℕ) (hj : j ∉ L) (i : ℕ) :
      B (a,x) j i = x (p (⟨j,hj⟩, i)) :=
    congrFun (congrFun (congrArg Prod.snd (S.apply_symm_apply (a,R x))) ⟨j,hj⟩) i
  -- Choose a good section *inside* the required neighbourhood of the frozen values.
  have r : B ⁻¹' {w | w ∈ A k ↔ w ∈ O} ∈ residual _ :=
    tendsto_residual_of_isOpenMap B.continuous B.isOpenMap hEq.mem_iff
  have ku := TauCeti.eventually_eventually_left_of_mem_residual r
  have V : univ.pi (fun j : L => T j) ∈ 𝓝 (fun j : L => z j) := by
    rw [nhds_pi]
    exact Filter.pi_mem_pi (finite_univ) fun j _ => hT j
  obtain ⟨a, ha, hV⟩ := (dense_of_mem_residual ku).inter_nhds_nonempty V
  refine ⟨k, fun x => B (a,x), B.continuous.comp (continuous_const.prodMk continuous_id),
    ?_, ?_, ?_⟩
  · intro x y
    constructor
    · intro hxy j i
      change E (B (a,x) j i) (B (a,y) j i)
      by_cases hj : j ∈ L
      · rw [fixed a x j hj, fixed a y j hj]
        exact e.refl _
      · rw [free a x j hj i, free a y j hj i]
        exact hxy _
    · intro hxy n
      obtain ⟨⟨⟨j,hj⟩,i⟩,rfl⟩ := p.surjective n
      exact (free a x j hj i) ▸ (free a y j hj i) ▸ hxy j i
  · intro x y i hi
    have hiL : slot i ∈ L := Or.inr ⟨i,hi,rfl⟩
    exact (fixed a x _ hiL).trans (fixed a y _ hiL).symm
  · filter_upwards [ha] with x hx
    apply hx.mpr
    apply sub
    intro j hj
    have hjL : j ∈ L := Or.inl hj
    rw [fixed a x j hjL]
    exact hV ⟨j,hjL⟩ (mem_univ _)

end InvariantsUniversality.ThirdPower

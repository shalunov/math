import Base
import JPCube

open Set Function Filter TopologicalSpace
open InvariantsUniversality.JPCube

namespace LS

variable {J : Type} {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] [BorelSpace Y]

/-- Simultaneously approximate the inverse images of basic opens by open sets. -/
theorem cantor_continuity_set {u : Cantor → Y} (hu : Measurable u) :
    ∃ C : Set Cantor, IsGδ C ∧ Dense C ∧ ContinuousOn u C := by
  have app (v : countableBasis Y) :=
    (hu (isOpen_of_mem_countableBasis v.property).measurableSet).residualEq_isOpen
  choose U hU he using app
  have good : ∀ᶠ x in residual Cantor, ∀ v : countableBasis Y, u x ∈ v.val ↔ x ∈ U v :=
    eventually_countable_forall.mpr fun v => eventuallyEqSet_iff.mp (he v)
  obtain ⟨C,hCG,hCD,hCE⟩ := eventually_residual.mp good
  refine ⟨C,hCG,hCD,(isBasis_countableBasis Y).continuousOn_iff.mpr ?_⟩
  intro v hv
  refine ⟨U ⟨v,hv⟩, hU _, Set.ext fun x => ?_⟩
  exact and_congr_left fun hx => hCE x hx ⟨v,hv⟩

/-- Regroup Cantor bits using a bijection onto the pairs (cell, bit). -/
def readBits (e : ℕ ≃ (J × ℕ) × ℕ) (z : Cantor) : X J :=
  fun c k => finTwoEquiv.symm (z (e.symm (c,k)))

theorem continuous_readBits (e : ℕ ≃ (J × ℕ) × ℕ) : Continuous (readBits e) := by
  apply continuous_pi
  intro c
  apply continuous_pi
  intro k
  exact (continuous_of_discreteTopology (f := (finTwoEquiv.symm : Bool → ZMod 2))).comp
    (continuous_apply (e.symm (c,k)))

/-- The labels sent to JPCube are whole cells. Every label has infinitely many bits. -/
theorem infinite_cell_fibres (e : ℕ ≃ (J × ℕ) × ℕ) :
    ColumnInfinite (fun i => (e i).1) := by
  intro c
  have hi : Injective (fun n : ℕ => e.symm (c,n)) :=
    fun _ _ h => congrArg Prod.snd (e.symm.injective h)
  apply (infinite_range_of_injective hi).mono
  rintro _ ⟨n,rfl⟩
  exact congrArg Prod.fst (e.apply_symm_apply (c,n))

/-- The filling reads only the corresponding input cell, and includes every bit of it. -/
theorem fill_cells (e : ℕ ≃ (J × ℕ) × ℕ) (a : Cantor) (F : Set ℕ)
    (hfree : LocalFree (fun i => (e i).1) F) :
    ∃ w : X J → Cantor, Continuous w ∧ (∀ x, w x ∈ cube a F) ∧
      ∀ x y c, readBits e (w x) c = readBits e (w y) c ↔ x c = y c := by
  classical
  let ι (c : J × ℕ) := (hfree c).natEmbedding _
  let σ (c : J × ℕ) (n : ℕ) := (ι c n).val
  have hi (c : J × ℕ) : Injective (σ c) := Subtype.val_injective.comp (ι c).injective
  have hf (c : J × ℕ) (n : ℕ) : σ c n ∈ F := (ι c n).property.1
  have hc (c : J × ℕ) (n : ℕ) : (e (σ c n)).1 = c := (ι c n).property.2
  let b : ZMod 2 ≃ Bool := finTwoEquiv
  let w : X J → Cantor := fun x i =>
    if i ∈ F then b (x (e i).1 (invFun (σ (e i).1) i)) else a i
  have hw : Continuous w := by
    apply continuous_pi
    intro i
    by_cases h : i ∈ F
    · simp only [w, ite_eq_left h]
      exact (continuous_of_discreteTopology (f := b)).comp
        ((continuous_apply _).comp (continuous_apply _))
    · simp only [w, ite_eq_right h]
      exact continuous_const
  refine ⟨w,hw,fun _ i h => ite_eq_right h,?_⟩
  intro x y c
  constructor
  · intro h
    funext n
    have hk := congrFun h (e (σ c n)).2
    have hp : (c,(e (σ c n)).2) = e (σ c n) := Prod.ext (hc c n).symm rfl
    change b.symm (w x (e.symm (c,(e (σ c n)).2))) =
      b.symm (w y (e.symm (c,(e (σ c n)).2))) at hk
    simp only [hp, Equiv.symm_apply_apply, w, ite_eq_left (hf c n), hc c n,
      leftInverse_invFun (hi c) n] at hk
    exact hk
  · intro h
    funext k
    simp only [readBits, w, Equiv.apply_symm_apply, h]
    rfl

/-- Least-Supports, lines 1091–1094. Pull a dense Gδ continuity set back to the
original array via a continuous map preserving and reflecting each cell equality. -/
theorem cube_reduction [Countable J] [Nonempty J] (f : X J → Y) (hf : Measurable f) :
    ∃ g : X J → X J, Continuous g ∧ (∀ x y c, g x c = g y c ↔ x c = y c) ∧
      Continuous (f ∘ g) := by
  obtain ⟨e⟩ := (inferInstance : Nonempty (ℕ ≃ (J × ℕ) × ℕ))
  obtain ⟨C,hG,hD,hC⟩ := cantor_continuity_set (hf.comp (continuous_readBits e).measurable)
  obtain ⟨a,F,hF,hsub⟩ := exists_cube_of_nonmeagre (infinite_cell_fibres e)
    hG.measurableSet (not_isMeagre_of_isGδ_of_dense hG hD)
  obtain ⟨w,hw,hmem,heq⟩ := fill_cells e a F hF
  exact ⟨readBits e ∘ w, (continuous_readBits e).comp hw, heq,
    hC.comp_continuous hw fun x => hsub (hmem x)⟩

omit [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] in
/-- Descend continuity of the composite to continuity on the actual range. -/
theorem continuousOn_range {g : X J → X J} {f : X J → Y}
    (hg : Continuous g) (hfg : Continuous (f ∘ g)) : ContinuousOn f (range g) := by
  have hq : Topology.IsQuotientMap (rangeFactorization g) :=
    .of_surjective_continuous rangeFactorization_surjective hg.rangeFactorization
  exact continuousOn_iff_continuous_domRestrict.mpr (hq.continuous_iff.mpr hfg)

/-- The single self-reduction for the Borel case is the composite of the
continuity cube and the self-reduction obtained in the continuous case. -/
theorem borel_of_continuous [Countable J] [Nonempty J] [T2Space Y]
    (f : X J → Y) (hf : Measurable f)
    (h : ∀ u : X J → Y, Continuous u → Conclusion u) : Conclusion f := by
  obtain ⟨w,hw,heq,hfw⟩ := cube_reduction f hf
  have hwi : Injective w := fun x y hxy => funext fun c => (heq x y c).mp (congrFun hxy c)
  have hwp (x y : X J) : P (w x) (w y) ↔ P x y := by
    unfold P
    simp only [heq]
  obtain ⟨g,hg,hgi,hgp,hcase⟩ := h _ hfw
  refine ⟨w ∘ g, hw.comp hg, hwi.comp hgi, fun x y => (hwp _ _).trans (hgp x y), ?_⟩
  rcases hcase with ⟨v,hv⟩ | ⟨_,hi⟩
  · left
    refine ⟨v, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact hv _ ⟨x,rfl⟩
  · right
    refine ⟨continuousOn_range (hw.comp hg) (hfw.comp hg), ?_⟩
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hxy
    exact congrArg w (hi ⟨x,rfl⟩ ⟨y,rfl⟩ hxy)

end LS

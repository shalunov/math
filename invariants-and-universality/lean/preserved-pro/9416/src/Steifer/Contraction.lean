import Steifer.LogicalHaar
import Steifer.WalshFinite
import Steifer.FiniteRead
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Data.Set.SymmDiff

open Set Finset Function MeasureTheory
open InvariantsUniversality.SmoothFiber9416.JumpCode
open scoped Classical ENNReal BigOperators Topology MeasureTheory symmDiff

/-! Bind the finite 64-child variance algebra to the actual nonempty
logical Walsh monomials. The maximum column, not the maximum row or a
display-name maximum, changes colour through the exact increasing
rational shuffle. No invariant finite support is assumed. -/

open Set Finset
open scoped BigOperators

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

abbrev LogicalColumnMonomial := {K : Finset LogicalColumnAddress // K.Nonempty}

noncomputable def logicalMonomialShuffle (s : Fin 64) : Equiv.Perm LogicalColumnMonomial :=
  (steiferColumnAddressShuffle s).finsetCongr.subtypeEquiv fun K =>
    (Finset.map_nonempty (f := (steiferColumnAddressShuffle s).toEmbedding) (s := K)).symm

theorem logicalMonomialShuffle_reads (s : Fin 64) (K : LogicalColumnMonomial) :
    (logicalMonomialShuffle s K).val = K.val.map (steiferColumnAddressShuffle s).toEmbedding := rfl

noncomputable def actualMonomialColumns (K : LogicalColumnMonomial) : Finset ℚ := K.val.image Prod.snd

theorem actualMonomialColumns_nonempty (K : LogicalColumnMonomial) :
    (actualMonomialColumns K).Nonempty := K.property.image _

noncomputable def actualMaximumColumn (K : LogicalColumnMonomial) : ℚ :=
  (actualMonomialColumns K).max' (actualMonomialColumns_nonempty K)

theorem actualMaximumColumn_mem (K : LogicalColumnMonomial) :
    actualMaximumColumn K ∈ actualMonomialColumns K :=
  Finset.max'_mem _ _

theorem actualMaximumColumn_upper (K : LogicalColumnMonomial) (x : ℚ)
    (hx : x ∈ actualMonomialColumns K) : x ≤ actualMaximumColumn K :=
  Finset.le_max' _ x hx

theorem actualMaximumColumn_shuffled (s : Fin 64) (K : LogicalColumnMonomial) :
    actualMaximumColumn (logicalMonomialShuffle s K) = forward s (actualMaximumColumn K) := by
  classical
  apply le_antisymm
  · apply Finset.max'_le
    intro q hq
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hq
    rw [logicalMonomialShuffle_reads] at hw
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hw
    have hV : v.2 ∈ actualMonomialColumns K := Finset.mem_image.mpr ⟨v,hv,rfl⟩
    exact (forward_strictMono s).monotone (actualMaximumColumn_upper K _ hV)
  · apply actualMaximumColumn_upper
    obtain ⟨v,hv,hq⟩ := Finset.mem_image.mp (actualMaximumColumn_mem K)
    refine Finset.mem_image.mpr ⟨steiferColumnAddressShuffle s v,?_,?_⟩
    · rw [logicalMonomialShuffle_reads]
      exact Finset.mem_map.mpr ⟨v,hv,rfl⟩
    · exact congrArg (forward s) hq

private theorem actualColumnColour_nonneg (x : ℚ) : 0 ≤ actualColumnColour x :=
  Int.emod_nonneg _ (by decide)

private theorem actualColumnColour_lt64 (x : ℚ) : actualColumnColour x < 64 :=
  Int.emod_lt_of_pos _ (by decide)

noncomputable def actualColumnColourFin (x : ℚ) : Fin 64 :=
  ⟨(actualColumnColour x).toNat,by
    have h := actualColumnColour_lt64 x
    have hc := Int.toNat_of_nonneg (actualColumnColour_nonneg x)
    omega⟩

theorem actualColumnColourFin_reads (x : ℚ) :
    ((actualColumnColourFin x).val : ℤ) = actualColumnColour x :=
  Int.toNat_of_nonneg (actualColumnColour_nonneg x)

theorem actualColumnColourFin_iff (i : Fin 64) (x : ℚ) :
    i = actualColumnColourFin x ↔ actualColumnColour x = (i.val : ℤ) := by
  constructor
  · rintro rfl
    exact (actualColumnColourFin_reads x).symm
  · intro h
    apply Fin.ext
    have he : (i.val : ℤ) = ((actualColumnColourFin x).val : ℤ) :=
      h.symm.trans (actualColumnColourFin_reads x).symm
    exact_mod_cast he

theorem actualMonomialColourSwitch (i : Fin 64) (K : LogicalColumnMonomial) :
    i = actualColumnColourFin (actualMaximumColumn (logicalMonomialShuffle i K)) ↔
      i ≠ actualColumnColourFin (actualMaximumColumn K) := by
  rw [actualMaximumColumn_shuffled, actualColumnColourFin_iff,
    ne_eq, actualColumnColourFin_iff]
  exact affineEquiv_switches_exactColour i (actualMaximumColumn K)

theorem actualSteifer_logicalMonomialExpansion_bound
    (C : Finset LogicalColumnMonomial) (a : LogicalColumnMonomial → ℝ) :
    let p := logicalMonomialShuffle
    (∑ t ∈ transportedSupport C p, (∑ i : Fin 64, childCoefficient C p a i t)^2) ≤
      252 * ∑ u ∈ C, a u^2 :=
  actualSteifer_finiteColourCoefficientVariance C logicalMonomialShuffle a
    (actualColumnColourFin ∘ actualMaximumColumn) actualMonomialColourSwitch

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

/-! The arbitrary Borel contraction follows from the finite logical
panel bound without a moment-convergence theorem. At q≤1/8, finite
approximants can be kept below 9/64, leaving a rigorous margin for
the 32-of-64 count. Direct symmetric-difference control costs at
most 64 copies of the finite approximation error. -/

open Set Function MeasureTheory
open InvariantsUniversality.SmoothFiber9416.JumpCode
open scoped ENNReal BigOperators Topology MeasureTheory symmDiff

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

def FiniteLogicalPanelEvent (A : Set LogicalColumnTape) : Prop :=
  ∃ S : Finset LogicalColumnAddress, ∀ x y : LogicalColumnTape,
    (∀ p ∈ S, x p = y p) → (x ∈ A ↔ y ∈ A)

noncomputable def repackLogicalHaarBits (z : LogicalColumnTape) : Tape :=
  fun n => z (logicalHaarIndex.symm n)

theorem repackLogicalHaarBits_measurable : Measurable repackLogicalHaarBits :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (logicalHaarIndex.symm i)

theorem repack_unpack_logicalHaar (x : Tape) : repackLogicalHaarBits (unpackLogicalHaarBits x) = x := by
  funext n
  simp [repackLogicalHaarBits,unpackLogicalHaarBits]

theorem actualLogicalBorel_approx_finitePanel {B : Set LogicalColumnTape} (mB : MeasurableSet B)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ A : Set LogicalColumnTape, MeasurableSet A ∧ FiniteLogicalPanelEvent A ∧
      actualLogicalHaar.real (A ∆ B) < ε := by
  let U : Set Tape := unpackLogicalHaarBits ⁻¹' B
  have mU : MeasurableSet U := mB.preimage unpackLogicalHaarBits_measurable
  obtain ⟨C,⟨n,hC⟩,hError⟩ := arbitraryBorel_finitePrefix_approx
    InvariantsUniversality.JPCube.fairHaar mU hε
  let A : Set LogicalColumnTape := repackLogicalHaarBits ⁻¹' C
  have mA : MeasurableSet A := (prefixDetermines_measurable hC).preimage repackLogicalHaarBits_measurable
  have hPre : unpackLogicalHaarBits ⁻¹' (A ∆ B) = C ∆ U := by
    ext x
    simp [A,U,Set.mem_symmDiff,repack_unpack_logicalHaar]
  refine ⟨A,mA,?_,?_⟩
  · let S : Finset LogicalColumnAddress := (Finset.univ : Finset (Fin n)).image
      (fun i => logicalHaarIndex.symm i.val)
    refine ⟨S,fun x y h => ?_⟩
    apply hC _ _
    intro k hk
    exact h (logicalHaarIndex.symm k) (Finset.mem_image.mpr ⟨⟨k,hk⟩,Finset.mem_univ _,rfl⟩)
  · unfold Measure.real actualLogicalHaar
    rw [Measure.map_apply unpackLogicalHaarBits_measurable (mA.symmDiff mB),hPre]
    exact hError

noncomputable def countActualLogicalChildren (A : Set LogicalColumnTape) (z : LogicalColumnTape) : ℕ := by
  classical
  exact ((Finset.univ : Finset (Fin 64)).filter (fun i => logicalShuffledChild i z ∈ A)).card

def logicalThirtyTwoHits (A : Set LogicalColumnTape) : Set LogicalColumnTape :=
  {z | 32 ≤ countActualLogicalChildren A z}

theorem thirtyTwoHits_change_has_union_bound (A B : Set LogicalColumnTape)
    (mA : MeasurableSet A) (mB : MeasurableSet B) :
    actualLogicalHaar.real (logicalThirtyTwoHits B) ≤
      actualLogicalHaar.real (logicalThirtyTwoHits A) + 64*actualLogicalHaar.real (A ∆ B) := by
  classical
  let E (i : Fin 64) : Set LogicalColumnTape := (logicalShuffledChild i) ⁻¹' (A ∆ B)
  have hInc : logicalThirtyTwoHits B ⊆ logicalThirtyTwoHits A ∪ ⋃ i, E i := by
    intro z hz
    by_cases he : z ∈ ⋃ i, E i
    · exact Or.inr he
    · left
      have hAgree (i : Fin 64) :
          logicalShuffledChild i z ∈ A ↔ logicalShuffledChild i z ∈ B := by
        by_cases hA : logicalShuffledChild i z ∈ A <;> by_cases hB : logicalShuffledChild i z ∈ B
        · exact iff_of_true hA hB
        · exact (he (Set.mem_iUnion.mpr ⟨i,Or.inl ⟨hA,hB⟩⟩)).elim
        · exact (he (Set.mem_iUnion.mpr ⟨i,Or.inr ⟨hB,hA⟩⟩)).elim
        · exact iff_of_false hA hB
      have hCards : countActualLogicalChildren A z = countActualLogicalChildren B z := by
        unfold countActualLogicalChildren
        congr 1
        apply Finset.filter_congr
        intro i _
        exact hAgree i
      change 32 ≤ countActualLogicalChildren A z
      rw [hCards]
      exact hz
  have hSame (i : Fin 64) : actualLogicalHaar.real (E i) = actualLogicalHaar.real (A ∆ B) := by
    unfold Measure.real E
    change ENNReal.toReal (actualLogicalHaar ((logicalHaarCoordinateReindex
      (steiferColumnAddressShuffle i)) ⁻¹' (A ∆ B))) = _
    rw [← Measure.map_apply (logicalHaarCoordinateReindex_measurable _) (mA.symmDiff mB),
      actualLogicalHaar_reindex_preserves]
  calc
    _ ≤ actualLogicalHaar.real (logicalThirtyTwoHits A ∪ ⋃ i, E i) := measureReal_mono hInc
    _ ≤ actualLogicalHaar.real (logicalThirtyTwoHits A) + actualLogicalHaar.real (⋃ i, E i) :=
      measureReal_union_le _ _
    _ ≤ actualLogicalHaar.real (logicalThirtyTwoHits A) + ∑ i, actualLogicalHaar.real (E i) :=
      add_le_add le_rfl (measureReal_iUnion_fintype_le E)
    _ = _ := by simp [hSame,nsmul_eq_mul]

theorem actualLogicalHaar_mass_close (A B : Set LogicalColumnTape) :
    actualLogicalHaar.real A ≤ actualLogicalHaar.real B + actualLogicalHaar.real (A∆B) := by
  have h : A ⊆ B ∪ (A∆B) := by
    intro z hz
    by_cases hb : z∈B
    · exact Or.inl hb
    · exact Or.inr (Or.inl ⟨hz,hb⟩)
  exact (measureReal_mono h).trans (measureReal_union_le _ _)

theorem actualBorelThirtyTwoContraction_from_finitePanelSlack
    (hFinite : ∀ A : Set LogicalColumnTape, MeasurableSet A → FiniteLogicalPanelEvent A →
      actualLogicalHaar.real A ≤ 9/64 →
      actualLogicalHaar.real (logicalThirtyTwoHits A) ≤ (actualLogicalHaar.real A)/2)
    (B : Set LogicalColumnTape) (mB : MeasurableSet B) (hq : actualLogicalHaar.real B ≤ 1/8) :
    actualLogicalHaar.real (logicalThirtyTwoHits B) ≤ (actualLogicalHaar.real B)/2 := by
  by_contra hn
  let ε := (actualLogicalHaar.real (logicalThirtyTwoHits B) - (actualLogicalHaar.real B)/2)/2
  have he : 0<ε := by dsimp [ε]; linarith
  let δ : ℝ := min (1/64) (ε/130)
  have hd : 0<δ := by unfold δ; exact lt_min (by norm_num) (by positivity)
  obtain ⟨A,mA,hA,hErr⟩ := actualLogicalBorel_approx_finitePanel mB hd
  have h64 : δ ≤ (1/64 : ℝ) := min_le_left _ _
  have hε : δ ≤ ε/130 := min_le_right _ _
  have hClose := actualLogicalHaar_mass_close A B
  have hAq : actualLogicalHaar.real A ≤ 9/64 := by linarith
  have h0 := hFinite A mA hA hAq
  have h1 := thirtyTwoHits_change_has_union_bound A B mA mB
  dsimp [ε] at *
  linarith

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

/-! Fixed support bookkeeping for the actual finite logical event and
its 64 transported copies. Readback is literal on the common parent
finite panel; no support orbit closure or arbitrary relabeling. -/

open Set Finset Function
open scoped BigOperators

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

noncomputable def logicalParentPanel (S : Finset LogicalColumnAddress) : Finset LogicalColumnAddress :=
  (Finset.univ : Finset (Fin 64)).biUnion
    (fun i => S.map (steiferColumnAddressShuffle i).toEmbedding)

theorem childPanelCoordinate_mem (S : Finset LogicalColumnAddress) (i : Fin 64) (s : S) :
    steiferColumnAddressShuffle i s.val ∈ logicalParentPanel S := by
  classical
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,Finset.mem_map.mpr ⟨s.val,s.property,rfl⟩⟩

noncomputable def childPanelEmbedding (S : Finset LogicalColumnAddress) (i : Fin 64) :
    S ↪ logicalParentPanel S :=
  ⟨fun s => ⟨steiferColumnAddressShuffle i s.val,childPanelCoordinate_mem S i s⟩,
   fun _ _ h => Subtype.ext ((steiferColumnAddressShuffle i).injective (congrArg Subtype.val h))⟩

theorem logicalChildPanel_read (S : Finset LogicalColumnAddress) (i : Fin 64) (z : LogicalColumnTape) :
    logicalPanelRead S (logicalShuffledChild i z) =
      logicalPanelRead (logicalParentPanel S) z ∘ childPanelEmbedding S i := rfl

noncomputable def parentPanelRepresent (S : Finset LogicalColumnAddress) (x : S → Bool) :
    LogicalColumnTape := by
  classical
  exact fun p => if h : p ∈ S then x ⟨p,h⟩ else false

theorem logicalPanelRead_represent (S : Finset LogicalColumnAddress) (x : S → Bool) :
    logicalPanelRead S (parentPanelRepresent S x) = x := by
  funext i
  simp only [logicalPanelRead,parentPanelRepresent,dite_eq_left i.property]

theorem finitePanelEvent_actual_pullback {B : Set LogicalColumnTape} (hB : FiniteLogicalPanelEvent B) :
    ∃ (S : Finset LogicalColumnAddress) (U : Set (S → Bool)), B = logicalPanelRead S ⁻¹' U := by
  obtain ⟨S,h⟩ := hB
  let U : Set (S → Bool) := {x | parentPanelRepresent S x ∈ B}
  refine ⟨S,U,?_⟩
  ext z
  apply h
  intro p hp
  simp only [parentPanelRepresent,dite_eq_left hp,logicalPanelRead]

noncomputable def liftPanelMonomial (S : Finset LogicalColumnAddress) :
    {K : Finset S // K.Nonempty} ↪ LogicalColumnMonomial where
  toFun K :=
    ⟨K.val.map (Embedding.subtype fun p => p ∈ S),K.property.map⟩
  inj' := by
    intro K L h
    apply Subtype.ext
    exact Finset.map_injective _ (congrArg Subtype.val h)

noncomputable def translatePanelMonomial (S : Finset LogicalColumnAddress) (i : Fin 64)
    (K : {K : Finset S // K.Nonempty}) : Finset (logicalParentPanel S) :=
  K.val.map (childPanelEmbedding S i)

theorem translatedMonomial_underlying (S : Finset LogicalColumnAddress) (i : Fin 64)
    (K : {K : Finset S // K.Nonempty}) :
    (translatePanelMonomial S i K).map (Embedding.subtype fun p => p ∈ logicalParentPanel S) =
      (logicalMonomialShuffle i (liftPanelMonomial S K)).val := by
  rw [logicalMonomialShuffle_reads]
  change (K.val.map (childPanelEmbedding S i)).map _ =
    (K.val.map (Embedding.subtype fun p => p ∈ S)).map _
  rw [Finset.map_map,Finset.map_map]
  rfl

theorem translatedMonomial_coordinates (S : Finset LogicalColumnAddress) (i : Fin 64)
    (K : {K : Finset S // K.Nonempty}) :
    (logicalMonomialShuffle i (liftPanelMonomial S K)).val ⊆ logicalParentPanel S := by
  rw [← translatedMonomial_underlying]
  intro p hp
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp hp
  exact j.property

noncomputable def restrictLogicalMonomialToPanel (T : Finset LogicalColumnAddress)
    (K : LogicalColumnMonomial) : Finset T := by
  classical
  exact Finset.univ.filter fun i => i.val ∈ K.val

theorem restrictLogicalMonomialToPanel_underlying (T : Finset LogicalColumnAddress)
    (K : LogicalColumnMonomial) (hK : K.val ⊆ T) :
    (restrictLogicalMonomialToPanel T K).map (Embedding.subtype fun p => p ∈ T) = K.val := by
  classical
  ext p
  constructor
  · intro hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp hp
    exact (Finset.mem_filter.mp hi).2
  · intro hp
    exact Finset.mem_map.mpr ⟨⟨p,hK hp⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hp⟩,rfl⟩

theorem restrictLogicalMonomialToPanel_injOn (T : Finset LogicalColumnAddress) :
    Set.InjOn (restrictLogicalMonomialToPanel T) {K | K.val ⊆ T} := by
  intro K hK L hL h
  apply Subtype.ext
  rw [← restrictLogicalMonomialToPanel_underlying T K hK,h,
    restrictLogicalMonomialToPanel_underlying T L hL]

theorem restrict_translatedMonomial_exact (S : Finset LogicalColumnAddress) (i : Fin 64)
    (K : {K : Finset S // K.Nonempty}) :
    restrictLogicalMonomialToPanel (logicalParentPanel S) (logicalMonomialShuffle i (liftPanelMonomial S K)) =
      translatePanelMonomial S i K := by
  apply Finset.map_injective (Embedding.subtype fun p => p ∈ logicalParentPanel S)
  rw [restrictLogicalMonomialToPanel_underlying _ _ (translatedMonomial_coordinates S i K),
    translatedMonomial_underlying]

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

/-! The actual 64-child count on one finite parent tape panel. This
implements the coefficient joins, including zero-padding of only
the absent transported monomials. The output is the real finite
mean-square estimate, not an assumed variance bound. -/

open Set Finset Function
open scoped BigOperators

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

noncomputable def panelCountActual (S : Finset LogicalColumnAddress)
    (U : Set (S → Bool)) [DecidablePred (· ∈ U)] (v : logicalParentPanel S → Bool) : ℕ :=
  ((Finset.univ : Finset (Fin 64)).filter (fun i => v ∘ childPanelEmbedding S i ∈ U)).card

theorem panelCountActual_reads (S : Finset LogicalColumnAddress)
    (U : Set (S → Bool)) [DecidablePred (· ∈ U)] (z : LogicalColumnTape) :
    countActualLogicalChildren (logicalPanelRead S ⁻¹' U) z =
      panelCountActual S U (logicalPanelRead (logicalParentPanel S) z) := by
  classical
  unfold countActualLogicalChildren panelCountActual
  congr 1
  apply Finset.filter_congr
  intro i _
  change logicalPanelRead S (logicalShuffledChild i z) ∈ U ↔
    logicalPanelRead (logicalParentPanel S) z ∘ childPanelEmbedding S i ∈ U
  rw [logicalChildPanel_read]

theorem panelCountActual_indicator_sum (S : Finset LogicalColumnAddress)
    (U : Set (S → Bool)) [DecidablePred (· ∈ U)] (v : logicalParentPanel S → Bool) :
    (panelCountActual S U v : ℝ) =
      ∑ i : Fin 64, actualIndicatorWord U (v ∘ childPanelEmbedding S i) := by
  unfold panelCountActual actualIndicatorWord
  rw [← Finset.sum_filter]
  simp

section OriginalPanel

variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem nonemptyPanelMonomials_image :
    (Finset.univ : Finset {K : Finset I // K.Nonempty}).image Subtype.val =
      (Finset.univ : Finset (Finset I)).erase ∅ := by
  ext K
  simp only [Finset.mem_image,Finset.mem_erase,Finset.mem_univ,and_true,true_and]
  constructor
  · rintro ⟨L,rfl⟩
    exact L.property.ne_empty
  · intro h
    exact ⟨⟨K,Finset.nonempty_iff_ne_empty.mpr h⟩,rfl⟩

private theorem sum_originalNonempty (g : Finset I → ℝ) :
    (∑ K : {K : Finset I // K.Nonempty}, g K.val) =
      ∑ K ∈ (Finset.univ : Finset (Finset I)).erase ∅, g K := by
  classical
  rw [← nonemptyPanelMonomials_image]
  exact (Finset.sum_image Subtype.val_injective.injOn).symm

theorem originalPanel_centeredWalsh (U : Set (I → Bool)) [DecidablePred (· ∈ U)]
    (x : I → Bool) :
    actualIndicatorWord U x - actualFiniteDensity U =
      ∑ K : {K : Finset I // K.Nonempty},
        actualWalshCoefficient (actualIndicatorWord U) K.val * walshFinite K.val x := by
  classical
  rw [sum_originalNonempty (fun K => actualWalshCoefficient (actualIndicatorWord U) K * walshFinite K x)]
  have h := Finset.sum_erase_add (Finset.univ : Finset (Finset I))
    (fun K => actualWalshCoefficient (actualIndicatorWord U) K * walshFinite K x)
    (Finset.mem_univ ∅)
  have hE := actualFiniteWalshExpansion (actualIndicatorWord U) x
  have h0 : actualWalshCoefficient (actualIndicatorWord U) ∅ * walshFinite ∅ x =
      actualFiniteDensity U := by
    simp [actualWalshCoefficient,actualFiniteDensity,walshFinite]
  rw [h0,← hE] at h
  linarith

end OriginalPanel

noncomputable def panelOriginalMonomials (S : Finset LogicalColumnAddress) : Finset LogicalColumnMonomial := by
  classical
  exact (Finset.univ : Finset {K : Finset S // K.Nonempty}).image (liftPanelMonomial S)

noncomputable def panelOriginalCoefficient (S : Finset LogicalColumnAddress)
    (U : Set (S → Bool)) [DecidablePred (· ∈ U)] : LogicalColumnMonomial → ℝ :=
  Function.extend (liftPanelMonomial S)
    (fun K => actualWalshCoefficient (actualIndicatorWord U) K.val) (fun _ => 0)

theorem panelOriginalCoefficient_reads (S : Finset LogicalColumnAddress)
    (U : Set (S → Bool)) [DecidablePred (· ∈ U)] (K : {K : Finset S // K.Nonempty}) :
    panelOriginalCoefficient S U (liftPanelMonomial S K) =
      actualWalshCoefficient (actualIndicatorWord U) K.val :=
  (liftPanelMonomial S).injective.extend_apply _ _ _

theorem panelOriginalCoefficient_energy (S : Finset LogicalColumnAddress)
    (U : Set (S → Bool)) [DecidablePred (· ∈ U)] :
    (∑ u ∈ panelOriginalMonomials S, (panelOriginalCoefficient S U u)^2) =
      actualFiniteDensity U * (1-actualFiniteDensity U) := by
  classical
  unfold panelOriginalMonomials
  rw [Finset.sum_image (liftPanelMonomial S).injective.injOn]
  simp_rw [panelOriginalCoefficient_reads]
  rw [sum_originalNonempty (fun K => (actualWalshCoefficient (actualIndicatorWord U) K)^2)]
  exact actualFiniteIndicatorWalshVariance U

private theorem evalTransportedSupportOne (C : Finset LogicalColumnMonomial)
    (a F : LogicalColumnMonomial → ℝ) (i : Fin 64) :
    (∑ t ∈ transportedSupport C logicalMonomialShuffle,
        childCoefficient C logicalMonomialShuffle a i t * F t) =
      ∑ u ∈ C, a u * F (logicalMonomialShuffle i u) := by
  classical
  let p := logicalMonomialShuffle i
  let D := C.image p
  have hSub : D ⊆ transportedSupport C logicalMonomialShuffle := by
    intro t ht
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ i,ht⟩
  calc
    _ = ∑ t ∈ D, childCoefficient C logicalMonomialShuffle a i t * F t := by
      symm
      apply Finset.sum_subset hSub
      intro t _ ht
      have hOff : p.symm t ∉ C := by
        intro hc
        exact ht (Finset.mem_image.mpr ⟨p.symm t,hc,p.apply_symm_apply t⟩)
      change (if p.symm t ∈ C then a (p.symm t) else 0) * F t = 0
      rw [ite_eq_right hOff,zero_mul]
    _ = _ := by
      change (∑ t ∈ C.image p, childCoefficient C logicalMonomialShuffle a i t * F t) = _
      rw [Finset.sum_image p.injective.injOn]
      apply Finset.sum_congr rfl
      intro u hu
      change (if p.symm (p u) ∈ C then a (p.symm (p u)) else 0) * F (p u) = a u * F (p u)
      rw [p.symm_apply_apply,ite_eq_left hu]

theorem actualFinitePanelChildCount_centered_expansion (S : Finset LogicalColumnAddress)
    (U : Set (S → Bool)) [DecidablePred (· ∈ U)] (v : logicalParentPanel S → Bool) :
    (panelCountActual S U v : ℝ) - 64 * actualFiniteDensity U =
      ∑ t ∈ transportedSupport (panelOriginalMonomials S) logicalMonomialShuffle,
        (∑ i : Fin 64, childCoefficient (panelOriginalMonomials S) logicalMonomialShuffle
          (panelOriginalCoefficient S U) i t) *
        walshFinite (restrictLogicalMonomialToPanel (logicalParentPanel S) t) v := by
  classical
  let C := panelOriginalMonomials S
  let D := transportedSupport C logicalMonomialShuffle
  let a := panelOriginalCoefficient S U
  let F (t : LogicalColumnMonomial) :=
    walshFinite (restrictLogicalMonomialToPanel (logicalParentPanel S) t) v
  have hOne (i : Fin 64) :
      actualIndicatorWord U (v ∘ childPanelEmbedding S i) - actualFiniteDensity U =
        ∑ u ∈ C, a u * F (logicalMonomialShuffle i u) := by
    rw [originalPanel_centeredWalsh]
    unfold C panelOriginalMonomials
    rw [Finset.sum_image (liftPanelMonomial S).injective.injOn]
    apply Finset.sum_congr rfl
    intro K _
    change _ = panelOriginalCoefficient S U (liftPanelMonomial S K) *
      walshFinite (restrictLogicalMonomialToPanel (logicalParentPanel S)
        (logicalMonomialShuffle i (liftPanelMonomial S K))) v
    rw [panelOriginalCoefficient_reads,restrict_translatedMonomial_exact]
    rw [translatePanelMonomial,walshFinite_under_panel_embedding]
  have hCount : (∑ _ : Fin 64, actualFiniteDensity U) = 64 * actualFiniteDensity U := by
    simp [nsmul_eq_mul]
  change _ = ∑ t ∈ D, (∑ i : Fin 64, childCoefficient C logicalMonomialShuffle a i t) * F t
  calc
    _ = ∑ i : Fin 64, (actualIndicatorWord U (v ∘ childPanelEmbedding S i) - actualFiniteDensity U) := by
      rw [Finset.sum_sub_distrib,hCount,panelCountActual_indicator_sum]
    _ = ∑ i : Fin 64, ∑ t ∈ D, childCoefficient C logicalMonomialShuffle a i t * F t := by
      simp_rw [hOne,← evalTransportedSupportOne C a F]
      rfl
    _ = _ := by
      simp only [Finset.sum_mul]
      exact Finset.sum_comm

theorem actualFinitePanelChildCount_variance (S : Finset LogicalColumnAddress)
    (U : Set (S → Bool)) [DecidablePred (· ∈ U)] :
    (∑ v : logicalParentPanel S → Bool,
      ((panelCountActual S U v : ℝ) - 64 * actualFiniteDensity U)^2) /
        (Fintype.card (logicalParentPanel S → Bool) : ℝ) ≤
      252 * (actualFiniteDensity U * (1-actualFiniteDensity U)) := by
  classical
  let T := logicalParentPanel S
  let C := panelOriginalMonomials S
  let D := transportedSupport C logicalMonomialShuffle
  let a := panelOriginalCoefficient S U
  let b (t : LogicalColumnMonomial) := ∑ i : Fin 64, childCoefficient C logicalMonomialShuffle a i t
  let pull := restrictLogicalMonomialToPanel T
  have hCoords (t : LogicalColumnMonomial) (ht : t ∈ D) : t.val ⊆ T := by
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨K,_,rfl⟩ := Finset.mem_image.mp hu
    exact translatedMonomial_coordinates S i K
  have hInj : Set.InjOn pull ↑D :=
    fun _ hx _ hy h => restrictLogicalMonomialToPanel_injOn T (hCoords _ hx) (hCoords _ hy) h
  let coeff (K : Finset T) : ℝ :=
    if h : ∃ t ∈ D, pull t = K then b (Classical.choose h) else 0
  have hAt (t : LogicalColumnMonomial) (ht : t ∈ D) : coeff (pull t) = b t := by
    have h : ∃ u ∈ D, pull u = pull t := ⟨t,ht,rfl⟩
    have hx := Classical.choose_spec h
    have hsame := hInj hx.1 ht hx.2
    change (if h : ∃ u ∈ D, pull u = pull t then b (Classical.choose h) else 0) = b t
    rw [dite_eq_left h,hsame]
  have hExpansion (v : T → Bool) :
      (panelCountActual S U v : ℝ) - 64 * actualFiniteDensity U =
        ∑ K ∈ D.image pull, coeff K * walshFinite K v := by
    rw [actualFinitePanelChildCount_centered_expansion,Finset.sum_image hInj]
    exact Finset.sum_congr rfl fun t ht => by rw [hAt t ht]
  simp_rw [hExpansion]
  rw [actualSparseWalshEnergy,Finset.sum_image hInj]
  have hMass :
      (∑ t ∈ D, (coeff (pull t))^2) = ∑ t ∈ D, (b t)^2 := by
    exact Finset.sum_congr rfl fun t ht => by rw [hAt t ht]
  rw [hMass,← panelOriginalCoefficient_energy S U]
  exact actualSteifer_logicalMonomialExpansion_bound C a

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

/-! The literal Steifer contraction at the actual Haar probability.
The finite threshold proof uses 23² versus 252. Approximation then
recovers q ≤ 1/8, without replacing the actual shuffle or measure. -/

open Set Finset MeasureTheory
open scoped BigOperators ENNReal

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

theorem actualLogicalHaar_panel_pullback_real (S : Finset LogicalColumnAddress)
    (U : Set (S → Bool)) [DecidablePred (· ∈ U)] :
    actualLogicalHaar.real (logicalPanelRead S ⁻¹' U) = actualFiniteDensity U := by
  classical
  let V : Finset (S → Bool) := Finset.univ.filter (· ∈ U)
  have hV : (↑V : Set (S → Bool)) = U := by
    ext v
    simp [V]
  have h := sum_measureReal_preimage_singleton (μ := actualLogicalHaar) V
    (f := logicalPanelRead S) (fun v _ => logicalPanelCell_measurable S v)
  rw [hV] at h
  rw [← h]
  change (∑ v ∈ V, actualLogicalHaar.real (logicalPanelCell S v)) = _
  have hValue (v : S → Bool) : actualLogicalHaar.real (logicalPanelCell S v) =
      (Fintype.card (S → Bool) : ℝ)⁻¹ := by
    rw [measureReal_def,logicalPanelCell_uniform,ENNReal.toReal_inv,ENNReal.toReal_natCast]
  simp_rw [hValue]
  unfold actualFiniteDensity actualIndicatorWord
  rw [← Finset.sum_filter]
  change _ = (∑ _ ∈ V, (1 : ℝ)) / _
  rw [div_eq_mul_inv,Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => (one_mul _).symm

theorem actualFiniteLogicalThirtyTwoContraction
    (A : Set LogicalColumnTape) (_mA : MeasurableSet A) (hA : FiniteLogicalPanelEvent A)
    (hDensity : actualLogicalHaar.real A ≤ 9/64) :
    actualLogicalHaar.real (logicalThirtyTwoHits A) ≤ (actualLogicalHaar.real A)/2 := by
  classical
  obtain ⟨S,U,rfl⟩ := finitePanelEvent_actual_pullback hA
  let T := logicalParentPanel S
  let V : Set (T → Bool) := {v | 32 ≤ panelCountActual S U v}
  let q := actualFiniteDensity U
  let z := actualFiniteDensity V
  let M : ℝ := Fintype.card (T → Bool)
  have hM : 0 < M := by unfold M; positivity
  have hq : q ≤ 9/64 := by
    rw [actualLogicalHaar_panel_pullback_real] at hDensity
    exact hDensity
  have h0q : 0 ≤ q := by
    change 0 ≤ actualFiniteDensity U
    rw [← actualLogicalHaar_panel_pullback_real S]
    exact ENNReal.toReal_nonneg
  have hTail : logicalThirtyTwoHits (logicalPanelRead S ⁻¹' U) = logicalPanelRead T ⁻¹' V := by
    ext x
    change (32 ≤ countActualLogicalChildren (logicalPanelRead S ⁻¹' U) x) ↔
      32 ≤ panelCountActual S U (logicalPanelRead T x)
    rw [panelCountActual_reads]
  rw [hTail,actualLogicalHaar_panel_pullback_real,actualLogicalHaar_panel_pullback_real]
  change z ≤ q/2
  have hPointwise (v : T → Bool) :
      529 * actualIndicatorWord V v ≤ ((panelCountActual S U v : ℝ) - 64*q)^2 := by
    by_cases hv : v ∈ V
    · have hv' : (32 : ℝ) ≤ (panelCountActual S U v : ℝ) := by
        have hn : 32 ≤ panelCountActual S U v := hv
        exact_mod_cast hn
      have h23 : 23 ≤ (panelCountActual S U v : ℝ) - 64*q := by linarith
      have hPos : 0 ≤ (panelCountActual S U v : ℝ) - 64*q + 23 := by linarith
      have hProd := mul_nonneg (sub_nonneg.mpr h23) hPos
      simp only [actualIndicatorWord,ite_eq_left hv,mul_one]
      nlinarith
    · simpa only [actualIndicatorWord,ite_eq_right hv,mul_zero] using
        sq_nonneg ((panelCountActual S U v : ℝ) - 64*q)
  have hMean :
      529*z ≤ (∑ v : T → Bool, ((panelCountActual S U v : ℝ)-64*q)^2) / M := by
    change 529*((∑ v : T → Bool, actualIndicatorWord V v) / M) ≤ _
    rw [← mul_div_assoc,mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun v _ => hPointwise v) hM.le
  have hVariance : (∑ v : T → Bool, ((panelCountActual S U v : ℝ)-64*q)^2) / M ≤
      252*(q*(1-q)) := actualFinitePanelChildCount_variance S U
  have hCap : 252*(q*(1-q)) ≤ 252*q := by nlinarith [sq_nonneg q]
  have hFinal := hMean.trans (hVariance.trans hCap)
  linarith

theorem actualSteiferBorelThirtyTwoContraction
    (A : Set LogicalColumnTape) (mA : MeasurableSet A) (hA : actualLogicalHaar.real A ≤ 1/8) :
    actualLogicalHaar.real (logicalThirtyTwoHits A) ≤ (actualLogicalHaar.real A)/2 :=
  actualBorelThirtyTwoContraction_from_finitePanelSlack actualFiniteLogicalThirtyTwoContraction A mA hA

end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

#print axioms InvariantsUniversality.SmoothFiber9416.SteiferActualColumns.actualSteiferBorelThirtyTwoContraction

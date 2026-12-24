import IUPrimeExtensionIdealCore

open Set Function Filter MeasureTheory
open scoped Topology Classical
namespace InvariantsUniversality.PrimeExtension

noncomputable def boolCode {Ω : Type*} (s : Set Ω) : Bits Ω := fun i => decide (i ∈ s)

@[simp] theorem support_boolCode {Ω : Type*} (s : Set Ω) : bitsSupport (boolCode s) = s := by
  ext i
  simp [bitsSupport,boolCode]

theorem measurable_bit_code {X : Type*} [MeasurableSpace X] {P : X → Prop}
    (h : MeasurableSet {x | P x}) : Measurable (fun x => (decide (P x) : Bool)) := by
  classical
  have e : (fun x => (decide (P x) : Bool)) = Set.piecewise {x | P x}
      (fun _ => true) (fun _ => false) := by
    funext x
    by_cases h : P x <;> simp [Set.piecewise,h]
  rw [e]
  exact measurable_const.piecewise h measurable_const

theorem primeCompose_borel {I J : BitIdeal ℕ} (hi : I.Borel) (hj : J.Borel) :
    (primeCompose I J).Borel := by
  let row : ℕ → Cantor → Cantor := fun n x => boolCode (rowTouches (bitsSupport x) n)
  have hmrow (n : ℕ) : Measurable (row n) := by
    apply Measurable.of_eval
    intro m
    apply measurable_bit_code
    change MeasurableSet {x : Cantor | ∃ k, x (tripleIndex n m k) = true}
    rw [show {x : Cantor | ∃ k, x (tripleIndex n m k) = true} =
      ⋃ k, {x : Cantor | x (tripleIndex n m k) = true} by ext x; simp]
    refine MeasurableSet.iUnion (fun k => ?_)
    change MeasurableSet ((fun x : Cantor => x (tripleIndex n m k)) ⁻¹' {true})
    exact (measurable_pi_apply (tripleIndex n m k)) (measurableSet_singleton true)
  let g : Cantor → Cantor := fun x => boolCode (nonSmallRows J (bitsSupport x))
  have hmg : Measurable g := by
    apply Measurable.of_eval
    intro n
    apply measurable_bit_code
    have he : {x : Cantor | n ∈ nonSmallRows J (bitsSupport x)} =
        (row n ⁻¹' J.codes)ᶜ := by
      ext x
      change rowTouches (bitsSupport x) n ∉ J.sets ↔ bitsSupport (row n x) ∉ J.sets
      simp [row]
    rw [he]
    exact ((hmrow n) hj).compl
  have eq : (primeCompose I J).codes = g ⁻¹' I.codes := by
    ext x
    change nonSmallRows J (bitsSupport x) ∈ I.sets ↔ bitsSupport (g x) ∈ I.sets
    simp [g]
  rw [BitIdeal.Borel,eq]
  exact hmg hi

theorem prime_free_columns_inject {F : Set ℕ}
    (h : JPCube.LocalFree jpColumn F) :
    ∃ e : ℕ → ℕ, Injective e ∧ (∀ i, e i ∈ F) ∧
      (∀ i, jpColumn (e i) = jpColumn i) := by
  let a (p : ℕ × ℕ) := Set.Infinite.natEmbedding (F ∩ jpColumn ⁻¹' {p}) (h p)
  let e : ℕ → ℕ := fun i => (a (jpColumn i) (jpSlot i)).val
  have heF (i : ℕ) : e i ∈ F := (a _ _).property.1
  have heC (i : ℕ) : jpColumn (e i) = jpColumn i := (a _ _).property.2
  refine ⟨e,?_,heF,heC⟩
  intro i j hij
  have hc : jpColumn i = jpColumn j := (heC i).symm.trans (hij ▸ heC j)
  have hs : jpSlot i = jpSlot j := by
    apply (a (jpColumn i)).injective
    apply Subtype.ext
    change e i = (a (jpColumn i) (jpSlot j)).val
    rw [hc]
    exact hij
  rw [← tripleIndex_recover i,← tripleIndex_recover j,hc,hs]

noncomputable def columnFill (a : Cantor) (e : ℕ → ℕ) (x : Cantor) : Cantor :=
  fun i => if i ∈ range e then x (invFun e i) else a i

theorem columnFill_continuous (a : Cantor) (e : ℕ → ℕ) :
    Continuous (columnFill a e) := by
  apply continuous_pi
  intro i
  by_cases h : i ∈ range e
  · simpa [columnFill,h] using (continuous_apply (invFun e i) :
      Continuous (fun x : Cantor => x (invFun e i)))
  · simpa [columnFill,h] using (continuous_const : Continuous (fun _ : Cantor => a i))

@[simp] theorem columnFill_read {a : Cantor} {e : ℕ → ℕ} (he : Injective e)
    (x : Cantor) (i : ℕ) : columnFill a e x (e i) = x i := by
  simp [columnFill,Function.leftInverse_invFun he i]

theorem columnFill_injective (a : Cantor) {e : ℕ → ℕ} (he : Injective e) :
    Injective (columnFill a e) := by
  intro x y h
  funext i
  simpa [columnFill_read he] using congrFun h (e i)

theorem columnFill_into_cube {F : Set ℕ} {e : ℕ → ℕ} (hf : ∀ i,e i ∈ F) (a : Cantor) :
    range (columnFill a e) ⊆ JPCube.cube a F := by
  rintro _ ⟨x,rfl⟩ i hi
  have hr : i ∉ range e := by rintro ⟨k,rfl⟩; exact hi (hf k)
  simp [columnFill,hr]

def changedColumns (x y : Cantor) : Set (ℕ × ℕ) :=
  jpColumn '' bitsDiff x y

theorem columnFill_preserves_columns {e : ℕ → ℕ} (he : Injective e)
    (hc : ∀ i,jpColumn (e i) = jpColumn i) (a x y : Cantor) :
    changedColumns (columnFill a e x) (columnFill a e y) = changedColumns x y := by
  ext p
  constructor
  · rintro ⟨i,hi,rfl⟩
    by_cases h : i ∈ range e
    · obtain ⟨k,rfl⟩ := h
      refine ⟨k,?_,(hc k).symm⟩
      simpa only [bitsDiff,mem_ofPred_eq,columnFill_read he] using hi
    · exfalso
      change columnFill a e x i ≠ columnFill a e y i at hi
      exact hi (by
        unfold columnFill
        simp only [show ¬ i ∈ range e from h,ite_false])
  · rintro ⟨i,hi,rfl⟩
    refine ⟨e i,?_,hc i⟩
    simpa only [bitsDiff,mem_ofPred_eq,columnFill_read he] using hi

theorem mem_changedColumns (x y : Cantor) (n m : ℕ) :
    (n,m) ∈ changedColumns x y ↔ m ∈ rowTouches (bitsDiff x y) n := by
  constructor
  · rintro ⟨i,hi,eq⟩
    refine ⟨jpSlot i,?_⟩
    have hh := tripleIndex_recover i
    rw [eq] at hh
    simpa only [hh] using hi
  · rintro ⟨k,hk⟩
    exact ⟨tripleIndex n m k,hk,jpColumn_tripleIndex n m k⟩

theorem primeCompose_columns_determine (I J : BitIdeal ℕ) {x y z t : Cantor}
    (h : changedColumns x y = changedColumns z t) :
    (primeCompose I J).Rel x y ↔ (primeCompose I J).Rel z t := by
  have e (n : ℕ) : rowTouches (bitsDiff x y) n = rowTouches (bitsDiff z t) n := by
    ext m
    rw [← mem_changedColumns,← mem_changedColumns,h]
  have e' : nonSmallRows J (bitsDiff x y) = nonSmallRows J (bitsDiff z t) := by
    ext n
    change rowTouches (bitsDiff x y) n ∉ J.sets ↔ rowTouches (bitsDiff z t) n ∉ J.sets
    rw [e]
  change nonSmallRows J (bitsDiff x y) ∈ I.sets ↔ nonSmallRows J (bitsDiff z t) ∈ I.sets
  rw [e']

theorem primeCompose_has_actual_column_copy (I J : BitIdeal ℕ)
    {A : Set Cantor} (ha : MeasurableSet A)
    (hlarge : ¬ IsMeagre A ∨ 0 < JPCube.fairHaar A) :
    ∃ f : Cantor → Cantor, Continuous f ∧ Injective f ∧ range f ⊆ A ∧
      (∀ x y, changedColumns (f x) (f y) = changedColumns x y) ∧
      (∀ x y, (primeCompose I J).Rel (f x) (f y) ↔ (primeCompose I J).Rel x y) := by
  have h : ∃ a F, JPCube.LocalFree jpColumn F ∧ JPCube.cube a F ⊆ A :=
    hlarge.elim (JPCube.exists_cube_of_nonmeagre jp_column_infinite ha)
      (JPCube.exists_cube_of_pos_haar jp_column_infinite ha)
  obtain ⟨a,F,hfree,hA⟩ := h
  obtain ⟨e,he,hF,hC⟩ := prime_free_columns_inject hfree
  exact ⟨columnFill a e,columnFill_continuous a e,columnFill_injective a he,
    (columnFill_into_cube hF a).trans hA,columnFill_preserves_columns he hC a,
    fun x y => primeCompose_columns_determine I J (columnFill_preserves_columns he hC a x y)⟩

end InvariantsUniversality.PrimeExtension

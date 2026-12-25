import IU232Native
import IU211Sections

/-! The finite heads of §2.1.1 on the tape and paired laws of §2.3.2. -/
open Set Filter Function MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped Classical
namespace InvariantsUniversality.PrimeExtension.SingleRows
open InvariantsUniversality.RowPermutation (C Ω μ)
noncomputable section

section Haar
attribute [local instance] JPCube.boolXor

private theorem half_translate (a : C) :
    RowPermutation.rowLaw.map (a + ·) = RowPermutation.rowLaw := by
  let b (j : ℕ) (v : Bool) := if a j then !v else v
  have m (j) : Measurable (b j) := measurable_of_countable _
  change RowPermutation.rowLaw.map (fun x j => b j (x j)) = RowPermutation.rowLaw
  rw [Measure.infinitePi_map_pi _ m]
  congr 1
  funext j
  rw [map_bernoulliMeasure' _ _ (m j)]
  have h : unitInterval.symm (⟨1/2, by constructor <;> norm_num⟩ : unitInterval) =
      ⟨1/2, by constructor <;> norm_num⟩ := by
    ext
    change (1:ℝ) - 1/2 = 1/2
    norm_num
  simp only [bernoulliMeasure_def,h]
  cases e : a j <;> simp only [b,e]
  · rfl
  · exact add_comm _ _

theorem rowLaw_eq_fairHaar : RowPermutation.rowLaw = JPCube.fairHaar := by
  let : Measure.IsAddLeftInvariant RowPermutation.rowLaw := ⟨half_translate⟩
  exact ((Measure.addHaarMeasure_eq_iff (⊤ : TopologicalSpace.PositiveCompacts C)
    RowPermutation.rowLaw).mpr (by
      change RowPermutation.rowLaw univ = 1
      exact measure_univ)).symm
end Haar

def actualOne : Reading → Filter Ω
  | .probability => ae μ
  | .category => residual Ω

def actualPair : Reading → Filter (Ω × Ω)
  | .probability => ae (μ.prod μ)
  | .category => residual (Ω × Ω)

theorem map_rows_pair (r : Reading) :
    Filter.map (Prod.map rows rows) (law r).two = actualPair r := by
  refine (reshape r).trans ?_
  cases r
  · simp only [actualPair,RowPermutation.μ,rowLaw_eq_fairHaar,rowLaw]
  · rfl

private theorem first_ae {X : Type} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] : Filter.map Prod.fst (ae (ν.prod ν)) = ae ν := by
  apply le_antisymm quasiMeasurePreserving_fst.tendsto_ae
  intro s h
  have hp : ∀ᵐ p ∂ν.prod ν, p.1 ∈ s := h
  exact (ae_ae_of_ae_prod hp).mono fun _ hx => hx.exists.choose_spec

theorem map_rows_one (r : Reading) : Filter.map rows (law r).one = actualOne r := by
  cases r
  · have h := congrArg (Filter.map (Prod.fst : Ω × Ω → Ω)) (map_rows_pair .probability)
    rw [Filter.map_map,actualPair,first_ae] at h
    change Filter.map rows (ae JPCube.fairHaar) = ae μ
    rw [← first_ae JPCube.fairHaar,Filter.map_map]
    exact h
  · exact rows.residual_map_eq

private def family (A : Roster) : RowCore.Family := fun x => A.labels (rows.symm x)

private theorem listed (r : Reading) (A : Roster) : RowCore.Listed (actualOne r) (family A) := by
  let e (i : ℕ) (x : (univ : Set Ω)) : Unit ⊕ C :=
    if rows.symm x.val ∈ A.dom i then Sum.inr (A.val i (rows.symm x.val)) else Sum.inl ()
  refine RowCore.listed_of_subtype ?_ univ_mem e ?_ ?_
  · intro x
    refine (countable_range fun i => A.val i (rows.symm x)).mono ?_
    rintro v ⟨i,_,h⟩
    exact ⟨i,h⟩
  · intro i
    have m : Measurable (fun x : (univ : Set Ω) => rows.symm x.val) :=
      rows.symm.measurable.comp measurable_subtype_coe
    exact Measurable.ite (m (A.md i)) (measurable_inr.comp ((A.mv i).comp m)) measurable_const
  · intro x v
    apply exists_congr
    intro i
    by_cases h : rows.symm x.val ∈ A.dom i <;> simp [e,h]

private theorem bit_inv (A : Roster)
    (inv : ∀ x y, Moves .bits x y → A.labels x = A.labels y) :
    RowCore.BitChanges (family A) := by
  intro x y h
  apply inv
  change ∀ i, {j | rows (rows.symm x) i j ≠ rows (rows.symm y) i j}.Finite
  rwa [rows.apply_symm_apply,rows.apply_symm_apply]

private theorem perm_inv (A : Roster)
    (inv : ∀ x y, Moves .perm x y → A.labels x = A.labels y) :
    RowCore.ByParts (fun _ => ()) (family A) := by
  intro σ _ x
  symm
  apply inv
  refine ⟨σ,fun i j => ?_⟩
  change rows (rows.symm x) (σ i) j = rows (rows.symm (RowPermutation.act σ x)) i j
  rw [rows.apply_symm_apply,rows.apply_symm_apply]
  rfl

private theorem core (r : Reading) (σ : Action) (A : Roster)
    (inv : ∀ x y, Moves σ x y → A.labels x = A.labels y) :
    RowCore.Rowcore (actualOne r) ∅ (fun _ : Unit => family A) := by
  let part : ℕ → Unit := fun _ => ()
  have inf (i : ℕ) : {j | part j = part i}.Infinite := by
    simp [part]
    exact infinite_univ
  cases σ <;> cases r
  · exact RowCore.rowcore_bit_probability (fun _ => listed .probability A)
      (fun _ => bit_inv A inv) countable_empty
  · exact RowCore.rowcore_bit_category (fun _ => listed .category A)
      (fun _ => bit_inv A inv) countable_empty
  · exact RowCore.rowcore_perm_probability (part := part) inf
      (fun _ => listed .probability A) (fun _ => perm_inv A inv)
  · exact RowCore.rowcore_perm_category (part := part) inf
      (fun _ => listed .category A) (fun _ => perm_inv A inv)

private theorem section_eq (r : Reading) (A : Roster) (F : Finset ℕ) (x : Tape) :
    RowCore.sectionList (actualOne r) (family A) F (rows x) = retained (law r) A F x := by
  have e (y : Tape) : RowCore.mix F (rows x) (rows y) = rows (mix F x y) :=
    (rows_mix F y x).symm
  ext v
  simp only [RowCore.sectionList,← map_rows_one r,mem_ofPred_eq,eventually_map,
    family,e,rows.symm_apply_apply,retained]

private theorem piece_eq (r : Reading) (A : Roster) (F : Finset ℕ) (x : Tape) :
    RowCore.piece (actualOne r) (family A) F (rows x) = block (law r) A F x := by
  simp only [RowCore.piece,section_eq,block]

theorem actualLeastSupport (r : Reading) (σ : Action) : LeastSupport (law r) σ := by
  intro A inv
  have t : Tendsto rows (law r).one (actualOne r) := (map_rows_one r).le
  refine (t.eventually (core r σ A inv).typical).mono fun x hx => ?_
  have sp : RowCore.Splits (actualOne r) ∅ (family A) (rows x) := hx.1 ()
  refine ⟨fun S T => ?_,?_,fun S => ?_,?_⟩
  · have h := sp.meet_eq _ (RowCore.fin_head ∅ S) _ (RowCore.fin_head ∅ T)
    simpa only [← Finset.coe_inter,section_eq] using h
  · simpa only [piece_eq,family,rows.symm_apply_apply] using sp.whole
  · simpa only [section_eq,piece_eq,Finset.coe_subset] using
      sp.restricted _ (RowCore.fin_head ∅ S)
  · intro F G h
    rw [← piece_eq,← piece_eq]
    exact sp.disjoint h

end
#print axioms rowLaw_eq_fairHaar
#print axioms map_rows_pair
#print axioms map_rows_one
#print axioms actualLeastSupport
end InvariantsUniversality.PrimeExtension.SingleRows

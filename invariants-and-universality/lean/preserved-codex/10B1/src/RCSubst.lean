import RCEval
open Set Function Filter MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.GregoryFragment (ValueList EnumerationTest)
open InvariantsUniversality.HomogeneousHost
open EastonGround
noncomputable section
namespace InvariantsUniversality.RandomCollapse10B1

theorem val_subst (V W : ℕ → TapeName) {T : ValueList → ValueList}
    (mT : Measurable T) (he : ∀ i k, val V {t | T t i k = true} = W i k)
    {A : Set ValueList} (hA : MeasurableSet A) : val V (T ⁻¹' A) = val W A := by
  obtain ⟨c,rfl⟩ := EnumerationTest.exists_code_of_borel hA
  clear hA
  induction c with
  | atom i k b =>
    cases b
    · have h := (EnumerationTest.atom i k true).eval_borel
      rw [show {t | (EnumerationTest.atom i k false).eval t} =
          {t | (EnumerationTest.atom i k true).eval t}ᶜ by ext; simp [EnumerationTest.eval],
          preimage_compl,val_compl V (h.preimage mT),val_compl W h, val_code]
      exact congrArg (fun b : RO => bᶜ) (he i k)
    · exact (he i k).trans (val_bit W i k).symm
  | neg c ih =>
    change val V (T ⁻¹' {t | c.eval t}ᶜ) = val W {t | c.eval t}ᶜ
    rw [preimage_compl,val_compl _ (c.eval_borel.preimage mT),val_compl _ c.eval_borel,ih]
  | conjunction cs ih =>
    rw [show {t | (EnumerationTest.conjunction cs).eval t} = ⋂ i, {t | (cs i).eval t} by
      ext; simp [EnumerationTest.eval],preimage_iInter,
      val_iInter _ (fun i => (cs i).eval_borel.preimage mT),val_iInter _ (fun i => (cs i).eval_borel)]
    exact iInf_congr ih

theorem val_row (V : ℕ → TapeName) (i : ℕ) {A : Set Cantor} (h : MeasurableSet A) :
    val V ((· i) ⁻¹' A) = ev (V i) A :=
  val_subst V (fun _ => V i) (T := fun t _ => t i)
    (measurable_pi_iff.mpr fun _ => measurable_pi_apply i) (fun _ k => val_bit _ i k)
    (h.preimage (measurable_pi_apply 0))

theorem ev_map (z : TapeName) {f : Cantor → Cantor} (mf : Measurable f)
    {A : Set Cantor} (h : MeasurableSet A) :
    ev z (f ⁻¹' A) = ev (applyName f z) A :=
  val_subst (fun _ => z) (fun _ => applyName f z) (T := fun t _ => f (t 0))
    (measurable_pi_iff.mpr fun _ => mf.comp (measurable_pi_apply 0)) (fun _ _ => rfl)
    (h.preimage (measurable_pi_apply 0))

theorem ev_map_pair (z : TapeName) {f g : Cantor → Cantor} (mf : Measurable f) (mg : Measurable g)
    {A : Set (Cantor × Cantor)} (h : MeasurableSet A) :
    ev z ((fun r => (f r,g r)) ⁻¹' A) = pairEv (applyName f z) (applyName g z) A := by
  apply val_subst (fun _ => z) (duo (applyName f z) (applyName g z))
    (T := fun t => duo (f (t 0)) (g (t 0))) _ _
    (h.preimage ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)))
  · refine measurable_pi_iff.mpr fun i => ?_
    by_cases hi : i = 0
    · simp only [duo,hi,↓reduceIte]; exact mf.comp (measurable_pi_apply 0)
    · simp only [duo,hi,↓reduceIte]; exact mg.comp (measurable_pi_apply 0)
  · intro i k
    by_cases hi : i = 0 <;> simp only [duo,hi,↓reduceIte] <;> rfl

@[simp] theorem apply_id (z : TapeName) : applyName id z = z := funext (ev_bit z)

theorem ev_pair_imp (a b : TapeName) {A B : Set Cantor} {R : Set (Cantor × Cantor)}
    (mA : MeasurableSet A) (mB : MeasurableSet B) (mR : MeasurableSet R)
    (imp : ∀ r s, (r,s) ∈ R → r ∈ A → s ∈ B) :
    pairEv a b R ⊓ ev a A ≤ ev b B := by
  let V := duo a b
  rw [show ev a A = _ from (val_row V 0 mA).symm,
      show ev b B = _ from (val_row V 1 mB).symm]
  have h := mR.preimage ((measurable_pi_apply 0 : Measurable (fun t : ValueList => t 0)).prodMk
    (measurable_pi_apply 1))
  unfold pairEv
  rw [← val_inter (duo a b) h (mA.preimage (measurable_pi_apply 0))]
  exact val_mono V (h.inter (mA.preimage (measurable_pi_apply 0)))
    (mB.preimage (measurable_pi_apply 1)) (fun t ht => imp _ _ ht.1 ht.2)

theorem ev_countable {I : Type} [Countable I] (z : TapeName) {A : I → Set Cantor}
    (h : ∀ i, MeasurableSet (A i)) : ev z (⋃ i, A i) = ⨆ i, ev z (A i) := by
  cases isEmpty_or_nonempty I with
  | inl => simp
  | inr hI =>
    obtain ⟨e,he⟩ := exists_surjective_nat I
    rw [← he.iUnion_comp A, ev_iUnion _ (fun i => h (e i))]
    exact he.iSup_comp (fun i => ev z (A i))

theorem ev_ae (z : TapeName) (μ : Measure Cantor)
    (hr : randomBoolean μ z = ⊤) {A : Set Cantor} (m : MeasurableSet A)
    (h : ∀ᵐ r ∂μ, r ∈ A) : ev z A = ⊤ := by
  have hc := (random_iff _ _).mp hr Aᶜ m.compl (ae_iff.mp h)
  rwa [ev_compl z m,compl_eq_bot] at hc

theorem random_map (z : TapeName) (μ : Measure Cantor) {f : Cantor → Cantor} (mf : Measurable f) :
    randomBoolean μ z ≤ randomBoolean (μ.map f) (applyName f z) := by
  unfold randomBoolean
  refine le_iInf fun A => ?_
  obtain ⟨A,m,h⟩ := A
  rw [Measure.map_apply mf m] at h
  change randomBoolean μ z ≤ (ev (applyName f z) A)ᶜ
  rw [← ev_map z mf m]
  exact iInf_le (fun D : {D : Set Cantor // MeasurableSet D ∧ μ D = 0} => (ev z D.val)ᶜ)
    ⟨_,m.preimage mf,h⟩
end InvariantsUniversality.RandomCollapse10B1

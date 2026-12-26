import IU1077Mean
import IU1077Selector

set_option autoImplicit false
open scoped Classical Function
namespace IU1077
noncomputable section
open Set MeasureTheory Filter

variable {A Ω : Type} [Group A] [Countable A] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Group A] in
theorem mass_cut (μ : Measure Ω) [IsProbabilityMeasure μ] (b : Ω → A) :
    ∃ s : Finset A, (3 : ℝ)/4 < μ.real {x | b x ∈ s} := by
  let T (s : Finset A) := {x | b x ∈ s}
  have h : Monotone T := fun _ _ h _ hx => h hx
  have hh := tendsto_measure_iUnion_atTop (μ := μ) h
  have he : (⋃ s, T s) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨{b x},Finset.mem_singleton_self _⟩
  rw [he,measure_univ] at hh
  have hh' := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hh
  exact ((tendsto_order.mp hh').1 (3 / 4) (by norm_num)).exists

omit [Countable A] [Group A] in
theorem restricted_sum {b : Ω → A} (mb : ∀ a, MeasurableSet {x | b x = a})
    (s : Finset A) (S : Set Ω) (mS : MeasurableSet S) :
    μ.real ({x | b x ∈ s} ∩ S) = ∑ a ∈ s, μ.real ({x | b x = a} ∩ S) := by
  let f (a : A) := {x | b x = a} ∩ S
  have hd : (s : Set A).PairwiseDisjoint f := by
    intro i _ j _ h
    exact disjoint_left.mpr fun x hi hj => h
      ((show b x = i from hi.1).symm.trans (show b x = j from hj.1))
  have he : {x | b x ∈ s} ∩ S = ⋃ a ∈ s, f a := by ext; simp [f]
  rw [he]
  exact measureReal_biUnion_finset hd (fun a _ => (mb a).inter mS)

abbrev Letter := Fin 2 × Bool

def starts (r : A → Ω → F₂) (z : Letter) (a : A) :=
  {x | (r a x).toWord.head? = some z}

omit [Group A] [Countable A] in
theorem starts_meas {r : A → Ω → F₂} (mr : ∀ a w, MeasurableSet {x | r a x = w})
    (z : Letter) (a : A) : MeasurableSet (starts r z a) := by
  have he : starts r z a = ⋃ w : F₂,
      {x | r a x = w} ∩ {x | w.toWord.head? = some z} := by
    ext x
    simp [starts]
  rw [he]
  exact MeasurableSet.iUnion fun w => (mr a w).inter (MeasurableSet.const _)

omit [Group A] [Countable A] in
theorem mass_budget (μ : Measure Ω) [IsProbabilityMeasure μ]
    {r : A → Ω → F₂} (mr : ∀ a w, MeasurableSet {x | r a x = w}) (M : Average A) :
    ∑ z : Letter, M.get (fun a => μ.real (starts r z a)) ≤ 1 := by
  rw [← M.sum]
  apply le_trans _ (M.const 1).le
  apply M.mono
  intro a
  have hd : Pairwise (Disjoint on fun z => starts r z a) := by
    intro z z' h
    exact disjoint_left.mpr fun x hx hy =>
      h (Option.some.inj ((show (r a x).toWord.head? = some z from hx).symm.trans hy))
  rw [← measureReal_iUnion_fintype hd (fun z => starts_meas mr z a)]
  exact measureReal_le_one

omit [Countable A] in
theorem two_letters {r : A → Ω → F₂} (mr : ∀ a w, MeasurableSet {x | r a x = w})
    (i : Fin 2) {T : Ω → Ω} (pres : MeasurePreserving T μ μ)
    {b : Ω → A} (mb : ∀ a, MeasurableSet {x | b x = a})
    (hr : ∀ᵐ x ∂μ, ∀ a, r a (T x) = FreeGroup.of i * r (a*b x) x)
    (s : Finset A) (hs : 3/4 < μ.real {x | b x ∈ s}) (M : Average A) (ε : ℝ)
    (he : (s.card : ℝ) * ε ≤ 1/8) (hm : Approx M s ε) :
    1/2 < M.get (fun a => μ.real (starts r (i,true) a)) +
      M.get (fun a => μ.real (starts r (i,false) a)) := by
  let F (d a : A) := μ.real ({x | b x = d} ∩ starts r (i,false) a)
  let good := {x | b x ∈ s}
  have hbound (a : A) : μ.real good ≤ μ.real (starts r (i,true) a) +
      ∑ d ∈ s, F d (a*d) := by
    let C (d : A) := {x | b x = d} ∩ starts r (i,false) (a*d)
    have hu : good ≤ᵐ[μ] T ⁻¹' (starts r (i,true) a) ∪ ⋃ d ∈ s, C d := by
      filter_upwards [hr] with x hx
      intro h
      by_cases h' : (r (a*b x) x).toWord.head? = some (i,false)
      · exact Or.inr (mem_iUnion₂.mpr ⟨b x,h,rfl,h'⟩)
      apply Or.inl
      change (r a (T x)).toWord.head? = some (i,true)
      rw [hx]
      change (FreeGroup.mk [(i,true)] * r (a*b x) x).toWord.head? = _
      rw [FreeGroup.toWord_mk_mul_eq,Bool.not_true,ite_eq_right h']
      rfl
    have hle := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hu)).trans
      (measureReal_union_le _ _)
    rw [pres.measureReal_preimage (starts_meas mr _ _).nullMeasurableSet] at hle
    exact hle.trans (add_le_add le_rfl (measureReal_biUnion_finset_le s C))
  have hsum : (∑ d ∈ s, M.get (F d)) ≤ M.get (fun a => μ.real (starts r (i,false) a)) := by
    rw [← M.sum]
    apply M.mono
    intro a
    unfold F
    rw [← restricted_sum mb s _ (starts_meas mr _ _)]
    exact measureReal_mono inter_subset_right
  have hε : (∑ d ∈ s, M.get (fun a => F d (a*d))) ≤ (∑ d ∈ s, M.get (F d)) + 1/8 := by
    have hh := Finset.sum_le_sum (s := s) fun d hd =>
      hm d hd (F d) (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
    rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul] at hh
    exact hh.trans (add_le_add le_rfl he)
  have hfinal := (M.const (μ.real good)).symm.le.trans (M.mono hbound)
  rw [M.add,M.sum s (fun d a => F d (a*d))] at hfinal
  change 3 / 4 < μ.real good at hs
  linarith

/-- A pair of free shifts cannot admit countable fibres into an orbit
relation of a countable group with the finite averaging property. -/
theorem no_averaged_target {D X : Type} [Group D] [Countable D] [Infinite D]
    [MeasurableSpace X] [StandardBorelSpace X] [MulAction A X] [MeasurableConstSMul A X]
    (hav : Averages A)
    (e : F₂ →* Probe D) (he : Function.Injective e) (h1 : ∀ w, (e w).1 = 1)
    (u : Tape D → X) (mu : Measurable u) (cu : ∀ y, {x | u x = y}.Countable)
    (hu : ∀ w, ∀ᵐ x ∂fair (Probe D), ∃ a : A, a • u x = u (shift (e w) x)) : False := by
  let ν := fair (Probe D)
  obtain ⟨r,mr,hr⟩ := read_words (A := A) e he h1 u mu cu
  let T (i : Fin 2) := shift (e (FreeGroup.of i))
  let ok (i : Fin 2) (x : Tape D) := ∃ a : A, a • u x = u (T i x)
  have mm (i : Fin 2) (a : A) : MeasurableSet {x | a • u x = u (T i x)} :=
    measurableSet_eq_fun (mu.const_smul a) (mu.comp (shift_measurable _))
  have mok (i : Fin 2) : MeasurableSet {x | ok i x} := by
    unfold ok
    rw [ofPred_exists]
    exact MeasurableSet.iUnion (mm i)
  have sel (i : Fin 2) := select_borel (fun x (a : A) => ok i x → a • u x = u (T i x))
    (fun a => (mok i).imp (mm i a)) (by
      intro x
      by_cases h : ok i x
      · obtain ⟨a,ha⟩ := h
        exact ⟨a,fun _ => ha⟩
      exact ⟨1,fun h' => (h h').elim⟩)
  choose b mb hb using sel
  have hw (i : Fin 2) : ∀ᵐ x ∂ν, ∀ a, r a (T i x) = FreeGroup.of i * r (a*b i x) x := by
    filter_upwards [hr,hu (FreeGroup.of i)] with x hx hy
    exact hx _ _ (hb i x hy)
  choose s hs using (fun i : Fin 2 => mass_cut ν (b i))
  let S := Finset.univ.biUnion s
  have hS (i : Fin 2) : 3/4 < ν.real {x | b i x ∈ S} :=
    (hs i).trans_le (measureReal_mono (fun x hx => Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,hx⟩))
  let ε := (1/8 : ℝ) / (S.card + 1 : ℝ)
  have hp : 0 < (S.card : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
  have hep : 0 < ε := div_pos (by norm_num) hp
  have hε : (S.card : ℝ) * ε ≤ 1/8 := by
    have ht : ((S.card : ℝ) + 1) * ε = 1/8 := mul_div_cancel₀ _ hp.ne'
    linarith
  obtain ⟨M,hM⟩ := hav S ε hep
  have hpair (i : Fin 2) := two_letters mr i (shift_preserving (e (FreeGroup.of i)))
    (mb i) (hw i) S (hS i) M ε hε hM
  have h := mass_budget ν mr M
  unfold Letter at h
  rw [Fintype.sum_prod_type,Fin.sum_univ_two,Fintype.sum_bool,Fintype.sum_bool] at h
  linarith [hpair 0,hpair 1]

end
end IU1077

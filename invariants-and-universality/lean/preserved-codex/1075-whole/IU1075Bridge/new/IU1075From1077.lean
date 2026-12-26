import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Data.ZMod.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Measure.MeasuredSets
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Selected unmodified declarations from shalunov/math 25a08127b880ccd394e519f2bf9a79f6ecb13a41.
See slices.tsv for the line map. The complete public graph collides on FreeGroup.reduce. -/

set_option autoImplicit false
open scoped Classical Pointwise
namespace IU1077
noncomputable section
variable {D E : Type} [Group D] [Group E]

/-- The left Bernoulli shift on the full binary product. -/
def shift (d : D) (b : D → Bool) (a : D) := b (d⁻¹ * a)

theorem shift_mul (d e : D) (b : D → Bool) :
    shift (d*e) b = shift d (shift e b) := by
  funext a
  simp [shift, mul_assoc]

@[simp] theorem shift_one (b : D → Bool) : shift 1 b = b := by
  funext a
  simp [shift]

end
end IU1077


set_option autoImplicit false
open scoped Classical Pointwise ENNReal symmDiff
namespace IU1077
noncomputable section
open Function MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
variable {G K : Type} [Group G] [Group K]

def half : unitInterval := ⟨1 / 2,by constructor <;> norm_num⟩
def coin := bernoulliMeasure true false half
instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

def fair (G : Type) := Measure.infinitePi (fun _ : G => coin)
instance (G : Type) : IsProbabilityMeasure (fair G) := by unfold fair; infer_instance

theorem equal_coin (a : Bool) : coin {a} = unitInterval.toNNReal half := by
  have h : unitInterval.symm half = half := by
    apply Subtype.ext
    change (1 : ℝ) - 1 / 2 = 1 / 2
    norm_num
  cases a <;> simp [coin,h]

instance (G : Type) [Infinite G] [Countable G] : NullSingletonClass (fair G) where
  measure_singleton x := by
    by_contra hx
    have : Infinite (G → Bool) := Infinite.of_injective
      (fun g : G => fun a => decide (a = g)) (by
        intro a b h
        have hh := congrFun h a
        simpa using hh.symm)
    apply measure_ne_top (fair G) univ
    apply Set.infinite_univ.meas_eq_top
    refine ⟨fair G {x},hx,fun y _ => ?_⟩
    simp only [fair,Measure.infinitePi_singleton,equal_coin,le_refl]

theorem shift_measurable (g : G) : Measurable (shift g) :=
  measurable_pi_iff.mpr fun i => measurable_pi_apply (g⁻¹ * i)

theorem shift_preserving (g : G) : MeasurePreserving (shift g) (fair G) (fair G) :=
  ⟨shift_measurable g, Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : G => coin) (show Injective (g⁻¹ * ·) from fun _ _ => mul_left_cancel)⟩

/-- Disjoint translates of a finite set of coordinates exist in any infinite subgroup. -/
theorem separate_coordinates (H : Subgroup G) [Infinite H] (s : Finset G) :
    ∃ g ∈ H, Disjoint s (s.image (g⁻¹ * ·)) := by
  have hi : (H : Set G).Infinite := infinite_coe_iff.mp inferInstance
  obtain ⟨g,hg,hout⟩ := hi.exists_notMem_finite
    (s.finite_toSet.image2 (fun a b => a * b⁻¹) s.finite_toSet)
  refine ⟨g,hg,Finset.disjoint_left.mpr ?_⟩
  intro a ha h
  obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp h
  exact hout ⟨b,hb,_,ha,by simp⟩

theorem cylinder_independent (g : G) (s : Finset G)
    (h : Disjoint s (s.image (g⁻¹ * ·))) (B : Set (s → Bool)) (hB : MeasurableSet B) :
    let C := cylinder (α := fun _ : G => Bool) s B
    fair G (C ∩ shift g ⁻¹' Cᶜ) = fair G C * fair G Cᶜ := by
  let t := s.image (g⁻¹ * ·)
  let r (v : t → Bool) (a : s) := v ⟨g⁻¹ * a.val,Finset.mem_image_of_mem _ a.property⟩
  have mr : Measurable r := measurable_pi_iff.mpr fun a => measurable_pi_apply _
  have hi : iIndepFun (fun (i : G) (x : G → Bool) => x i) (fair G) :=
    iIndepFun_infinitePi (P := fun _ : G => coin) (X := fun _ x => x)
      (fun _ => measurable_id)
  have hst := hi.indepFun_finset s t h (fun i => measurable_pi_apply i)
  dsimp only
  rw [← (shift_preserving g).measure_preimage (hB.cylinder s).compl.nullMeasurableSet]
  exact hst.measure_inter_preimage_eq_mul B (r ⁻¹' Bᶜ) hB (mr hB.compl)

omit [Group G] in
theorem close_cylinder (A : Set (G → Bool)) (ha : MeasurableSet A) {ε : ℝ} (he : 0 < ε) :
    ∃ (s : Finset G) (B : Set (s → Bool)), MeasurableSet B ∧
      (fair G).real ((cylinder (α := fun _ : G => Bool) s B) ∆ A) < ε := by
  have h := exists_measure_symmDiff_lt_of_generateFrom_isSetRing
    (μ := fair G) (isSetRing_measurableCylinders (α := fun _ : G => Bool))
    ⟨{univ},countable_singleton _,singleton_subset_iff.mpr
      (univ_mem_measurableCylinders _),by simp⟩
    generateFrom_measurableCylinders.symm ha (ENNReal.ofReal_pos.mpr he)
  obtain ⟨C,hC,hw⟩ := h
  obtain ⟨s,B,hB,rfl⟩ := (mem_measurableCylinders _).mp hC
  refine ⟨s,B,hB,?_⟩
  simpa only [measureReal_def,ENNReal.toReal_ofReal he.le] using
    (ENNReal.toReal_lt_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mpr hw

/-- Ergodicity, including the a.e.-invariant case needed after a measurable transfer. -/
theorem ergodic_shift (H : Subgroup G) [Infinite H] (A : Set (G → Bool))
    (ha : MeasurableSet A) (hi : ∀ g ∈ H, ∀ᵐ x ∂fair G, x ∈ A ↔ shift g x ∈ A) :
    fair G A = 0 ∨ fair G Aᶜ = 0 := by
  by_contra! hp
  let μ := fair G
  have pa : 0 < μ.real A := lt_of_le_of_ne measureReal_nonneg
    (Ne.symm (mt (measureReal_eq_zero_iff (measure_ne_top μ A)).mp hp.1))
  have pb : 0 < μ.real Aᶜ := lt_of_le_of_ne measureReal_nonneg
    (Ne.symm (mt (measureReal_eq_zero_iff (measure_ne_top μ Aᶜ)).mp hp.2))
  let ε := min (μ.real A / 2) (min (μ.real Aᶜ / 2) (μ.real A * μ.real Aᶜ / 10))
  have he : 0 < ε := lt_min (by linarith) (lt_min (by linarith) (by nlinarith))
  obtain ⟨s,B,hB,hε⟩ := close_cylinder A ha he
  let C := cylinder (α := fun _ : G => Bool) s B
  have mc : MeasurableSet C := hB.cylinder s
  change μ.real (C ∆ A) < ε at hε
  obtain ⟨g,hg,hs⟩ := separate_coordinates H s
  have hu : (C ∩ shift g ⁻¹' Cᶜ) ≤ᵐ[μ] ((C ∆ A) ∪ (shift g ⁻¹' (C ∆ A))) := by
    filter_upwards [hi g hg] with x hx
    intro h
    by_cases hxa : x ∈ A
    · exact Or.inr (mem_symmDiff.mpr (Or.inr ⟨hx.mp hxa,h.2⟩))
    exact Or.inl (mem_symmDiff.mpr (Or.inl ⟨h.1,hxa⟩))
  have hb : μ.real C * μ.real Cᶜ ≤ μ.real (C ∆ A) + μ.real (C ∆ A) := by
    have hle := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hu)).trans
      (measureReal_union_le _ _)
    rw [(shift_preserving g).measureReal_preimage (mc.symmDiff ha).nullMeasurableSet] at hle
    have hid : μ (C ∩ shift g ⁻¹' Cᶜ) = μ C * μ Cᶜ := cylinder_independent g s hs B hB
    rw [hid,ENNReal.toReal_mul] at hle
    exact hle
  have ha' := abs_le.mp (abs_measureReal_sub_le_measureReal_symmDiff
    (μ := μ) mc.nullMeasurableSet ha.nullMeasurableSet)
  have h1 : μ.real A / 2 ≤ μ.real C := by linarith [show ε ≤ μ.real A / 2 from min_le_left _ _]
  have h2 : μ.real Aᶜ / 2 ≤ μ.real Cᶜ := by
    have hx : ε ≤ μ.real Aᶜ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith [measureReal_compl (μ := μ) ha, measureReal_compl (μ := μ) mc]
  have h3 : ε ≤ μ.real A * μ.real Aᶜ / 10 := (min_le_right _ _).trans (min_le_right _ _)
  nlinarith [mul_le_mul h1 h2 (by linarith) (by linarith)]

end
end IU1077

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter

abbrev Bit := Multiplicative (ZMod 2)
abbrev Shots (G : Type) := G → Bool
abbrev Pair (G : Type) := Shots G × Shots G
abbrev Quad (G : Type) := Pair G × Pair G
abbrev pairs (G : Type) := (fair G).prod (fair G)
abbrev quads (G : Type) := (pairs G).prod (pairs G)
variable {G D : Type} [Group G] [Group D]

def two {G : Type} (x : Shots (Bit × G)) : Pair G :=
  (fun g => x (1,g), fun g => x (Multiplicative.ofAdd 1,g))

theorem two_preserves (G : Type) : MeasurePreserving two (fair (Bit × G)) (pairs G) := by
  have h : MeasurePreserving (MeasurableEquiv.curry Bit G Bool)
      (fair (Bit × G)) (Measure.infinitePi fun _ : Bit => fair G) :=
    ⟨MeasurableEquiv.measurable _,infinitePi_map_curry (fun (_ : Bit) (_ : G) => coin)⟩
  have ht : MeasurePreserving (fun x : Bit → Shots G => (x 1,x (Multiplicative.ofAdd 1)))
      (Measure.infinitePi fun _ : Bit => fair G) (pairs G) :=
    ⟨(measurable_pi_apply _).prodMk (measurable_pi_apply _),
      infinitePi_map_eval_prod (P := fun _ : Bit => fair G)
        (show (1 : Bit) ≠ Multiplicative.ofAdd 1 by decide)⟩
  exact ht.comp h

def four {G : Type} : Shots (Bit × Bit × G) → Quad G := Prod.map two two ∘ two

theorem four_preserves (G : Type) :
    MeasurePreserving four (fair (Bit × Bit × G)) (quads G) :=
  ((two_preserves G).prod (two_preserves G)).comp (two_preserves _)

theorem interchange {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun q : (X × X) × X × X => ((q.1.1,q.2.1),(q.1.2,q.2.2)))
      ((μ.prod μ).prod (μ.prod μ)) ((μ.prod μ).prod (μ.prod μ)) := by
  have aa := measurePreserving_prodAssoc μ μ μ
  have ab := measurePreserving_prodAssoc μ μ (μ.prod μ)
  have sw : MeasurePreserving Prod.swap (μ.prod μ) (μ.prod μ) := measurePreserving_swap
  have s := aa.comp ((sw.prod (MeasurePreserving.id μ)).comp (MeasurePreserving.symm _ aa))
  exact (MeasurePreserving.symm _ ab).comp (((MeasurePreserving.id μ).prod s).comp ab)

def simultaneous (g : G) : Pair G → Pair G := Prod.map (shift g) (shift g)

theorem simultaneous_preserves (g : G) :
    MeasurePreserving (simultaneous g) (pairs G) (pairs G) :=
  (shift_preserving g).prod (shift_preserving g)

def simultaneous4 (g : G) : Quad G → Quad G :=
  Prod.map (simultaneous g) (simultaneous g)

theorem four_shift (g : G) (x : Shots (Bit × Bit × G)) :
    four (shift ((1 : Bit),(1 : Bit),g) x) = simultaneous4 g (four x) := by
  simp [four,two,simultaneous4,simultaneous,shift,Prod.map]
  exact ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

/-- Ergodicity of the diagonal action on four independent Bernoulli samples. -/
theorem ergodic_four [Infinite D] (i : D →* G) (hi : Injective i)
    (A : Set (Quad G)) (ma : MeasurableSet A)
    (ha : ∀ d, ∀ᵐ x ∂quads G, x ∈ A ↔ simultaneous4 (i d) x ∈ A) :
    quads G A = 0 ∨ quads G Aᶜ = 0 := by
  let j := (MonoidHom.inr Bit (Bit × G)).comp ((MonoidHom.inr Bit G).comp i)
  have : Infinite j.range := Infinite.of_injective j.rangeRestrict (fun _ _ h =>
    hi (congrArg (fun z : j.range => z.val.2.2) h))
  have mp := four_preserves G
  rw [← mp.measure_preimage ma.nullMeasurableSet,
    ← mp.measure_preimage ma.compl.nullMeasurableSet,preimage_compl]
  apply ergodic_shift j.range _ (mp.measurable ma)
  rintro g ⟨d,rfl⟩
  filter_upwards [mp.quasiMeasurePreserving.ae (ha d)] with x hx
  change four x ∈ A ↔ four (shift ((1 : Bit),(1 : Bit),i d) x) ∈ A
  rw [four_shift]
  exact hx

end
end IU1077

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter

variable {G : Type}

def xor (x y : Shots G) : Shots G := fun g => x g ^^ y g

theorem xor_measurable : Measurable (fun p : Pair G => xor p.1 p.2) :=
  measurable_pi_iff.mpr fun g => by
    have h : Measurable (fun p : Pair G => (p.1 g,p.2 g)) :=
      ((measurable_pi_apply g).comp measurable_fst).prodMk ((measurable_pi_apply g).comp measurable_snd)
    exact (measurable_of_countable (fun a : Bool × Bool => a.1 ^^ a.2)).comp h

theorem xor_coin (a : Bool) : coin.map (a ^^ ·) = coin := by
  apply Measure.ext_of_singleton
  intro b
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he : (a ^^ ·) ⁻¹' ({b} : Set Bool) = {a ^^ b} := by
    ext d
    change (a ^^ d) = b ↔ d = (a ^^ b)
    cases a <;> cases b <;> cases d <;> decide
  rw [he,equal_coin,equal_coin]

theorem xor_preserving (a : Shots G) : MeasurePreserving (xor a) (fair G) (fair G) := by
  refine ⟨xor_measurable.comp (measurable_const.prodMk measurable_id),?_⟩
  have h := infinitePi_map_pi (fun _ : G => coin)
    (f := fun i => (a i ^^ ·)) (fun _ => measurable_of_countable _)
  simp_rw [xor_coin] at h
  exact h

theorem shear {f : Shots G → Shots G} (mf : Measurable f) :
    MeasurePreserving (fun p : Pair G => (p.1,xor (f p.1) p.2)) (pairs G) (pairs G) := by
  have m : Measurable (fun p : Pair G => (p.1,xor (f p.1) p.2)) := measurable_fst.prodMk
    (xor_measurable.comp ((mf.comp measurable_fst).prodMk (measurable_snd (β := Shots G))))
  refine ⟨m,?_⟩
  ext A ma
  rw [Measure.map_apply m ma,Measure.prod_apply (m ma),Measure.prod_apply ma]
  apply lintegral_congr
  intro x
  exact (xor_preserving (f x)).measure_preimage (measurable_prodMk_left ma).nullMeasurableSet

def delta (p : Pair G) := xor p.1 p.2

theorem delta_preserves (G : Type) : MeasurePreserving delta (pairs G) (fair G) :=
  measurePreserving_snd.comp (shear measurable_id)


end
end IU1077


set_option autoImplicit false
open scoped Classical symmDiff Topology
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter MeasurableSpace

variable {G K : Type} [Group G]

def stepSize (n : ℕ) : ℝ := (1/2 : ℝ)^n

def Step (n : ℕ) (a b : Pair G → Shots G) : Prop :=
  MeasurePreserving a (pairs G) (fair G) ∧ MeasurePreserving b (pairs G) (fair G) ∧
  ∀ g, (pairs G).real {p | a p g ≠ b p g} ≤ stepSize n

omit [Group G] in
theorem step_event (E : Set (Shots G)) (m : MeasurableSet E) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a b, Step (G := G) n a b →
      (pairs G).real {p | a p ∈ E ∧ b p ∉ E} < ε := by
  obtain ⟨s,B,mB,hB⟩ := close_cylinder E m (show 0 < ε / 3 by linarith)
  let C := cylinder (α := fun _ : G => Bool) s B
  have mc : MeasurableSet C := mB.cylinder s
  have hz : Tendsto (fun n => (s.card : ℝ) * stepSize n) atTop (𝓝 0) := by
    simpa only [stepSize,mul_zero] using (tendsto_const_nhds (x := (s.card : ℝ))).mul
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ)) (by norm_num) (by norm_num))
  filter_upwards [(tendsto_order.mp hz).2 (ε / 3) (by linarith)] with n hn
  intro a b h
  let F (g : G) := {p | a p g ≠ b p g}
  have hh : (pairs G).real (⋃ g ∈ s, F g) ≤ (s.card : ℝ) * stepSize n := by
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    rw [← nsmul_eq_mul]
    exact Finset.sum_le_card_nsmul _ _ _ (fun g _ => h.2.2 g)
  have hs : {p | a p ∈ E ∧ b p ∉ E} ⊆
      (a ⁻¹' (C ∆ E) ∪ b ⁻¹' (C ∆ E)) ∪ (⋃ g ∈ s, F g) := by
    intro p hp
    by_cases hc : a p ∈ C
    · by_cases hd : b p ∈ C
      · exact Or.inl (Or.inr (mem_symmDiff.mpr (Or.inl ⟨hd,hp.2⟩)))
      right
      by_contra hne
      have heq : s.restrict (a p) = s.restrict (b p) := by
        funext g
        exact by_contra fun hg => hne (mem_iUnion₂.mpr ⟨g,g.property,hg⟩)
      exact hd (show s.restrict (b p) ∈ B from heq ▸ (show s.restrict (a p) ∈ B from hc))
    exact Or.inl (Or.inl (mem_symmDiff.mpr (Or.inr ⟨hp.1,hc⟩)))
  apply lt_of_le_of_lt ((measureReal_mono (μ := pairs G) hs).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) hh)))
  rw [h.1.measureReal_preimage (mc.symmDiff m).nullMeasurableSet,
    h.2.1.measureReal_preimage (mc.symmDiff m).nullMeasurableSet]
  change (fair G).real (C ∆ E) < ε / 3 at hB
  linarith

omit [Group G] in
theorem step_discrete [Countable K] (f : Shots G → K)
    (m : ∀ k, MeasurableSet {x | f x = k}) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a b, Step (G := G) n a b →
      (pairs G).real {p | f (a p) ≠ f (b p)} < ε := by
  let T (s : Finset K) := {x | f x ∈ s}
  have h : Monotone T := fun _ _ h _ hx => h hx
  have hh := tendsto_measure_iUnion_atTop (μ := fair G) h
  have hu : (⋃ s, T s) = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨{f x},Finset.mem_singleton_self _⟩
  rw [hu,measure_univ] at hh
  have hh' := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hh
  obtain ⟨s,hs⟩ := ((tendsto_order.mp hh').1 (1 - ε / 2) (by simp; linarith)).exists
  change 1 - ε / 2 < (fair G).real (T s) at hs
  have mt : MeasurableSet (T s) := by
    have heq : T s = ⋃ k ∈ s, {x | f x = k} := by ext; simp [T]
    rw [heq]
    exact MeasurableSet.biUnion s.countable_toSet (fun k _ => m k)
  let δ := ε / (2 * ((s.card : ℝ) + 1))
  have hd : 0 < δ := by unfold δ; positivity
  have small : (s.card : ℝ) * δ < ε / 2 := by
    have ha := div_mul_cancel₀ ε (show 2 * ((s.card : ℝ) + 1) ≠ 0 by positivity)
    unfold δ at *
    nlinarith
  filter_upwards [(eventually_all_finset s).mpr (fun k _ => step_event _ (m k) δ hd)] with n hn
  intro a b hab
  let U (k : K) := {p | a p ∈ {x | f x = k} ∧ b p ∉ {x | f x = k}}
  have heq : {p | f (a p) ≠ f (b p)} ⊆ a ⁻¹' (T s)ᶜ ∪ (⋃ k ∈ s, U k) := by
    intro p hp
    by_cases ha : f (a p) ∈ s
    · exact Or.inr (mem_iUnion₂.mpr ⟨_,ha,rfl,fun hw => hp (Eq.symm hw)⟩)
    exact Or.inl ha
  have hb : (pairs G).real (⋃ k ∈ s, U k) ≤ s.card • δ :=
    (measureReal_biUnion_finset_le _ _).trans
      (Finset.sum_le_card_nsmul _ _ _ fun k hk => (hn k hk a b hab).le)
  apply lt_of_le_of_lt ((measureReal_mono (μ := pairs G) heq).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl hb)))
  rw [hab.1.measureReal_preimage mt.compl.nullMeasurableSet,
    measureReal_compl mt,probReal_univ,nsmul_eq_mul]
  linarith

end
end IU1077

set_option autoImplicit false
open scoped Classical ENNReal
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter MeasurableSpace

variable {G D K : Type} [Group G] [Group D] [Group K]

omit [Group G] in
theorem fragments [Infinite G] (n : ℕ) :
    ∃ (s : Finset G) (B : (s → Bool) → Set (Shots G)),
      (∀ v, MeasurableSet (B v)) ∧ (∀ v, (fair G).real (B v) ≤ stepSize n) ∧
      ⋃ v, B v = univ := by
  obtain ⟨s,hs⟩ := Infinite.exists_subset_card_eq G n
  refine ⟨s,fun v => cylinder (α := fun _ : G => Bool) s {v},
    fun v => (measurableSet_singleton v).cylinder s,?_,?_⟩
  · intro v
    rw [measureReal_def,fair,infinitePi_cylinder _ (measurableSet_singleton v),
      pi_singleton]
    simp only [equal_coin,Finset.prod_const,Finset.card_univ,Fintype.card_coe,hs,
      ENNReal.toReal_pow,ENNReal.coe_toReal,unitInterval.coe_toNNReal]
    exact le_rfl
  exact eq_univ_of_forall fun x => mem_iUnion.mpr ⟨s.restrict x,rfl⟩

end
end IU1077

set_option autoImplicit false
open scoped Classical ENNReal
namespace IU1077
noncomputable section

variable {D : Type} [Group D]

abbrev HSpace (D : Type) := lp (fun _ : D => ℂ) 2

/-- A Kazhdan pair for a discrete group, quantified over all complex
Hilbert spaces in the carrier universe, using genuine unitary operators. -/
def Kazhdan (D : Type) [Group D] : Prop :=
  ∃ (S : Finset D) (ε : ℝ), 0 < ε ∧
    ∀ (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
      (ρ : D →* V ≃ₗᵢ[ℂ] V) (v : V), v ≠ 0 →
      (∀ d ∈ S, ‖ρ d v - v‖ < ε * ‖v‖) → ∃ w : V, w ≠ 0 ∧ ∀ d, ρ d w = w

end
end IU1077


set_option autoImplicit false
open scoped Classical InnerProductSpace
namespace IU1077
noncomputable section
open Submodule Set
variable {D V : Type} [Group D] [NormedAddCommGroup V] [InnerProductSpace ℂ V]

def fixedVectors (ρ : D →* V ≃ₗᵢ[ℂ] V) : Submodule ℂ V where
  carrier := {v | ∀ d, ρ d v = v}
  add_mem' := by
    intro x y hx hy d
    rw [map_add,hx d,hy d]
  zero_mem' d := map_zero _
  smul_mem' := by
    intro c v hv d
    rw [map_smul,hv d]

theorem fixed_closed (ρ : D →* V ≃ₗᵢ[ℂ] V) :
    IsClosed (fixedVectors ρ : Set V) := by
  have he : (fixedVectors ρ : Set V) = ⋂ d, {v | ρ d v = v} := by
    ext v
    rw [mem_iInter]
    rfl
  rw [he]
  exact isClosed_iInter fun d => isClosed_eq (ρ d).continuous continuous_id

theorem preserves_orth (ρ : D →* V ≃ₗᵢ[ℂ] V) (d : D) {v : V}
    (hv : v ∈ (fixedVectors ρ)ᗮ) : ρ d v ∈ (fixedVectors ρ)ᗮ := by
  intro u hu
  have he : ρ d u = u := hu d
  calc
    ⟪u,ρ d v⟫_ℂ = ⟪ρ d u,ρ d v⟫_ℂ := by rw [he]
    _ = 0 := ((ρ d).inner_map_map _ _).trans (hv u hu)

def onOrth (ρ : D →* V ≃ₗᵢ[ℂ] V) :
    D →* (fixedVectors ρ)ᗮ ≃ₗᵢ[ℂ] (fixedVectors ρ)ᗮ where
  toFun d := {
    toLinearEquiv := {
      toFun v := ⟨ρ d v.val,preserves_orth ρ d v.property⟩
      invFun v := ⟨ρ d⁻¹ v.val,preserves_orth ρ d⁻¹ v.property⟩
      left_inv := by
        intro v
        apply Subtype.ext
        change (ρ d⁻¹ * ρ d) v.val = v.val
        rw [← map_mul,inv_mul_cancel,map_one]
        rfl
      right_inv := by
        intro v
        apply Subtype.ext
        change (ρ d * ρ d⁻¹) v.val = v.val
        rw [← map_mul,mul_inv_cancel,map_one]
        rfl
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
    norm_map' v := (ρ d).norm_map v.val }
  map_one' := LinearIsometryEquiv.ext fun v => Subtype.ext
    (show ρ 1 v.val = v.val by rw [map_one]; rfl)
  map_mul' a b := LinearIsometryEquiv.ext fun v => Subtype.ext
    (show ρ (a*b) v.val = ρ a (ρ b v.val) by rw [map_mul]; rfl)

/-- Quantitative consequence of a Kazhdan pair, obtained by applying it to
the orthogonal complement of the closed fixed-vector subspace. -/
theorem close_invariant (h : Kazhdan D) (δ : ℝ) (hd : 0 < δ) :
    ∃ (S : Finset D) (ε : ℝ), 0 < ε ∧
      ∀ (W : Type) [NormedAddCommGroup W] [InnerProductSpace ℂ W] [CompleteSpace W]
        (ρ : D →* W ≃ₗᵢ[ℂ] W) (v : W),
        (∀ d ∈ S, ‖ρ d v - v‖ < ε) → ∃ w, ‖v - w‖ < δ ∧ ∀ d, ρ d w = w := by
  obtain ⟨S,ε,he,hk⟩ := h
  refine ⟨S,ε*δ,mul_pos he hd,?_⟩
  intro W nw iw cw ρ v hv
  have : IsClosed (fixedVectors ρ : Set W) := fixed_closed ρ
  have : CompleteSpace (fixedVectors ρ) := IsClosed.completeSpace_coe
  have : IsClosed ((fixedVectors ρ)ᗮ : Set W) := isClosed_orthogonal _
  have : CompleteSpace ((fixedVectors ρ)ᗮ) := IsClosed.completeSpace_coe
  let w := (fixedVectors ρ).starProjection v
  have hw : ∀ d, ρ d w = w := ((fixedVectors ρ).orthogonalProjectionOnto v).property
  refine ⟨w,?_,hw⟩
  let u : (fixedVectors ρ)ᗮ := ⟨v - w,sub_starProjection_mem_orthogonal v⟩
  by_contra! ht
  have hpu : 0 < ‖u‖ := hd.trans_le ht
  have hu (d : D) (hs : d ∈ S) : ‖onOrth ρ d u - u‖ < ε * ‖u‖ := by
    change ‖ρ d (v - w) - (v - w)‖ < _
    rw [map_sub,hw,sub_sub_sub_cancel_right]
    exact (hv d hs).trans_le (mul_le_mul_of_nonneg_left ht he.le)
  obtain ⟨z,hz,hfz⟩ := hk _ (onOrth ρ) u (norm_pos_iff.mp hpu) hu
  have hfix : z.val ∈ fixedVectors ρ := fun d => congrArg Subtype.val (hfz d)
  exact hz (Subtype.ext (inner_self_eq_zero.mp (z.property z.val hfix)))

end
end IU1077

set_option autoImplicit false
open scoped Classical ENNReal
namespace IU1077
noncomputable section
open MeasureTheory Function Filter
variable {D Ω : Type} [Group D] [MeasurableSpace Ω] {μ : Measure Ω}

structure Dynamics (D : Type) [Group D] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) where
  act : D → Ω → Ω
  mp : ∀ d, MeasurePreserving (act d) μ μ
  one : ∀ x, act 1 x = x
  mul : ∀ d e x, act (d*e) x = act d (act e x)

namespace Dynamics
variable (A : Dynamics D μ)

def op (d : D) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ :=
  Lp.compMeasurePreservingₗᵢ ℂ (A.act d⁻¹) (A.mp d⁻¹)

theorem op_ae (d : D) (v : Lp ℂ 2 μ) : ∀ᵐ x ∂μ, A.op d v x = v (A.act d⁻¹ x) :=
  Lp.coeFn_compMeasurePreserving v (A.mp d⁻¹)

theorem op_one (v : Lp ℂ 2 μ) : A.op 1 v = v := by
  apply Lp.ext
  filter_upwards [A.op_ae 1 v] with x hx
  rw [hx,inv_one,A.one]

theorem op_mul (d e : D) (v : Lp ℂ 2 μ) : A.op (d*e) v = A.op d (A.op e v) := by
  apply Lp.ext
  filter_upwards [A.op_ae (d*e) v,A.op_ae d (A.op e v),
    (A.mp d⁻¹).quasiMeasurePreserving.ae (A.op_ae e v)] with x hx hy hz
  rw [hy,hz,hx,mul_inv_rev,A.mul]

def koopman : D →* Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ where
  toFun d := {
    toLinearEquiv := {
      toFun := A.op d
      invFun := A.op d⁻¹
      left_inv := fun v => by rw [← A.op_mul,inv_mul_cancel,A.op_one]
      right_inv := fun v => by rw [← A.op_mul,mul_inv_cancel,A.op_one]
      map_add' := map_add _
      map_smul' := map_smul _ }
    norm_map' := (A.op d).norm_map }
  map_one' := LinearIsometryEquiv.ext A.op_one
  map_mul' d e := LinearIsometryEquiv.ext (A.op_mul d e)

theorem fixed_ae (v : Lp ℂ 2 μ) (hv : ∀ d, A.koopman d v = v) (d : D) :
    ∀ᵐ x ∂μ, v (A.act d x) = v x := by
  have hh : A.op d⁻¹ v = v := hv d⁻¹
  filter_upwards [A.op_ae d⁻¹ v] with x hx
  rw [inv_inv,hh] at hx
  exact hx.symm

end Dynamics
end
end IU1077

set_option autoImplicit false
open scoped Classical ENNReal
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter
variable {G D K : Type} [Group G] [Group D] [Group K]
  [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]

theorem left_right_count (a b : K) :
    MeasurePreserving (fun k => a * k * b⁻¹) count count := by
  refine ⟨measurable_of_countable _,Measure.ext_of_singleton ?_⟩
  intro k
  rw [map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  have he : (fun u => a * u * b⁻¹) ⁻¹' ({k} : Set K) = {a⁻¹ * (k * b)} := by
    ext u
    change a * u * b⁻¹ = k ↔ u = a⁻¹ * (k * b)
    rw [mul_inv_eq_iff_eq_mul,eq_inv_mul_iff_mul_eq]
  rw [he,count_singleton,count_singleton]

abbrev skewMeasure (G K : Type) [MeasurableSpace K] := (pairs G).prod (count : Measure K)


end
end IU1077


set_option autoImplicit false
open scoped Classical ENNReal
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter
variable {G D K : Type} [Group G] [Group D] [Group K]
  [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]

def graphOver {G K : Type} (S : Set (Pair G)) (f : Pair G → K) :=
  {q : Pair G × K | q.1 ∈ S ∧ q.2 = f q.1}

omit [Group G] [Group K] in
theorem graph_measurable {S : Set (Pair G)} (ms : MeasurableSet S)
    {f : Pair G → K} (mf : Measurable f) : MeasurableSet (graphOver S f) :=
  (measurable_fst ms).inter (measurableSet_eq_fun measurable_snd (mf.comp measurable_fst))

omit [Group G] [Group K] in
theorem graph_measure {S : Set (Pair G)} (ms : MeasurableSet S)
    {f : Pair G → K} (mf : Measurable f) : skewMeasure G K (graphOver S f) = pairs G S := by
  rw [Measure.prod_apply (graph_measurable ms mf),← lintegral_indicator_one ms]
  apply lintegral_congr
  intro p
  by_cases hp : p ∈ S
  · have he : Prod.mk p ⁻¹' graphOver S f = {f p} := by ext; simp [graphOver,hp]
    rw [he,count_singleton,indicator_of_mem hp]; rfl
  have he : Prod.mk p ⁻¹' graphOver S f = ∅ := by ext; simp [graphOver,hp]
  rw [he,measure_empty,indicator_of_notMem hp]

def sheet (G K : Type) [Group K] := graphOver (univ : Set (Pair G)) (fun _ => (1 : K))

theorem sheet_measurable (G K : Type) [Group K] [Countable K] [MeasurableSpace K]
    [MeasurableSingletonClass K] : MeasurableSet (sheet G K) :=
  graph_measurable MeasurableSet.univ measurable_const

theorem sheet_mass (G K : Type) [Group K] [Countable K] [MeasurableSpace K]
    [MeasurableSingletonClass K] : skewMeasure G K (sheet G K) = 1 :=
  (graph_measure MeasurableSet.univ measurable_const).trans measure_univ

def start (G K : Type) [Group K] [Countable K] [MeasurableSpace K]
    [MeasurableSingletonClass K] : Lp ℂ 2 (skewMeasure G K) :=
  indicatorConstLp 2 (sheet_measurable G K) (by rw [sheet_mass]; exact ENNReal.one_ne_top) 1

omit [Group G] in
theorem start_ae : ∀ᵐ q ∂skewMeasure G K, start G K q = if q.2 = 1 then (1 : ℂ) else 0 := by
  have h : (⇑(start G K)) =ᵐ[skewMeasure G K] (sheet G K).indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  filter_upwards [h] with q hq
  rw [hq]
  simp [Set.indicator,sheet,graphOver]

theorem ind_norm {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Set Ω} (ms : MeasurableSet S) (hs : μ S ≠ ⊤) :
    ‖indicatorConstLp 2 ms hs (1 : ℂ)‖^2 = μ.real S := by
  rw [norm_indicatorConstLp (by norm_num) (by norm_num),norm_one,one_mul,ENNReal.toReal_ofNat,
    ← Real.sqrt_eq_rpow,Real.sq_sqrt measureReal_nonneg]

end
end IU1077
set_option autoImplicit false
open scoped Classical Pointwise
namespace IU1077
noncomputable section
open Function MeasureTheory Set Filter
theorem select_borel {W Z : Type} [MeasurableSpace W] [Countable Z] [Nonempty Z]
    (R : W → Z → Prop) (m : ∀ z, MeasurableSet {w | R w z}) (h : ∀ w, ∃ z, R w z) :
    ∃ t : W → Z, (∀ z, MeasurableSet {w | t w = z}) ∧ ∀ w, R w (t w) := by
  obtain ⟨a,ha⟩ := exists_surjective_nat Z
  have hn (w : W) : ∃ n, R w (a n) := by
    obtain ⟨z,hz⟩ := h w
    obtain ⟨n,rfl⟩ := ha z
    exact ⟨n,hz⟩
  refine ⟨fun w => a (Nat.find (hn w)),?_,fun w => Nat.find_spec (hn w)⟩
  intro z
  exact (measurable_find hn fun n => m (a n))
    (Set.to_countable {n : ℕ | a n = z}).measurableSet

end
end IU1077


set_option autoImplicit false
open scoped Classical ENNReal
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter
variable {G K : Type} [Group K]
  [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]

def peak (w : Lp ℂ 2 (skewMeasure G K)) (p : Pair G) (k : K) := 1/2 < ‖w (p,k)‖

def uniquePeaks (w : Lp ℂ 2 (skewMeasure G K)) : Set (Pair G) :=
  {p | ∃! k, peak w p k}

omit [Group K] [Countable K] [MeasurableSingletonClass K] in
theorem measurable_peak (w : Lp ℂ 2 (skewMeasure G K)) (k : K) :
    MeasurableSet {p | peak w p k} :=
  measurableSet_lt measurable_const
    (((Lp.stronglyMeasurable w).measurable.comp measurable_prodMk_right).norm)

omit [Group K] [MeasurableSingletonClass K] in
theorem measurable_unique (w : Lp ℂ 2 (skewMeasure G K)) :
    MeasurableSet (uniquePeaks w) := by
  unfold uniquePeaks ExistsUnique
  rw [ofPred_exists]
  apply MeasurableSet.iUnion
  intro k
  apply (measurable_peak w k).inter
  change MeasurableSet {p | ∀ j, peak w p j → j = k}
  rw [ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  apply (measurable_peak w j).imp
  by_cases hj : j = k <;> simp [hj]

omit [Countable K] [MeasurableSingletonClass K] in
theorem bad_row (w : Lp ℂ 2 (skewMeasure G K)) (p : Pair G) (hp : p ∉ uniquePeaks w) :
    ∃ k : K, 1/2 ≤ ‖(if k = 1 then (1 : ℂ) else 0) - w (p,k)‖ := by
  by_contra! h
  apply hp
  refine ⟨1,?_,?_⟩
  · have hx := h 1
    rw [ite_eq_left rfl] at hx
    have hy := le_trans (le_abs_self _) (abs_norm_sub_norm_le (1 : ℂ) (w (p,1)))
    rw [norm_one] at hy
    unfold peak
    linarith
  intro j hj
  by_contra hj'
  have hx := h j
  rw [ite_eq_right hj',zero_sub,norm_neg] at hx
  exact (lt_asymm hx hj)

/-- If the invariant vector is close to the identity sheet, a positive
measure set of rows has a unique entry above the threshold. -/
theorem peaks_positive (w : Lp ℂ 2 (skewMeasure G K)) (hw : ‖start G K - w‖ < 1/2) :
    pairs G (uniquePeaks w) ≠ 0 := by
  intro h
  let R := (uniquePeaks w)ᶜ
  have mr : MeasurableSet R := (measurable_unique w).compl
  have hr : pairs G R = 1 := by
    unfold R
    rw [measure_compl (measurable_unique w) (measure_ne_top _ _),h,
      tsub_zero,measure_univ]
  let P (p : Pair G) (k : K) :=
    p ∈ R → 1/2 ≤ ‖(if k = 1 then (1 : ℂ) else 0) - w (p,k)‖
  have mp (k : K) : MeasurableSet {p | P p k} :=
    mr.imp (measurableSet_le measurable_const
      (measurable_const.sub ((Lp.stronglyMeasurable w).measurable.comp
        measurable_prodMk_right)).norm)
  have ex (p : Pair G) : ∃ k : K, P p k := by
    by_cases hp : p ∈ R
    · obtain ⟨k,hk⟩ := bad_row w p hp
      exact ⟨k,fun _ => hk⟩
    exact ⟨1,fun he => (hp he).elim⟩
  obtain ⟨f,mf,hf⟩ := select_borel P mp ex
  have mf' : Measurable f := measurable_to_countable' mf
  have ms := graph_measurable mr mf'
  have hm : skewMeasure G K (graphOver R f) = 1 := (graph_measure mr mf').trans hr
  have hn := hm.trans_ne ENNReal.one_ne_top
  let u := indicatorConstLp 2 ms hn (1 : ℂ)
  have hu : ‖u‖^2 = 1 := (ind_norm ms hn).trans (by rw [measureReal_def,hm,ENNReal.toReal_one])
  have uae : (⇑u) =ᵐ[skewMeasure G K] (graphOver R f).indicator (fun _ => (1 : ℂ)) :=
    indicatorConstLp_coeFn
  have hle : ‖u‖ ≤ 2 * ‖start G K - w‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [uae,Lp.coeFn_sub (start G K) w,start_ae] with q hq hs ht
    rw [hq,hs,Pi.sub_apply,ht]
    by_cases hm' : q ∈ graphOver R f
    · rw [indicator_of_mem hm',norm_one]
      obtain ⟨p,k⟩ := q
      obtain ⟨hp,hk⟩ := hm'
      change k = f p at hk
      subst k
      exact (by linarith [hf p hp] :
        (1 : ℝ) ≤ 2 * ‖(if f p = 1 then (1 : ℂ) else 0) - w (p,f p)‖)
    rw [indicator_of_notMem hm',norm_zero]
    exact mul_nonneg (by norm_num) (norm_nonneg _)
  nlinarith [norm_nonneg u]

end
end IU1077

set_option autoImplicit false
open scoped Classical
namespace IU1077
noncomputable section
open Function MeasureTheory Measure Set Filter

variable {G D K : Type} [Group G] [Group D] [Group K]
  [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K]

theorem ergodic_two [Infinite D] (i : D →* G) (hi : Injective i)
    (R : Set (Pair G)) (mr : MeasurableSet R)
    (hr : ∀ d, ∀ᵐ x ∂pairs G, x ∈ R ↔ simultaneous (i d) x ∈ R) :
    pairs G R = 0 ∨ pairs G Rᶜ = 0 := by
  have mp : MeasurePreserving Prod.fst (quads G) (pairs G) := measurePreserving_fst
  rw [← mp.measure_preimage mr.nullMeasurableSet,
    ← mp.measure_preimage mr.compl.nullMeasurableSet,preimage_compl]
  exact ergodic_four i hi _ (mp.measurable mr) (fun d => mp.quasiMeasurePreserving.ae (hr d))

omit [Group K] [Countable K] [MeasurableSpace K] [MeasurableSingletonClass K] in
theorem unique_equiv {P Q : K → Prop} (e : K ≃ K) (h : ∀ k, P k ↔ Q (e k)) :
    (∃! k, P k) ↔ (∃! k, Q k) := by
  constructor
  · rintro ⟨k,hk,hu⟩
    refine ⟨e k,(h k).mp hk,?_⟩
    intro l hl
    obtain ⟨j,rfl⟩ := e.surjective l
    exact congrArg e (hu j ((h j).mpr hl))
  rintro ⟨k,hk,hu⟩
  obtain ⟨j,rfl⟩ := e.surjective k
  exact ⟨j,(h j).mpr hk,fun l hl => e.injective (hu _ ((h l).mp hl))⟩

end
end IU1077


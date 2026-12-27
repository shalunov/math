import TGHierarchy

/-! Approximate arbitrary measurable letter readings on the two-sided
symbolic shift. A finite code is obtained on a set of large measure,
without regularity assumptions on the map being approximated. -/
noncomputable section
open Function Filter Topology MeasureTheory Set
open scoped ENNReal
namespace ToralAbC.Nested.Descent.Shift

abbrev Tape (A : Type) := ℤ → A

structure Code (A : Type) where
  sites : Finset ℤ
  table : (↥sites → A) → A

def Code.run {A : Type} (C : Code A) (x : Tape A) := C.table (fun i => x i.val)

variable {A : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]

omit [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] in
theorem Code.locality (C : Code A) (x y : Tape A)
    (h : ∀ i ∈ C.sites, x i = y i) : C.run x = C.run y :=
  congrArg C.table (funext fun i => h i.val i.property)

theorem finite_reading (f : Tape A → A) (K : A → Set (Tape A))
    (hc : ∀ a, IsCompact (K a)) (hs : ∀ a, ∀ x ∈ K a, f x = a) :
    ∃ C : Code A, ∀ a, ∀ x ∈ K a, C.run x = f x := by
  classical
  let I := {p : A × A // p.1 ≠ p.2}
  let bad (p : I) := K p.val.1 ×ˢ K p.val.2
  have compact : IsCompact (⋃ p : I, bad p) :=
    isCompact_iUnion (fun p => (hc p.val.1).prod (hc p.val.2))
  let U (i : ℤ) := {z : Tape A × Tape A | z.1 i ≠ z.2 i}
  have ho (i : ℤ) : IsOpen (U i) :=
    isOpen_ne_fun ((continuous_apply i).comp continuous_fst)
      ((continuous_apply i).comp continuous_snd)
  have hu : (⋃ p : I, bad p) ⊆ ⋃ i, U i := by
    rintro ⟨x,y⟩ hz
    obtain ⟨p,hx,hy⟩ := mem_iUnion.mp hz
    by_contra hn
    have he : x = y := funext fun i => by
      by_contra hi
      exact hn (mem_iUnion.mpr ⟨i,hi⟩)
    exact p.property ((hs _ x hx).symm.trans ((congrArg f he).trans (hs _ y hy)))
  obtain ⟨S,hS⟩ := compact.elim_finite_subcover U ho hu
  let Fits (u : ↥S → A) (a : A) := ∃ x ∈ K a, ∀ i : ↥S, x i.val = u i
  let g (u : ↥S → A) := if h : ∃ a, Fits u a then h.choose else Classical.arbitrary A
  refine ⟨⟨S,g⟩,?_⟩
  intro a x hx
  let u (i : ↥S) := x i.val
  have hh : ∃ b, Fits u b := ⟨a,x,hx,fun _ => rfl⟩
  change g u = _
  rw [hs a x hx]
  have hg : Fits u (g u) := by
    rw [show g u = hh.choose by exact dite_eq_left hh]
    exact hh.choose_spec
  obtain ⟨y,hy,he⟩ := hg
  by_contra hn
  have hz : (y,x) ∈ ⋃ p : I, bad p := mem_iUnion.mpr ⟨⟨(g u,a),hn⟩,hy,hx⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hS hz)
  obtain ⟨hi',hd⟩ := mem_iUnion.mp hi
  exact hd (he ⟨i,hi'⟩)

variable [MeasurableSpace A] [BorelSpace A] (μ : Measure (Tape A)) [IsProbabilityMeasure μ]

omit [Nonempty A] in
theorem Code.measurable_run (C : Code A) : Measurable C.run :=
  (measurable_of_countable C.table).comp
    (Measurable.of_eval (f:=fun x : Tape A => fun i : ↥C.sites => x i.val)
      (fun i => measurable_pi_apply i.val))

theorem approximate (f : Tape A → A) (hf : Measurable f) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : Code A, μ.real {x | C.run x ≠ f x} < ε := by
  classical
  let r := ε / (Fintype.card A + 1 : ℝ)
  have hr : 0 < r := by unfold r; positivity
  let S (a : A) := {x : Tape A | f x = a}
  have hS (a : A) : MeasurableSet (S a) := hf (measurableSet_singleton a)
  choose K hs hc hm using fun a => (hS a).exists_isCompact_sdiff_lt
    (measure_ne_top μ _) (ENNReal.ofReal_pos.mpr hr).ne'
  obtain ⟨C,hC⟩ := finite_reading f K hc (fun a _ hx => hs a hx)
  refine ⟨C,?_⟩
  have hu : {x | C.run x ≠ f x} ⊆ ⋃ a, S a \ K a := by
    intro x hx
    exact mem_iUnion.mpr ⟨f x,rfl,fun he => hx (hC _ x he)⟩
  have hh := (measure_mono (μ:=μ) hu).trans
    ((measure_iUnion_fintype_le μ _).trans (Finset.sum_le_sum (fun a _ => (hm a).le)))
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  have ht := ENNReal.toReal_mono (by finiteness) hh
  rw [ENNReal.toReal_mul,ENNReal.toReal_natCast,ENNReal.toReal_ofReal hr.le] at ht
  apply lt_of_le_of_lt ht
  unfold r
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity)]
  linarith

end ToralAbC.Nested.Descent.Shift

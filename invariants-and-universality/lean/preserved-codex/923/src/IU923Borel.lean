import IU923Base

/-! The two primitive-recursive presentations give analytic projections of
closed sets. Suslin's theorem then makes the predicate Borel. -/

open MeasureTheory Set

namespace IU923

/-- A prefix test factors through the discrete space of length-`n` strings. -/
theorem continuous_pre (n : ℕ) : Continuous (fun z : B => pre z n) := by
  have h : Continuous (fun z : B => fun i : Fin n => z i) :=
    continuous_pi fun i => continuous_apply (i : ℕ)
  exact (continuous_of_discreteTopology
    (f := fun v : Fin n → ℕ => Encodable.encode (List.ofFn v))).comp h

theorem continuous_cp : Continuous cp := by
  refine continuous_pi fun n => ?_
  have hb : Continuous (fun p : W × B => p.1 n.unpair.1 n.unpair.2) :=
    (continuous_apply_apply n.unpair.1 n.unpair.2).comp continuous_fst
  have hn : Continuous (fun p : W × B => p.2 n) := (continuous_apply n).comp continuous_snd
  exact (continuous_of_discreteTopology
    (f := fun x : Bool × ℕ => Nat.pair x.1.toNat x.2)).comp (hb.prodMk hn)

variable {A : Type} [TopologicalSpace A] {c : A → B} {P : A → Prop}

/-- All finite tests of one program, before projecting away its witness. -/
theorem isClosed_witness (hc : Continuous c) (t : PR) :
    IsClosed {p : A × B | ∀ n,
      run t (Nat.pair (pre (c p.1) n) (pre p.2 n)) = 0} := by
  rw [ofPred_forall]
  refine isClosed_iInter fun n => isClosed_eq ?_ continuous_const
  have h₁ := (continuous_pre n).comp (hc.comp (continuous_fst (Y := B)))
  have h₂ := (continuous_pre n).comp (continuous_snd (X := A))
  exact (continuous_of_discreteTopology
    (f := fun x : ℕ × ℕ => run t (Nat.pair x.1 x.2))).comp (h₁.prodMk h₂)

variable [PolishSpace A]

theorem proj_analytic (hc : Continuous c) (h : proj c P) : AnalyticSet {a | P a} := by
  obtain ⟨t, ht⟩ := h
  have him := (isClosed_witness hc t).analyticSet.image_of_continuous continuous_fst
  convert him using 1
  ext a
  exact (ht a).trans ⟨fun ⟨w, hw⟩ => ⟨(a, w), hw, rfl⟩,
    fun ⟨⟨_, w⟩, hw, rfl⟩ => ⟨w, hw⟩⟩

theorem light_measurable [MeasurableSpace A] [OpensMeasurableSpace A]
    (hc : Continuous c) (h : light c P) : MeasurableSet {a | P a} :=
  (proj_analytic hc h.1).measurableSet_of_compl (proj_analytic hc h.2)

theorem field_measurable {P : W → Set B} (h : light cp (fun p => p.2 ∈ P p.1)) :
    MeasurableSet {p : W × B | p.2 ∈ P p.1} := by
  let : PolishSpace (W × B) := PolishSpace.mk
  exact light_measurable continuous_cp h

end IU923

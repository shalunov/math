import Tests922
import Mathlib.Probability.ProductMeasure

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option warningAsError true

open Brief922 InvariantsUniversality InvariantsUniversality.HKLColoring
open InvariantsUniversality.Effective.KW922Eval
open InvariantsUniversality.Effective.KW922G17 InvariantsUniversality.Effective.KW922G29
open MeasureTheory Nat

namespace IU922

namespace Cylinder

open Set
open IU923 (cyl)
open scoped ENNReal

def walk (p : S → ℕ) : ℕ → S
  | 0 => []
  | n+1 => walk p n ++ [p (walk p n)]

def draw (p : S → ℕ) (n : ℕ) := p (walk p n)

theorem walk_pref (p : S → ℕ) (n : ℕ) : pref (draw p) n = walk p n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : pref (draw p) (n+1) = pref (draw p) n ++ [draw p n] := by
      simp [pref,List.range_succ]
    rw [h,ih,walk]
    rfl

theorem draw_cont : Continuous draw := by
  let : TopologicalSpace S := ⊥
  let : DiscreteTopology S := ⟨rfl⟩
  have e : Continuous (fun p : (S → ℕ) × S => p.1 p.2) :=
    continuous_prod_of_discrete_right.mpr fun s => continuous_apply s
  have w (n : ℕ) : Continuous (fun p => walk p n) := by
    induction n with
    | zero => exact continuous_const
    | succ n ih =>
      exact (continuous_of_discreteTopology (f := fun q : S × ℕ => q.1 ++ [q.2])).comp
        (ih.prodMk (e.comp (continuous_id.prodMk ih)))
  exact continuous_pi fun n => e.comp (continuous_id.prodMk (w n))

theorem step_event (s : S) (i : ℕ) :
    draw ⁻¹' cyl (s ++ [i]) = (Function.eval s : (S → ℕ) → ℕ) ⁻¹' {i} ∩ draw ⁻¹' cyl s := by
  ext p
  simp only [cyl_eq,mem_preimage,mem_inter_iff,Function.eval,mem_singleton_iff,
    mem_ofPred_eq,List.length_append,List.length_singleton,walk_pref,walk]
  constructor
  · intro h
    have e := List.append_inj_right' h rfl
    have f := List.append_inj_left h (by rw [← walk_pref,len])
    exact ⟨by simpa [f] using e,f⟩
  · rintro ⟨a,b⟩
    rw [b,a]

theorem event_pi (s : S) : ∃ (J : Finset S) (G : S → Set ℕ),
    (∀ u ∈ J, u.length < s.length) ∧ draw ⁻¹' cyl s = (J : Set S).pi G := by
  induction s using List.reverseRecOn with
  | nil =>
    refine ⟨∅,fun _ => univ,by simp,?_⟩
    ext p
    simp [cyl_eq,pref]
  | append_singleton s i ih =>
    obtain ⟨J,G,h,e⟩ := ih
    let D := Function.update G s {i}
    refine ⟨insert s J,D,?_,?_⟩
    · intro u hu
      rcases Finset.mem_insert.mp hu with rfl | g
      · simp
      simpa using (h u g).trans (Nat.lt_succ_self _)
    have f : (J : Set S).pi D = (J : Set S).pi G :=
      pi_congr rfl fun u hu => Function.update_of_ne (fun q => by
        subst u; exact (lt_irrefl _ (h _ hu))) _ _
    rw [Finset.coe_insert,insert_pi,f,step_event,e]
    simp [D]

theorem draw_step (κ : S → Measure ℕ) [∀ s, IsProbabilityMeasure (κ s)] (s : S) (i : ℕ) :
    Measure.infinitePi κ (draw ⁻¹' cyl (s ++ [i])) =
      κ s {i} * Measure.infinitePi κ (draw ⁻¹' cyl s) := by
  obtain ⟨J,G,h,e⟩ := event_pi s
  let D := Function.update G s {i}
  have hs : s ∉ J := fun a => lt_irrefl _ (h s a)
  have f : (J : Set S).pi D = (J : Set S).pi G :=
    Set.pi_congr rfl fun u hu => Function.update_of_ne (show u ≠ s from fun a => by subst u; exact hs hu) _ _
  rw [step_event,e,← f]
  have hi : Function.eval s ⁻¹' ({i} : Set ℕ) ∩ (J : Set S).pi D =
      (↑(insert s J : Finset S) : Set S).pi D := by
    rw [Finset.coe_insert,insert_pi]
    simp [D]
  rw [hi,Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
    Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),Finset.prod_insert hs]
  simp [D]

theorem discrete {f : ℕ → ℝ≥0∞} (h : ∑' i, f i = 1) :
    ∃ μ : Measure ℕ, IsProbabilityMeasure μ ∧ ∀ i, μ {i} = f i := by
  refine ⟨Measure.sum fun i => f i • Measure.dirac i,⟨?_⟩,?_⟩
  · simpa [Measure.sum_apply_of_countable] using h
  intro i
  rw [Measure.sum_apply_of_countable,tsum_eq_single i]
  · simp
  intro j hj
  simp [hj]

theorem realize_mass (m : S → ℝ≥0∞) (e : m [] = 1)
    (step : ∀ s, ∑' i, m (s ++ [i]) = m s) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧ ∀ s, μ (cyl s) = m s := by
  have fin (s : S) : m s ≠ ⊤ := by
    induction s using List.reverseRecOn with
    | nil => simp [e]
    | append_singleton s i ih =>
      have h : m (s ++ [i]) ≤ m s := (ENNReal.le_tsum (f := fun i => m (s ++ [i])) i).trans_eq
        (step s)
      exact ne_top_of_le_ne_top ih h
  have g (s : S) : ∃ ν : Measure ℕ, IsProbabilityMeasure ν ∧
      ∀ i, ν {i} * m s = m (s ++ [i]) := by
    by_cases hz : m s = 0
    · have z := ENNReal.tsum_eq_zero.mp ((step s).trans hz)
      exact ⟨Measure.dirac 0,inferInstance,fun i => by rw [z,hz,mul_zero]⟩
    have h : (∑' i, m (s ++ [i]) / m s) = 1 := by
      simp only [div_eq_mul_inv,ENNReal.tsum_mul_right,step]
      exact ENNReal.div_self hz (fin s)
    obtain ⟨ν,hν,a⟩ := discrete h
    exact ⟨ν,hν,fun i => by rw [a,ENNReal.div_mul_cancel hz (fin s)]⟩
  choose ν hν a using g
  let μ := Measure.infinitePi ν
  refine ⟨μ.map draw,(Measure.isProbabilityMeasure_map_iff draw_cont.measurable.aemeasurable).mpr
    inferInstance,fun s => ?_⟩
  rw [Measure.map_apply draw_cont.measurable (IU923.Law.cyl_measurable _)]
  induction s using List.reverseRecOn with
  | nil =>
    have h : cyl [] = Set.univ := by ext; simp [cyl_eq,pref]
    rw [h,preimage_univ,measure_univ,e]
  | append_singleton s i ih =>
    exact (draw_step ν s i).trans ((congrArg (ν s {i} * ·) ih).trans (a s i))

end Cylinder
end IU922

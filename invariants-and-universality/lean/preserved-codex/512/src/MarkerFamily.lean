import MarkerModel
import MarkerIndependent

/-!
Independent-Classes.tex, ind:test, lines 126–128. The closure construction
in Marker's step-one argument, using the independent set and Borel
enumeration from Lemmas 2.7 and 2.8.
-/

open FirstOrder Set
open scoped FirstOrder

namespace IU.Ch5.Marker

private abbrev Arrows := Σ n : ℕ, Σ k : ℕ, Fin k → Fin n

private abbrev Tasks (L : Language.{0,0}) :=
  Σ n : ℕ, Σ k : ℕ, (Fin k → Fin n) × Option (L.Formula (Fin (k+1)))

private abbrev Operation (L : Language.{0,0}) := (Unit ⊕ Bool) ⊕ (Arrows ⊕ Tasks L)

variable {L : Language.{0,0}} {M : Type} [L.Structure M]
  (D : Coding L M) (C : Chooser D)

/-- Use binary operations throughout. Constants ignore both entries and
unary operations ignore the second. Every input sequence has a first entry. -/
private def operation (τ d : RealCode → RealCode) :
    Operation L → RealCode → RealCode → RealCode
  | .inl (.inl _) => fun _ _ => D.code 0 Fin.elim0
  | .inl (.inr false) => fun p _ => τ p
  | .inl (.inr true) => fun p _ => d p
  | .inr (.inl a) => fun p _ => D.proj a.2.2 p
  | .inr (.inr w) => C.step w.2.2.1 w.2.2.2

private theorem measurable_operations {τ d : RealCode → RealCode}
    (hτ : Measurable τ) (hd : Measurable d) (k : Operation L) :
    Measurable (fun y : Fin 2 → RealCode => operation D C τ d k (y 0) (y 1)) := by
  rcases k with ((_ | b) | (a | w))
  · exact measurable_const
  · cases b
    · exact hτ.comp (measurable_pi_apply 0)
    · exact hd.comp (measurable_pi_apply 0)
  · exact (D.continuous_proj a.2.2).measurable.comp (measurable_pi_apply 0)
  · have h : Measurable (fun y : Fin 2 → RealCode => (y 0, y 1)) :=
      (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
    exact (C.borel w.2.2.1 w.2.2.2).comp h

/-- The input set is recoverable already from the realized m-types in the
enumerated closure. The independence property excludes spurious input
points, even after applying projections and the witness selectors. -/
theorem family [Countable L.Symbols] (m : ℕ) (hu : ¬(range (D.code m)).Countable) :
    ∃ f : (ℕ → RealCode) → (ℕ → RealCode), Measurable f ∧
      (∀ s, D.code 0 Fin.elim0 ∈ range (f s)) ∧
      (∀ s, Projects D (range (f s))) ∧
      (∀ s {n k : ℕ} (a : Fin k → Fin n) task p q, p ∈ range (f s) → q ∈ range (f s) →
        C.step a task p q ∈ range (f s)) ∧
      (∀ s t, range s = range t → range (f s) = range (f t)) ∧
      (∀ s t, (∀ x : Fin m → M, D.code m x ∈ range (f s) → D.code m x ∈ range (f t)) →
        range s ⊆ range t) := by
  classical
  have : PolishSpace RealCode := by
    let := TopologicalSpace.metrizableSpaceMetric RealCode
    infer_instance
  obtain ⟨τ,hτ,ct,it⟩ := (D.closed m).exists_nat_bool_injection_of_not_countable hu
  obtain ⟨d,md,hd⟩ :=
    (ct.isClosedEmbedding it).measurableEmbedding.exists_measurable_extend
      measurable_id (fun _ => inferInstance)
  let ops := operation D C τ d
  let F (k : Operation L) (y : Fin 2 → RealCode) := ops k (y 0) (y 1)
  have hF : ∀ k, Measurable (F k) := measurable_operations D C ct.measurable md
  obtain ⟨ρ,cr,ir,_,ind⟩ := independent_closure (fun _ => 2) F hF
  obtain ⟨ν,mν,hν⟩ := markerClosure (fun _ => 2) F hF
  let f (s : ℕ → RealCode) := ν (ρ ∘ s)
  have mf : Measurable f := mν.comp (Measurable.of_eval fun i =>
    cr.measurable.comp (measurable_pi_apply i))
  have hf (s : ℕ → RealCode) : range (f s) = clF (fun _ => 2) F (range (ρ ∘ s)) := hν _
  have close (s : ℕ → RealCode) (k : Operation L) (p q : RealCode)
      (hp : p ∈ range (f s)) (hq : q ∈ range (f s)) : ops k p q ∈ range (f s) := by
    rw [hf] at hp hq ⊢
    intro A hs hA
    let y (i : Fin 2) := if i = 0 then p else q
    have hy (i : Fin 2) : y i ∈ A := by
      unfold y
      split
      · exact hp A hs hA
      · exact hq A hs hA
    exact hA k y hy
  have recover (s : ℕ → RealCode) (x : RealCode) : τ (ρ x) ∈ range (f s) ↔ x ∈ range s := by
    constructor
    · intro h
      have hr : d (τ (ρ x)) ∈ range (f s) :=
        close s (.inl (.inr true)) _ _ h h
      rw [show d (τ (ρ x)) = ρ x from congrFun hd _, hf] at hr
      have sub : range (ρ ∘ s) ⊆ range ρ := by
        rintro _ ⟨i,rfl⟩
        exact mem_range_self _
      have hseed : ρ x ∈ range (ρ ∘ s) := (ind _ sub) ▸
        (show ρ x ∈ clF (fun _ => 2) F (range (ρ ∘ s)) ∩ range ρ from
          ⟨hr,mem_range_self _⟩)
      obtain ⟨i,hi⟩ := hseed
      exact ⟨i,ir hi⟩
    · rintro ⟨i,rfl⟩
      have hr : ρ (s i) ∈ range (f s) := by
        rw [hf]
        exact subset_clF _ _ _ (mem_range_self i)
      exact close s (.inl (.inr false)) _ _ hr hr
  refine ⟨f,mf,?_,?_,?_,?_,?_⟩
  · intro s
    exact close s (.inl (.inl ())) (f s 0) (f s 0) (mem_range_self _) (mem_range_self _)
  · intro s n k a p hp
    exact close s (.inr (.inl ⟨n,k,a⟩)) p p hp hp
  · intro s n k a task p q hp hq
    exact close s (.inr (.inr ⟨n,k,a,task⟩)) p q hp hq
  · intro s t eq
    rw [hf,hf,range_comp,range_comp,eq]
  · intro s t h x hx
    obtain ⟨a,ha⟩ := hτ (mem_range_self (ρ x))
    have hs := (recover s x).mpr hx
    apply (recover t x).mp
    rw [← ha] at hs ⊢
    exact h a hs

end IU.Ch5.Marker

#print axioms IU.Ch5.Marker.family

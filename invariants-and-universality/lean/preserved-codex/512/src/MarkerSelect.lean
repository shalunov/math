import MarkerSpec
import ClosedChoice

/-! Borel choices for one stage of the model construction in Marker,
Lemma 2.5, used at the base step of `ind:test`. -/

open FirstOrder Set

namespace IU.Ch5.Marker

variable {L : Language.{0,0}} {M : Type} [L.Structure M] (D : Coding L M)
variable {n k : ℕ}

private abbrev Input := RealCode × RealCode
private abbrev SpaceOfChoices := Input × RealCode

private def different (i : Fin n) : L.Formula (Fin (n+1)) :=
  ((Language.Term.var 0).equal (Language.Term.var i.succ)).not

/-- A valid extension has the prescribed tail and a new first entry. -/
private def fresh (n : ℕ) : Set SpaceOfChoices :=
  {r | r.2 ∈ range (D.code (n+1)) ∧ D.proj (@Fin.succ n) r.2 = r.1.1 ∧
    ∀ i : Fin n, D.test (n+1) (different i) r.2 = true}

private theorem closed_fresh (n : ℕ) : IsClosed (fresh D n) := by
  have whole : IsClosed {r : SpaceOfChoices | ∀ i : Fin n,
      D.test (n+1) (different i) r.2 = true} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter (fun i => isClosed_eq
      ((D.continuous_test (n+1) (different i)).comp continuous_snd) continuous_const)
  exact ((D.closed _).preimage continuous_snd).inter
    ((isClosed_eq ((D.continuous_proj (@Fin.succ n)).comp continuous_snd)
      (continuous_fst.comp continuous_fst)).inter whole)

private theorem different_iff (x : Fin n → M) (z : M) (i : Fin n) :
    D.test (n+1) (different i) (D.code (n+1) (Fin.cons z x)) = true ↔ z ≠ x i := by
  rw [D.truth]
  simp [different]

/-- Move an extension of a tuple of the same complete type to the actual
old tuple. The equality tests ensure that the new point is still fresh. -/
private theorem mem_fresh (x : Fin n → M) (q t : RealCode) :
    ((D.code n x, q), t) ∈ fresh D n ↔
      ∃ z : M, (∀ i, z ≠ x i) ∧ D.code (n+1) (Fin.cons z x) = t := by
  constructor
  · rintro ⟨⟨v, rfl⟩, htail, hne⟩
    rw [D.project] at htail
    obtain ⟨z, hz⟩ := D.extend n (v ∘ Fin.succ) x htail (v 0)
    have restore : Fin.cons (v 0) (v ∘ Fin.succ) = v := by
      funext i
      cases i using Fin.cases <;> simp
    rw [restore] at hz
    refine ⟨z, fun i => (different_iff D x z i).mp ?_, hz.symm⟩
    rw [← hz]
    exact hne i
  · rintro ⟨z, hne, rfl⟩
    refine ⟨mem_range_self _, ?_, fun i => (different_iff D x z i).mpr (hne i)⟩
    rw [D.project]
    exact congrArg (D.code n) (funext fun i => Fin.cons_succ _ _ i)

private def subtuple (a : Fin k → Fin n) : Fin (k+1) → Fin (n+1) :=
  Fin.cons 0 (Fin.succ ∘ a)

/-- With no formula supplied we require the entire projected type. -/
private def fulfills (a : Fin k → Fin n) (task : Option (L.Formula (Fin (k+1)))) :
    Set SpaceOfChoices :=
  match task with
  | none => {r | D.proj (subtuple a) r.2 = r.1.2}
  | some φ => {r | D.test (k+1) φ (D.proj (subtuple a) r.2) = true}

private theorem closed_fulfills (a : Fin k → Fin n) (task : Option (L.Formula (Fin (k+1)))) :
    IsClosed (fulfills D a task) := by
  have proj : Continuous (fun r : SpaceOfChoices => D.proj (subtuple a) r.2) :=
    (D.continuous_proj (subtuple a)).comp continuous_snd
  cases task with
  | none => exact isClosed_eq proj (continuous_snd.comp continuous_fst)
  | some φ => exact isClosed_eq ((D.continuous_test _ φ).comp proj) continuous_const

private theorem mem_fulfills (a : Fin k → Fin n) (task : Option (L.Formula (Fin (k+1))))
    (q : RealCode) (x : Fin n → M) (z : M) :
    ((D.code n x,q), D.code (n+1) (Fin.cons z x)) ∈ fulfills D a task ↔
      Request D task q (x ∘ a) z := by
  have project : D.proj (subtuple a) (D.code (n+1) (Fin.cons z x)) =
      D.code (k+1) (Fin.cons z (x ∘ a)) := by
    rw [D.project]
    apply congrArg (D.code (k+1))
    funext i
    cases i using Fin.cases <;> simp [subtuple]
  cases task <;> simp only [fulfills, Request, Set.mem_ofPred_eq, project, D.truth]

/-- Prefer a fresh extension fulfilling the request. The projection of
that closed relation is closed. Off it we use the fresh-only selector. -/
private theorem select_step [Infinite M] (a : Fin k → Fin n)
    (task : Option (L.Formula (Fin (k+1)))) :
    ∃ f : Input → RealCode, Measurable f ∧ ∀ (q : RealCode) (x : Fin n → M),
      ∃ z : M, (∀ i, z ≠ x i) ∧ D.code (n+1) (Fin.cons z x) = f (D.code n x, q) ∧
        ((∃ y, Request D task q (x ∘ a) y) →
          (∃ i, Request D task q (x ∘ a) (x i)) ∨ Request D task q (x ∘ a) z) := by
  classical
  have : PolishSpace RealCode := by
    let := TopologicalSpace.metrizableSpaceMetric RealCode
    infer_instance
  let R := fresh D n ∩ fulfills D a task
  have hR : IsClosed R := (closed_fresh D n).inter (closed_fulfills D a task)
  obtain ⟨g, mg, hg⟩ := closedChoice R hR
  obtain ⟨f, mf, hf⟩ := closedChoice (fresh D n) (closed_fresh D n)
  let A := Prod.fst '' R
  have hA : IsClosed A := isClosedMap_fst_of_compactSpace _ hR
  refine ⟨A.piecewise g f, mg.piecewise hA.measurableSet mf, ?_⟩
  intro q x
  by_cases h : (D.code n x, q) ∈ A
  · rw [Set.piecewise_eq_of_mem A _ _ h]
    obtain ⟨⟨p,t⟩, ht, hp⟩ := h
    change p = _ at hp
    subst p
    obtain ⟨h1, h2⟩ := hg (D.code n x, q) ⟨t, ht⟩
    obtain ⟨z, hz, eq⟩ := (mem_fresh D x q _).mp h1
    refine ⟨z, hz, eq, fun _ => Or.inr ((mem_fulfills D a task q x z).mp ?_)⟩
    rw [eq]
    exact h2
  · rw [Set.piecewise_eq_of_notMem A _ _ h]
    obtain ⟨w, hw⟩ := (Set.finite_range x).exists_notMem
    have freshW : ∀ i, w ≠ x i := fun i he => hw ⟨i, he.symm⟩
    have ht := hf (D.code n x, q)
      ⟨_, (mem_fresh D x q _).mpr ⟨w, freshW, rfl⟩⟩
    obtain ⟨z, hz, eq⟩ := (mem_fresh D x q _).mp ht
    refine ⟨z, hz, eq, ?_⟩
    rintro ⟨y, hy⟩
    by_cases old : y ∈ Set.range x
    · obtain ⟨i, rfl⟩ := old
      exact Or.inl ⟨i, hy⟩
    · have freshY : ∀ i, y ≠ x i := fun i he => old ⟨i, he.symm⟩
      exact (h ⟨((D.code n x,q), D.code (n+1) (Fin.cons y x)),
        ⟨(mem_fresh D x q _).mpr ⟨y, freshY, rfl⟩,
          (mem_fulfills D a task q x y).mpr hy⟩, rfl⟩).elim

theorem chooser [Infinite M] (D : Coding L M) : Nonempty (Chooser D) := by
  classical
  let h := fun {n k} (a : Fin k → Fin n) task => select_step D a task
  exact ⟨⟨fun a task p q => (h a task).choose (p,q), fun a task => (h a task).choose_spec.1,
    fun a task => (h a task).choose_spec.2⟩⟩

end IU.Ch5.Marker

#print axioms IU.Ch5.Marker.chooser

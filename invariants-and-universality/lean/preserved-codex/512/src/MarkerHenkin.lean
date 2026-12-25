import MarkerSpec

/-!
Marker's construction of the countable witness sequence used at step one
of Independent-Classes.tex, ind:test, lines 126–128.
-/

open FirstOrder
open scoped FirstOrder

namespace IU.Ch5.Marker

private abbrev Job (L : Language.{0,0}) (U : Type) :=
  Σ k : ℕ, (Fin k → U) × Option (L.Formula (Fin (k+1))) × ℕ

/-- The parameters of a request are indexed in order of arrival. A stage
tuple lists them in reverse order. Revisit each request arbitrarily late
so it is processed even if its first occurrence preceded a parameter. -/
private theorem schedule (L : Language.{0,0}) [Countable L.Symbols] :
    ∃ p : ∀ n : ℕ, Job L (Fin n),
      ∀ (k : ℕ) (a : Fin k → ℕ) (task : Option (L.Formula (Fin (k+1)))) (j : ℕ),
      ∃ (n : ℕ) (r : Fin k → Fin n),
        p n = ⟨k,r,task,j⟩ ∧ ∀ t, (r t).rev.val = a t := by
  classical
  have : Nonempty (Job L ℕ) := ⟨⟨0,Fin.elim0,none,0⟩⟩
  obtain ⟨d, hd⟩ := exists_surjective_nat (Job L ℕ)
  let prepare (n : ℕ) (w : Job L ℕ) : Job L (Fin n) :=
    if h : ∀ t, w.2.1 t < n then
      ⟨w.1, fun t => (⟨w.2.1 t,h t⟩ : Fin n).rev, w.2.2⟩
    else ⟨0,Fin.elim0,none,0⟩
  refine ⟨fun n => prepare n (d (Nat.unpair n).1), ?_⟩
  intro k a task j
  obtain ⟨m,hm⟩ := hd ⟨k,a,task,j⟩
  obtain ⟨b,hb⟩ := (Set.finite_range a).bddAbove
  let n := Nat.pair m (b+1)
  have h (t : Fin k) : a t < n :=
    Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (hb (Set.mem_range_self t))) (Nat.right_le_pair _ _)
  refine ⟨n,fun t => (⟨a t,h t⟩ : Fin n).rev,?_,?_⟩
  · have key : d (Nat.unpair n).1 = ⟨k,a,task,j⟩ := by
      simpa only [n, Nat.unpair_pair] using hm
    change prepare n (d (Nat.unpair n).1) = _
    rw [key]
    simp only [prepare, h, implies_true, dite_eq_left]
  · intro t
    rw [Fin.rev_rev]

variable {L : Language.{0,0}} {M : Type} [L.Structure M] (D : Coding L M)

/-- A satisfiable request either has a witness among the current parameters
or receives the new element. -/
private def served (s : ℕ → RealCode) {n : ℕ} (x : Fin n → M) (z : M)
    (w : Job L (Fin n)) :=
  (∃ y, Request D w.2.2.1 (s w.2.2.2) (x ∘ w.2.1) y) →
    (∃ i, Request D w.2.2.1 (s w.2.2.2) (x ∘ w.2.1) (x i)) ∨
      Request D w.2.2.1 (s w.2.2.2) (x ∘ w.2.1) z

/-- The selected elements themselves need no measurable structure. Their
finite tuple codes are measurable and stay in every closed collection
containing the input codes and the empty tuple code. -/
theorem henkin [Countable L.Symbols] (C : Chooser D) :
    ∃ h : (ℕ → RealCode) → ℕ → M,
      (∀ s, Function.Injective (h s)) ∧
      (∀ k (a : Fin k → ℕ), Measurable fun s => D.code k (h s ∘ a)) ∧
      (∀ s (S : Set RealCode), Set.range s ⊆ S → D.code 0 Fin.elim0 ∈ S →
        (∀ {n k : ℕ} (a : Fin k → Fin n) p, p ∈ S → D.proj a p ∈ S) →
        (∀ {n k : ℕ} (a : Fin k → Fin n) task p q, p ∈ S → q ∈ S →
          C.step a task p q ∈ S) →
        ∀ k (a : Fin k → ℕ), D.code k (h s ∘ a) ∈ S) ∧
      (∀ s k (a : Fin k → ℕ) task j, (∃ z, Request D task (s j) (h s ∘ a) z) →
        ∃ i, Request D task (s j) (h s ∘ a) (h s i)) := by
  classical
  obtain ⟨p,hp⟩ := schedule L
  choose z hz using fun n (s : ℕ → RealCode) (x : Fin n → M) =>
    C.spec (p n).2.1 (p n).2.2.1 (s (p n).2.2.2) x
  let stage (s : ℕ → RealCode) : ∀ n : ℕ, Fin n → M :=
    Nat.rec (motive := fun n => Fin n → M) Fin.elim0 (fun n x => Fin.cons (z n s x) x)
  let h (s : ℕ → RealCode) (n : ℕ) := z n s (stage s n)
  have upd (s : ℕ → RealCode) (n : ℕ) :
      stage s (n+1) = Fin.cons (h s n) (stage s n) := rfl
  have coord (s : ℕ → RealCode) (n : ℕ) (i : Fin n) :
      stage s n i = h s i.rev.val := by
    induction n with
    | zero => exact Fin.elim0 i
    | succ n ih =>
      rw [upd]
      cases i using Fin.cases with
      | zero => simp only [Fin.cons_zero,Fin.rev_zero,Fin.val_last]
      | succ i => simpa only [Fin.cons_succ,Fin.rev_succ,Fin.val_castSucc] using ih i
  have code_step (s : ℕ → RealCode) (n : ℕ) :
      D.code (n+1) (stage s (n+1)) =
        C.step (p n).2.1 (p n).2.2.1 (D.code n (stage s n)) (s (p n).2.2.2) :=
    (hz n s (stage s n)).2.1
  have proj (k : ℕ) (a : Fin k → ℕ) :
      ∃ (n : ℕ) (r : Fin k → Fin n), ∀ s,
        D.code k (h s ∘ a) = D.proj r (D.code n (stage s n)) := by
    obtain ⟨n,r,_,hr⟩ := hp k a none 0
    refine ⟨n,r,fun s => ?_⟩
    rw [D.project]
    exact congrArg (D.code k) (funext fun t => by simp only [Function.comp_apply,coord,hr])
  refine ⟨h,?_,?_,?_,?_⟩
  · intro s
    have fresh (i k : ℕ) (lt : i < k) : h s k ≠ h s i := by
      have f := (hz k s (stage s k)).1 (Fin.rev ⟨i,lt⟩)
      rw [coord, Fin.rev_rev] at f
      exact f
    intro i k he
    rcases lt_trichotomy i k with lt | eq | gt
    · exact (fresh i k lt he.symm).elim
    · exact eq
    · exact (fresh k i gt he).elim
  · have borel (n : ℕ) : Measurable fun s => D.code n (stage s n) := by
      induction n with
      | zero =>
        change Measurable fun _ : ℕ → RealCode => D.code 0 Fin.elim0
        exact measurable_const
      | succ n ih =>
        simp only [code_step]
        exact (C.borel (p n).2.1 (p n).2.2.1).comp
          (ih.prodMk (measurable_pi_apply (p n).2.2.2))
    intro k a
    obtain ⟨n,r,hr⟩ := proj k a
    simp only [hr]
    exact (D.continuous_proj r).measurable.comp (borel n)
  · intro s S hs h0 hproj hstep k a
    have contained (n : ℕ) : D.code n (stage s n) ∈ S := by
      induction n with
      | zero => exact h0
      | succ n ih =>
        rw [code_step]
        exact hstep _ _ _ _ ih (hs (Set.mem_range_self _))
    obtain ⟨n,r,hr⟩ := proj k a
    rw [hr]
    exact hproj r _ (contained n)
  · intro s k a task j hex
    obtain ⟨n,r,hp',hr⟩ := hp k a task j
    have req : served D s (stage s n) (h s n) (p n) := (hz n s (stage s n)).2.2
    rw [hp'] at req
    change (∃ y, Request D task (s j) (stage s n ∘ r) y) →
      (∃ i, Request D task (s j) (stage s n ∘ r) (stage s n i)) ∨
        Request D task (s j) (stage s n ∘ r) (h s n) at req
    have eq : stage s n ∘ r = h s ∘ a :=
      funext fun t => by simp only [Function.comp_apply,coord,hr]
    rw [eq] at req
    rcases req hex with ⟨i,hi⟩ | hn
    · exact ⟨i.rev.val, coord s n i ▸ hi⟩
    · exact ⟨n,hn⟩

end IU.Ch5.Marker

#print axioms IU.Ch5.Marker.henkin

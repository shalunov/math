import IU634Limit

/-! # Invariants and Universality, Lemma 6.3.4 (printed p. 90)

The proof uses the finite-word extension from Chapter 3 on all assignments
to a finite square, then reads the stabilized prefixes. The marker may
vary with the test. With no marker the implication in Test.trigger is
vacuous, so membership in that dense open set is unconditional.
-/

namespace InvariantsUniversality.Chapter6.Thinning

open Function
variable {D : Rows}

def idle (D : Rows) : Test D where
  use := ∅
  marker := none
  doubled := by simp
  U := Set.univ
  ho := isOpen_univ
  hd := dense_univ

/-- Lemma 6.3.4. One map meets every test on all the required inputs.
The rowwise clauses also record the stronger properties used in §6.4. -/
theorem simultaneous_thinning (D : Rows) (self : ∀ j, j ∈ D j)
    {I : Type*} [Countable I] (t : I → Test D) :
    ∃ F : Grid → Grid, Continuous F ∧
      (∀ x y, RowsE0 (F x) (F y) ↔ RowsE0 x y) ∧
      (∀ j x y, (∀ r ∈ D j, x r = y r) → F x j = F y j) ∧
      (∀ j x y, F x j = F y j → x j = y j) ∧
      (∀ j x y, E0 (F x j) (F y j) → E0 (x j) (y j)) ∧
      (∀ j x y, (∀ r ∈ D j, E0 (x r) (y r)) → E0 (F x j) (F y j)) ∧
      (∀ a x, (t a).trigger x → (t a).images F x ∈ (t a).U) := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat I
  let T := extend f t (fun _ => idle D)
  refine ⟨limitMap T,continuous_limit T,?_,fun _ _ _ => limit_local T self,
    fun _ _ _ => limit_injective_row T,fun _ _ _ => limit_reflects T,
    fun _ _ _ => limit_preserves T self,?_⟩
  · intro x y
    exact ⟨fun h j => limit_reflects T (h j),
      fun h _ => limit_preserves T self (fun r _ => h r)⟩
  · intro a x
    have h : T (f a) = t a := hf.extend_apply t _ a
    rw [← h]
    exact passes T (f a) x

/-- Singleton dependencies give separate continuous injective reductions.
Every occupied doubled row must be the marker, hence there is at most one.
This includes the finite-row clause and permits independent singleton inputs. -/
theorem individual_reductions {I : Type*} [Countable I] (t : I → Test (fun j => {j})) :
    ∃ f : ℕ → C → C, (∀ j, Continuous (f j) ∧ Injective (f j) ∧
      ∀ u v, E0 (f j u) (f j v) ↔ E0 u v) ∧
      (∀ a x, (t a).trigger x →
        (fun s : ↥(t a).use => f s.val.1 (x s.val.2 s.val.1)) ∈ (t a).U) := by
  obtain ⟨F,hF,_,loc,inj,reflects,preserves,pass⟩ :=
    simultaneous_thinning (fun j => {j}) (by simp) t
  let constGrid (x : C) : Grid := fun _ => x
  let f (j : ℕ) (x : C) := F (constGrid x) j
  have eq (x : Grid) (j : ℕ) : f j (x j) = F x j := by
    apply loc
    intro r hr
    rw [Finset.mem_singleton.mp hr]
  refine ⟨f,fun j => ⟨?_,?_,?_⟩,?_⟩
  · exact (continuous_apply j).comp (hF.comp (continuous_pi fun _ => continuous_id))
  · exact fun u v h => inj j (constGrid u) (constGrid v) h
  · exact fun u v => ⟨reflects j (constGrid u) (constGrid v),
      fun h => preserves j (constGrid u) (constGrid v) (fun _ _ => h)⟩
  · intro a x hx
    simp only [eq]
    exact pass a x hx

end InvariantsUniversality.Chapter6.Thinning

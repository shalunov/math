module
public import JointGroupsStageMultilinearExact

@[expose] public section
open scoped Classical
universe u
namespace IU.Root.Ch17.JointGroups
noncomputable section

section SequenceMulti
variable {r : ℕ} {A : Fin r → Type u} {D : Type u} [∀ i, AddCommGroup (A i)] [AddCommGroup D]
variable (t : ℕ → MultilinearMap ℤ A D)

def multiSequenceValue (x : ∀ i, SequenceQuotient (A i)) : SequenceQuotient D :=
  sequenceMk (fun k => t k (fun i => (sequenceMk_surjective (x i)).choose k))

theorem multiSequenceValue_on (x : ∀ i, ℕ → A i) :
    multiSequenceValue t (fun i => sequenceMk (x i)) = sequenceMk (fun k => t k (fun i => x i k)) := by
  let y (i : Fin r) := (sequenceMk_surjective (sequenceMk (x i))).choose
  have h (i : Fin r) : sequenceMk (y i) = sequenceMk (x i) :=
    (sequenceMk_surjective (sequenceMk (x i))).choose_spec
  obtain ⟨N,hN⟩ := finite_eventual_bound _ (fun i => (sequenceMk_eq_iff _ _).mp (h i))
  apply (sequenceMk_eq_iff _ _).mpr
  exact ⟨N,fun k hk => congrArg (t k) (funext (hN k hk))⟩

theorem sequenceMk_update_multi (x : ∀ i, ℕ → A i) (i : Fin r) (a : ℕ → A i) :
    (fun j => sequenceMk (Function.update x i a j)) =
      Function.update (fun j => sequenceMk (x j)) i (sequenceMk a) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

omit [∀ i, AddCommGroup (A i)] in
theorem sequence_update_eval (x : ∀ i, ℕ → A i) (i : Fin r) (a : ℕ → A i) (k : ℕ) :
    (fun j => Function.update x i a j k) =
      Function.update (fun j => x j k) i (a k) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

def sequenceMultilinear : MultilinearMap ℤ (fun i => SequenceQuotient (A i)) (SequenceQuotient D) :=
  MultilinearMap.mk' (multiSequenceValue t)
    (fun x i a b => by
      choose y hy using fun i => sequenceMk_surjective (x i)
      obtain ⟨a',ha⟩ := sequenceMk_surjective a
      obtain ⟨b',hb⟩ := sequenceMk_surjective b
      have he : (fun j => sequenceMk (y j)) = x := funext hy
      rw [← he,← ha,← hb,← map_add,← sequenceMk_update_multi,← sequenceMk_update_multi,
        ← sequenceMk_update_multi,multiSequenceValue_on,multiSequenceValue_on,multiSequenceValue_on,
        ← map_add]
      congr 1
      funext k
      simp only [Pi.add_apply,sequence_update_eval]
      exact (t k).map_update_add (fun j => y j k) i (a' k) (b' k))
    (fun x i n a => by
      choose y hy using fun i => sequenceMk_surjective (x i)
      obtain ⟨a',ha⟩ := sequenceMk_surjective a
      have he : (fun j => sequenceMk (y j)) = x := funext hy
      rw [← he,← ha,← map_zsmul,← sequenceMk_update_multi,← sequenceMk_update_multi,
        multiSequenceValue_on,multiSequenceValue_on,← map_zsmul]
      congr 1
      funext k
      simp only [Pi.smul_apply,sequence_update_eval]
      exact (t k).map_update_smul (fun j => y j k) i n (a' k))

theorem sequenceMultilinear_on (x : ∀ i, ℕ → A i) :
    sequenceMultilinear t (fun i => sequenceMk (x i)) =
      sequenceMk (fun k => t k (fun i => x i k)) :=
  multiSequenceValue_on t x
end SequenceMulti

#print axioms sequenceMultilinear_on
end
end IU.Root.Ch17.JointGroups

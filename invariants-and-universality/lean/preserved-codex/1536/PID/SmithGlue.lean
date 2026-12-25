import PID.Smith
import Mathlib.LinearAlgebra.Multilinear.Basic
import Mathlib.SetTheory.Cardinal.Basic

/-!
# Multilinear descent and its retraction

Adapted to modules from JointGroupsSequenceMultilinearExact and
JointGroupsSortedGlueExact. All inputs and the target may have different
module structures in the descent step.
-/

open scoped Classical Cardinal
namespace PIDVariant
noncomputable section
universe t u v

variable {R : Type t} [CommRing R]

section SequenceMulti
variable {r : ℕ} {A : Fin r → Type u} {D : Type v} [∀ i, AddCommGroup (A i)] [AddCommGroup D]
variable [∀ i, Module R (A i)] [Module R D]
variable (t : ℕ → MultilinearMap R A D)

def multiSequenceValue (x : ∀ i, Reduced R (A i)) : Reduced R D :=
  sequenceMk R D (fun k => t k (fun i => (sequenceMk_surjective R (x i)).choose k))

theorem multiSequenceValue_on (x : ∀ i, ℕ → A i) :
    multiSequenceValue t (fun i => sequenceMk R (A i) (x i)) = sequenceMk R D (fun k => t k (fun i => x i k)) := by
  let y (i : Fin r) := (sequenceMk_surjective R (sequenceMk R (A i) (x i))).choose
  have h (i : Fin r) : sequenceMk R (A i) (y i) = sequenceMk R (A i) (x i) :=
    (sequenceMk_surjective R (sequenceMk R (A i) (x i))).choose_spec
  obtain ⟨N,hN⟩ := finite_eventual_bound _ (fun i => (sequenceMk_eq_iff R _ _).mp (h i))
  apply (sequenceMk_eq_iff R _ _).mpr
  exact ⟨N,fun k hk => congrArg (t k) (funext (hN k hk))⟩

theorem sequenceMk_update_multi (x : ∀ i, ℕ → A i) (i : Fin r) (a : ℕ → A i) :
    (fun j => sequenceMk R (A j) (Function.update x i a j)) =
      Function.update (fun j => sequenceMk R (A j) (x j)) i (sequenceMk R (A i) a) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

omit [∀ i, AddCommGroup (A i)] [∀ i, Module R (A i)] in
theorem sequence_update_eval (x : ∀ i, ℕ → A i) (i : Fin r) (a : ℕ → A i) (k : ℕ) :
    (fun j => Function.update x i a j k) =
      Function.update (fun j => x j k) i (a k) := by
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne h]

def sequenceMultilinear : MultilinearMap R (fun i => Reduced R (A i)) (Reduced R D) :=
  MultilinearMap.mk' (multiSequenceValue t)
    (fun x i a b => by
      choose y hy using fun i => sequenceMk_surjective R (x i)
      obtain ⟨a',ha⟩ := sequenceMk_surjective R a
      obtain ⟨b',hb⟩ := sequenceMk_surjective R b
      have he : (fun j => sequenceMk R (A j) (y j)) = x := funext hy
      rw [← he,← ha,← hb,← map_add,← sequenceMk_update_multi,← sequenceMk_update_multi,
        ← sequenceMk_update_multi,multiSequenceValue_on,multiSequenceValue_on,multiSequenceValue_on,
        ← map_add]
      congr 1
      funext k
      simp only [Pi.add_apply,sequence_update_eval]
      exact (t k).map_update_add (fun j => y j k) i (a' k) (b' k))
    (fun x i n a => by
      choose y hy using fun i => sequenceMk_surjective R (x i)
      obtain ⟨a',ha⟩ := sequenceMk_surjective R a
      have he : (fun j => sequenceMk R (A j) (y j)) = x := funext hy
      rw [← he,← ha,← map_smul,← sequenceMk_update_multi,← sequenceMk_update_multi,
        multiSequenceValue_on,multiSequenceValue_on,← map_smul]
      congr 1
      funext k
      simp only [Pi.smul_apply,sequence_update_eval]
      exact (t k).map_update_smul (fun j => y j k) i n (a' k))

theorem sequenceMultilinear_on (x : ∀ i, ℕ → A i) :
    sequenceMultilinear t (fun i => sequenceMk R (A i) (x i)) =
      sequenceMk R D (fun k => t k (fun i => x i k)) :=
  multiSequenceValue_on t x
end SequenceMulti


theorem reduced_card (R : Type t) [CommRing R] {A : Type u} [AddCommGroup A] [Module R A]
    {b : Cardinal.{u}} (hA : Cardinal.mk A ≤ b) : Cardinal.mk (Reduced R A) ≤ b ^ ℵ₀ := by
  apply (Cardinal.mk_le_of_surjective (sequenceMk_surjective R (A := A))).trans
  rw [Cardinal.mk_arrow, Cardinal.lift_uzero, Cardinal.mk_nat, Cardinal.lift_aleph0]
  exact Cardinal.power_le_power_right hA

variable {L : Type u} [AddCommGroup L] [Module R L] {n : ℕ}

def reducedGlue (r : Reduced R (Reduced R L) →ₗ[R] Reduced R L)
    (B : ℕ → MultilinearMap R (fun _ : Fin n => L) (Reduced R L)) :
    MultilinearMap R (fun _ : Fin n => Reduced R L) (Reduced R L) :=
  r.compMultilinearMap (sequenceMultilinear B)

theorem reducedGlue_matches (r : Reduced R (Reduced R L) →ₗ[R] Reduced R L)
    (hr : ∀ x, r (sequenceDiagonal R (Reduced R L) x) = x)
    (B : ℕ → MultilinearMap R (fun _ : Fin n => L) (Reduced R L))
    (x : Fin n → ℕ → L) (c : Reduced R L)
    (h : ∃ N : ℕ, ∀ k ≥ N, B k (fun i => x i k) = c) :
    reducedGlue r B (fun i => sequenceMk R L (x i)) = c := by
  change r (sequenceMultilinear B (fun i => sequenceMk R L (x i))) = c
  rw [sequenceMultilinear_on]
  have he : sequenceMk R (Reduced R L) (fun k => B k (fun i => x i k)) =
       sequenceDiagonal R (Reduced R L) c :=
    (sequenceMk_eq_iff R _ (fun _ => c)).mpr h
  rw [he, hr]

#print axioms sequenceMultilinear_on
#print axioms reduced_card
#print axioms reducedGlue_matches

end
end PIDVariant

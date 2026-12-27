import IU1077StraightWords
set_option autoImplicit false
open scoped Classical
namespace IU1077.Cap.Development
noncomputable section
open Function Subgroup
namespace Straight


theorem replicate (n k) (v : List Bool) :
    value (List.replicate n k ++ v) = value v * letter k ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.cons_append,add_weight,ih,pow_succ,mul_assoc]

theorem powers (n k) : value (List.replicate n k) = letter k ^ n := by
  simpa only [List.append_nil,empty_weight,one_mul] using replicate n k []

theorem separates {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    letter false ^ m * letter true ^ n ≠ letter true ^ n * letter false ^ m := by
  intro he
  have hx : List.replicate n true ++ List.replicate m false =
      List.replicate m false ++ List.replicate n true := by
    apply free_words
    rw [replicate,replicate,powers,powers,he]
  cases m with
  | zero => omega
  | succ m =>
    cases n with
    | zero => omega
    | succ n => simp only [List.replicate_succ,List.cons_append,List.cons.injEq,
          Bool.true_eq_false, false_and] at hx

def seedStep (k : Bool) : Seed := ⟨letter k ^ Seed.index,Seed.pow_index_mem _⟩

theorem step_pow (k n) : ((seedStep k ^ n : Seed) : E) = letter k ^ (Seed.index * n) :=
  (pow_mul _ _ _).symm

theorem index_pos : 0 < Seed.index := by rw [exact_index]; decide

theorem unbounded (k) : Injective (fun n : ℕ => seedStep k ^ n) := by
  intro m n he
  have h := congrArg (fun x : Seed => x.val) he
  change ((seedStep k ^ m : Seed) : E) = ((seedStep k ^ n : Seed) : E) at h
  rw [step_pow,step_pow,← powers,← powers] at h
  have hl := congrArg List.length (free_words h)
  rw [List.length_replicate,List.length_replicate] at hl
  exact Nat.eq_of_mul_eq_mul_left index_pos hl

theorem infinite_seed : Infinite Seed := Infinite.of_injective _ (unbounded false)

theorem infinite_E : Infinite E := by
  let _ := infinite_seed
  exact Infinite.of_injective (fun x : Seed => x.val) Subtype.val_injective

theorem noncommuting {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    seedStep false ^ m * seedStep true ^ n ≠ seedStep true ^ n * seedStep false ^ m := by
  intro he
  have h := congrArg (fun x : Seed => x.val) he
  simp only [coe_mul,step_pow] at h
  exact separates (Nat.mul_pos index_pos hm) (Nat.mul_pos index_pos hn) h

theorem noncyclic_seed : ¬ IsCyclic Seed := by
  intro hc
  exact noncommuting (by decide : 0 < 1) (by decide : 0 < 1)
    (IsCyclic.isMulCommutative.is_comm.comm _ _)

theorem not_virtually_abelian (K : Subgroup Seed) [K.FiniteIndex] :
    ¬ IsMulCommutative K := by
  intro hc
  obtain ⟨m,hm,_,ha⟩ := exists_pow_mem_of_index_ne_zero
    (FiniteIndex.index_ne_zero (H := K)) (seedStep false)
  obtain ⟨n,hn,_,hb⟩ := exists_pow_mem_of_index_ne_zero
    (FiniteIndex.index_ne_zero (H := K)) (seedStep true)
  exact noncommuting hm hn (congrArg (fun x : K => x.val)
    (hc.is_comm.comm ⟨_,ha⟩ ⟨_,hb⟩))
end Straight

end
end IU1077.Cap.Development

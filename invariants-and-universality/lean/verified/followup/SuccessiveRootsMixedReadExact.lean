module
public import SuccessiveRootsBorelGroupExact
public import Mathlib.LinearAlgebra.Multilinear.Curry

@[expose] public section
universe u v
namespace InvariantsUniversality.SuccessiveRoots
open scoped Classical BigOperators
noncomputable section

abbrev Table (A : Type u) [AddCommGroup A] (j : ℕ) (D : Type v) [AddCommGroup D] :=
  MultilinearMap ℤ (fun _ : Fin j => A) D

variable {S : Type u} [AddCommGroup S] {D : Type v} [AddCommGroup D] {j : ℕ}

theorem table_update_nsmul (b : Table S j D) (x : Fin j → S) (i : Fin j) (m : ℕ) (t : S) :
    b (Function.update x i (m • t)) = m • b (Function.update x i t) := by
  induction m with
  | zero => simp [b.map_update_zero]
  | succ m ih => rw [succ_nsmul,b.map_update_add,ih,succ_nsmul]

theorem table_insensitive_multiples (b : Table S j D) (m : ℕ) (i : Fin j)
    (a c : Fin j → S) (hi : m • a i = 0) (hc : ∀ k, ∃ t : S, c k = a k + m • t)
    (hi' : c i = a i) : b c = b a := by
  classical
  let P : Finset (Fin j) → Prop := fun T => b (fun k => if k ∈ T then c k else a k)=b a
  have hp : ∀ T, P T := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp [P]
    | insert k T hk ih =>
      have hfun : (fun l => if l ∈ insert k T then c l else a l) =
          Function.update (fun l => if l ∈ T then c l else a l) k (c k) := by
        funext l
        by_cases h : l=k
        · subst l; simp
        · simp [h, Function.update_of_ne]
      change b (fun l => if l ∈ insert k T then c l else a l)=b a
      rw [hfun]
      let x : Fin j → S := fun l => if l ∈ T then c l else a l
      change b (Function.update x k (c k))=b a
      have hx : x k = a k := ite_eq_right hk
      have hxi : x i = a i := by by_cases h : i∈T <;> simp [x,h,hi']
      by_cases e : k=i
      · subst k
        rw [hi',← hx,Function.update_eq_self]
        exact ih
      · obtain ⟨t,ht⟩ := hc k
        rw [ht,b.map_update_add,← hx,Function.update_eq_self,table_update_nsmul b]
        have hh : b (Function.update x k (m • t))=0 := by
          let z := Function.update x k (m • t)
          have hzi : z i = a i := (Function.update_of_ne (Ne.symm e) _ _).trans hxi
          let q := Function.update x k t
          have hqi : q i = a i := (Function.update_of_ne (Ne.symm e) _ _).trans hxi
          calc
            b z = m • b q := table_update_nsmul b _ _ _ _
            _ = b (Function.update q i (m • q i)) := by rw [table_update_nsmul,Function.update_eq_self]
            _ = 0 := by rw [hqi,hi,b.map_update_zero]
        have hh' : m • b (Function.update x k t) = 0 := (table_update_nsmul b x k m t).symm.trans hh
        rw [hh',add_zero]
        exact ih
  simpa [P] using hp Finset.univ

def readMixed (b : Table S j D) (n m : ℕ) (hm : 0 < m) (a : Fin j → Stage S) : D :=
  b (fun i => (stageMap S n (clearStage n m) (le_clearStage n m hm) (a i)).1)

theorem readMixed_late (b : Table S j D) {n m N : ℕ} (hm : 0 < m)
    (hN : clearStage n m ≤ N) (a : Fin j → Stage S) (i : Fin j) (t : S)
    (ha : a i = baseIn S t) (ht : m • t = 0) :
    readMixed b n m hm a =
    b (fun k => (stageMap S n N ((le_clearStage n m hm).trans hN) (a k)).1) := by
  unfold readMixed
  symm
  apply table_insensitive_multiples b m i
  · rw [ha,stageMap_base]; exact ht
  · intro k
    have hh := (advance_preserves_multiple (clearStage n m) (N-clearStage n m)
      (stageMap_clears n m hm (a k))).2
    rw [← stageMap_comp (le_clearStage n m hm) hN]
    exact hh
  · rw [ha,stageMap_base,stageMap_base]

theorem readMixed_same_stage (b : Table S j D) {n m m' : ℕ} (hm : 0 < m) (hm' : 0 < m')
    (a : Fin j → Stage S) (i i' : Fin j) (t t' : S)
    (ha : a i = baseIn S t) (ha' : a i' = baseIn S t')
    (ht : m • t = 0) (ht' : m' • t' = 0) :
    readMixed b n m hm a = readMixed b n m' hm' a := by
  let N := max (clearStage n m) (clearStage n m')
  rw [readMixed_late b hm (N:=N) (le_max_left _ _) a i t ha ht,
    readMixed_late b hm' (N:=N) (le_max_right _ _) a i' t' ha' ht']

theorem readMixed_change_stage (b : Table S j D) {n p m : ℕ} (h : n ≤ p) (hm : 0 < m)
    (a : Fin j → Stage S) (i : Fin j) (t : S)
    (ha : a i = baseIn S t) (ht : m • t = 0) :
    readMixed b n m hm a = readMixed b p m hm (fun k => stageMap S n p h (a k)) := by
  let N := max (clearStage n m) (clearStage p m)
  have ha' : stageMap S n p h (a i) = baseIn S t := by rw [ha,stageMap_base]
  rw [readMixed_late b hm (N:=N) (le_max_left _ _) a i t ha ht,
    readMixed_late b hm (N:=N) (le_max_right _ _) (fun k => stageMap S n p h (a k)) i t ha' ht]
  simp only [stageMap_comp]

def annihilator (hS : ∀ t : S, ∃ m : ℕ, 0 < m ∧ m • t = 0) (t : S) : ℕ :=
  Nat.find (hS t)

theorem annihilator_pos (hS : ∀ t : S, ∃ m : ℕ, 0 < m ∧ m • t = 0) (t : S) :
    0 < annihilator hS t := (Nat.find_spec (hS t)).1

theorem annihilator_kills (hS : ∀ t : S, ∃ m : ℕ, 0 < m ∧ m • t = 0) (t : S) :
    annihilator hS t • t = 0 := (Nat.find_spec (hS t)).2
end
end InvariantsUniversality.SuccessiveRoots
#print axioms InvariantsUniversality.SuccessiveRoots.readMixed_same_stage
#print axioms InvariantsUniversality.SuccessiveRoots.readMixed_change_stage

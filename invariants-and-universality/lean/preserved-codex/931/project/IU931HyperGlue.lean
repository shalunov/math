import IU931HyperConfig
import IU931HyperLimit

/-! A variable-arity gluing step. The old wire endpoints agree on the
new child index because the old split leaves every later digit in place. -/
namespace InvariantsUniversality.ProductsAndOrbit931
open Set Function HKLTerminal

universe u

theorem finiteRead.continuous {a : ℕ → ℕ} {n : ℕ} {p : Baire → Baire}
    (h : finiteRead a n p) : Continuous p := by
  refine continuous_iff_continuousAt.mpr fun x => tendsto_nhds_of_eventually_eq ?_
  have nb := (PiNat.isOpen_cylinder (fun _ => ℕ) x n).eventually_mem
    (PiNat.mem_cylinder_iff.mpr fun _ _ => rfl)
  exact nb.mono fun y hy => h y x fun j hj =>
    congrArg (· % (a j + 2)) (PiNat.mem_cylinder_iff.mp hy j hj)

private theorem read_child {a : ℕ → ℕ} {n r : ℕ} {P : ℕ → Baire → Baire}
    (h : ∀ i, finiteRead a n (P i)) :
    finiteRead (update a n r) (n+1) (fun x => P (x n % (r+2)) x) := by
  intro x y same
  have last := same n (Nat.lt_succ_self n)
  rw [update_self] at last
  dsimp only
  rw [last]
  apply h
  intro j hj
  simpa only [update_of_ne hj.ne] using same j (Nat.lt_succ_of_lt hj)

theorem hyper_glue {X : Type u} {v : Baire → X} {e : ℕ → ℕ → Baire → ℕ → X}
    {s : ℕ → Baire} {a : ℕ → ℕ} {n : ℕ} {p : Baire → Baire}
    {q : ℕ → Baire → Baire} {B : Set X} (r : ℕ) (z : Baire)
    (head : ∀ i, e n r z i ∈ hyperHeads v e (treeBranch s) a n p q B (s n))
    (modulo : ∀ i, e n r z (i % (r+2)) = e n r z i) :
    ∃ p' q', hyperConfig v e (treeBranch s) (Function.update a n r) (n+1) p' q' B ∧
      (∀ x j, j < n → p' x j = p x j) ∧ ∀ m < n, ∀ x j, j < n → q' m x j = q m x j := by
  simp only [hyperHeads, mem_ofPred_eq] at head
  choose P Q conf vertices wires eq using head
  let p' (x : Baire) := P (x n % (r+2)) x
  let q' (m : ℕ) (x : Baire) := if m = n then z else Q (x n % (r+2)) m x
  refine ⟨p',q',⟨read_child (fun i => (conf i).1), ?_,
    fun x => (conf (x n % (r+2))).2.2.1 x, ?_⟩, ?_, ?_⟩
  · intro m hm
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with h | rfl
    · simpa only [q', ite_eq_right h.ne] using
        (read_child (a := a) (n := n) (r := r) (P := fun i => Q i m)
          (fun i => (conf i).2.1 m h))
    · intro x y _
      simp [q']
  · intro m hm x i
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with h | h
    · have child : treeBranch s m i x n = x n := by simp [treeBranch,h.not_gt,h.ne']
      simp only [p',q',update_of_ne h.ne,ite_eq_right h.ne,child]
      exact (conf (x n % (r+2))).2.2.2 m h x i
    · subst m
      have digit : treeBranch s n i x n = i := by simp [treeBranch]
      have atHead : P (i % (r+2)) (treeBranch s n i x) = P (i % (r+2)) (s n) :=
        (conf _).1 _ _ fun j hj => by simp [treeBranch,hj]
      simp only [p',q',update_self,ite_true,digit,atHead,eq,modulo]
  · intro x j hj
    simpa only [cutOut,ite_eq_left hj] using congrFun (vertices (x n % (r+2)) x) j
  · intro m hm x j hj
    simpa only [cutOut,ite_eq_left hj,q',ite_eq_right hm.ne] using
      congrFun (wires (x n % (r+2)) m hm x) j

end InvariantsUniversality.ProductsAndOrbit931

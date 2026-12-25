import Solution.Bounded

/-! ## Sparse output of the deterministic learner

Repeated atoms are retained. The list and its evaluator only traverse the
observed groups and the columns returned by their individual solves.
-/
noncomputable section
open Finset Cube.Stat
namespace Cube.Fit.Bounded

variable {V I : Type} [DecidableEq V] [Fintype V] [Fintype I] {m : ℕ}

def weighted (z : ℝ) (l : List (Finset V × ℚ)) : List (Finset V × ℝ) :=
  l.map fun e => (e.1,z*(e.2:ℝ))

def evalAtoms (l : List (Finset V × ℝ)) (T : Finset V) : ℝ :=
  (l.map fun e => e.2 * hit e.1 T).sum

def combineAtoms (l : List ℝ) (out : ℝ → List (Finset V × ℚ)) :=
  l.flatMap fun z => weighted z (out z)

lemma weighted_eval (z : ℝ) (l : List (Finset V × ℚ)) (T : Finset V) :
    evalAtoms (weighted z l) T =
      z * coverage (fun E => (Project.compact l E:ℝ)) T := by
  induction l with
  | nil => simp [weighted,evalAtoms,coverage,Project.compact]
  | cons a l ih =>
    have e : ∑ E : Finset V, (if a.1 = E then (a.2:ℝ) else 0) * hit E T =
        (a.2:ℝ) * hit a.1 T := by simp [ite_mul]
    simp only [weighted,evalAtoms,List.map_cons,List.sum_cons]
    change z * (a.2:ℝ) * hit a.1 T + evalAtoms (weighted z l) T = _
    rw [ih]
    simp only [coverage,Project.compact,List.map_cons,List.sum_cons,Rat.cast_add,
      apply_ite (fun x : ℚ => (x:ℝ)),Rat.cast_zero,add_mul,sum_add_distrib,e]
    ring

lemma combine_eval (l : List ℝ) (out : ℝ → List (Finset V × ℚ)) (T : Finset V) :
    evalAtoms (combineAtoms l out) T =
      (l.map fun z => z * coverage (fun E => (Project.compact (out z) E:ℝ)) T).sum := by
  induction l with
  | nil => simp [combineAtoms,evalAtoms]
  | cons a l ih =>
    have e (u r : List (Finset V × ℝ)) : evalAtoms (u ++ r) T = evalAtoms u T + evalAtoms r T :=
      by simp [evalAtoms,List.map_append,List.sum_append]
    change evalAtoms (weighted a (out a) ++ combineAtoms l out) T = _
    rw [e,weighted_eval,ih,List.map_cons,List.sum_cons]

lemma combine_sorted (v L : Fin m → ℝ) (out : ℝ → List (Finset V × ℚ)) (T : Finset V) :
    evalAtoms (combineAtoms ((keys v L).sort (· ≤ ·)) out) T =
      coverage (assemble v L (fun z E => (Project.compact (out z) E:ℝ))) T := by
  let l := (keys v L).sort (· ≤ ·)
  have hd : l.Nodup := by simp [l]
  have hs : l.toFinset = keys v L := by ext x; simp [l]
  rw [combine_eval,covered_sum,← List.sum_toFinset _ hd,hs]

omit [Fintype V] in
lemma run_length (A : I → Finset V) (v : I → ℚ) (k : ℚ)
    (sep : (I → ℚ) → (I → ℚ) → Finset V) (n : ℕ) :
    (Project.run A v k sep n).atoms.length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Project.run,Project.step]
    exact congrArg Nat.succ ih

omit [Fintype V] in
lemma atom_length (A : I → Finset V) (v : I → ℚ) (k : ℚ)
    (sep : (I → ℚ) → (I → ℚ) → Finset V) :
    (Project.atoms A v k sep).length = Project.calls (Fintype.card I) k := by
  rw [Project.atoms,List.length_map,run_length]

lemma calls_monotone (k : ℚ) (hk : 0 ≤ k) {a b : ℕ} (h : a ≤ b) :
    Project.calls a k ≤ Project.calls b k := by
  unfold Project.calls Project.speed Project.width
  apply Nat.add_le_add_right
  apply Nat.ceil_mono
  gcongr

omit [Fintype V] [DecidableEq V] in
lemma combine_length (l : List ℝ) (out : ℝ → List (Finset V × ℚ)) (B : ℕ)
    (h : ∀ z, (out z).length ≤ B) : (combineAtoms l out).length ≤ l.length * B := by
  induction l with
  | nil => simp [combineAtoms]
  | cons a l ih =>
    change (weighted a (out a) ++ combineAtoms l out).length ≤ (l.length+1)*B
    rw [List.length_append,weighted,List.length_map,add_mul,one_mul,add_comm _ B]
    exact Nat.add_le_add (h a) ih

def columns (vs : List V) (A : Fin m → Finset V) (v L : Fin m → ℝ)
    (y : Fin m → ℕ) (N : ℕ) (z : ℝ) :=
  solveBlock vs (Learner.ordered ↥(block v L z)) (dataRows A v L z)
    (fun i => y i.val) N

def sparse (vs : List V) (s : Sample V m) : List (Finset V × ℝ) :=
  let A := fun j => (s j).1
  let v := fun j => (s j).2
  let N := Round.count v
  let L := Round.key v (List.finRange m) N
  let y := Round.code v (List.finRange m) N
  combineAtoms ((keys v L).sort (· ≤ ·)) (columns vs A v L y (Round.bits N))

def sparsePredict (l : List (Finset V × ℝ)) (T : Finset V) : ℝ :=
  evalAtoms l T / (99*(Learner.factor V:ℝ))

/-- The list of terms returns the very same answer on every query, even
    before any hypothesis of label consistency. -/
theorem sparse_eq (vs : List V) (s : Sample V m) (T : Finset V) :
    sparsePredict (sparse vs s) T =
      predict ((train vs s).combine s) (kappa V) T := by
  simp only [sparsePredict,sparse,Learner.factor_cast,combine_sorted,predict]
  rfl

theorem sparse_length (vs : List V) (s : Sample V m) :
    (sparse vs s).length ≤ m * Project.calls m (Learner.factor V) := by
  let A := fun j => (s j).1
  let v := fun j => (s j).2
  let N := Round.count v
  let L := Round.key v (List.finRange m) N
  let y := Round.code v (List.finRange m) N
  have b (z : ℝ) : (columns vs A v L y (Round.bits N) z).length ≤
      Project.calls m (Learner.factor V) := by
    simp only [columns,solveBlock,atom_length]
    apply calls_monotone _ (by unfold Learner.factor; positivity)
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans (Fintype.card_fin m).le
  have sz : (keys v L).card ≤ m :=
    card_image_le.trans ((card_le_univ _).trans (Fintype.card_fin m).le)
  have h := combine_length ((keys v L).sort (· ≤ ·)) _ _ b
  rw [length_sort] at h
  exact h.trans (Nat.mul_le_mul_right _ sz)

/-- Statistical guarantee for the explicit sparse answer. -/
theorem sparse_generalizes {vs : List V} {f : Finset V → ℝ} {a : ℕ} {ε η : ℝ}
    (nv : vs.Nodup) (hv : ∀ i, i ∈ vs)
    (hn : 0 < Fintype.card V) (hf : Target f) (μ : Law (Finset V))
    (ep : 0 < ε) (e1 : ε < 1) (up : 0 < η) (u1 : η < 1)
    (ha : rounds ε a) (hm : samples (Fintype.card V) ε η a ≤ m) :
    ((μ.iid m).mean fun A => bit (ε < μ.mass (outside f
      (sparsePredict (sparse vs (observations f A))) (kappa V)))) ≤ η := by
  have h (s : Sample V m) : sparsePredict (sparse vs s) =
      predict ((train vs s).combine s) (kappa V) := funext (sparse_eq vs s)
  simp_rw [h]
  exact generalizes nv hv hn hf μ ep e1 up u1 ha hm

end Cube.Fit.Bounded


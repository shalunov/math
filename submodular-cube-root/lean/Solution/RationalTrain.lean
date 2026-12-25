import Solution.Output

/-! Rational input and output, with no use of real arithmetic by the learner.
    Uniformity of all decisions under the ordered field embedding is proved
    separately from the algorithm. -/
open Finset
namespace Cube.Fit.Bounded.Rational
variable {m : ℕ} {V : Type} [DecidableEq V] [Fintype V]

abbrev Sample (V : Type) (m : ℕ) := Fin m → Finset V × ℚ

def groups (v L : Fin m → ℚ) :=
  (univ.filter (fun i => 0 < v i)).image L

def members (v L : Fin m → ℚ) (z : ℚ) :=
  (univ.filter (fun i => 0 < v i)).filter (fun i => L i = z)

def discard (A : Fin m → Finset V) (v L : Fin m → ℚ) (z : ℚ) :=
  (univ.filter fun i => v i = 0 ∨ L i < z).biUnion A

def computeBlock (vs : List V) (B : Finset (Fin m)) (A : Fin m → Finset V)
    (y : Fin m → ℕ) (N : ℕ) :=
  solveBlock vs ((univ : Finset ↥B).sort (· ≤ ·)) (fun i => A i.val) (fun i => y i.val) N

def solveGroup (vs : List V) (A : Fin m → Finset V) (v L : Fin m → ℚ)
    (y : Fin m → ℕ) (N : ℕ) (z : ℚ) :=
  computeBlock vs (members v L z) (fun i => A i \ discard A v L z) y N

def weight (z : ℚ) (l : List (Finset V × ℚ)) : List (Finset V × ℚ) :=
  l.map (fun e => (e.1,z*e.2))

def combine (l : List ℚ) (out : ℚ → List (Finset V × ℚ)) :=
  l.flatMap fun z => weight z (out z)

/-- The rational row-to-atom-list algorithm. -/
def train (vs : List V) (s : Sample V m) : List (Finset V × ℚ) :=
  let A := fun j => (s j).1
  let v := fun j => (s j).2
  let N := Round.count v
  let L := Round.key v (List.finRange m) N
  let y := Round.code v (List.finRange m) N
  combine ((groups v L).sort (· ≤ ·)) (solveGroup vs A v L y (Round.bits N))

def amount (l : List (Finset V × ℚ)) (T : Finset V) : ℚ :=
  (l.map fun e => if (T ∩ e.1).Nonempty then e.2 else 0).sum

def predict (l : List (Finset V × ℚ)) (T : Finset V) : ℚ :=
  amount l T / (99 * Learner.factor V)

noncomputable section
def embed (v : Fin m → ℚ) (i : Fin m) := (v i : ℝ)
def liftSample (s : Sample V m) : Cube.Fit.Sample V m :=
  fun i => ((s i).1, ((s i).2:ℝ))
def liftList (l : List (Finset V × ℚ)) : List (Finset V × ℝ) :=
  l.map fun e => (e.1,(e.2:ℝ))

lemma cast_scan (v : Fin m → ℚ) (B x : ℚ) (rows : List (Fin m)) :
    ((Round.scan v B x rows).out : ℝ) = (Round.scan (embed v) (B:ℝ) (x:ℝ) rows).out := by
  induction rows with
  | nil => rfl
  | cons j l ih =>
    have eq : (x:ℝ) ≤ B * embed v j ↔ x ≤ B * v j := by
      simp only [embed,← Rat.cast_mul,Rat.cast_le]
    rw [Round.scan,Round.scan]
    by_cases hj : x ≤ B * v j
    · rw [ite_eq_left hj,ite_eq_left (eq.mpr hj)]
      exact (Rat.cast_min _ _).trans (congrArg (fun a : ℝ => min a (embed v j)) ih)
    · rw [ite_eq_right hj,ite_eq_right (mt eq.mp hj)]
      exact ih

lemma cast_iterate (v : Fin m → ℚ) (B : ℚ) (rows : List (Fin m)) (k : ℕ) (x : ℚ) :
    ((Round.iterate v B rows k x).out : ℝ) =
      (Round.iterate (embed v) (B:ℝ) rows k (x:ℝ)).out := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Round.iterate,Round.iterate]
    dsimp only
    rw [ih,cast_scan]

lemma cast_key (v : Fin m → ℚ) (rows : List (Fin m)) (N : ℕ) :
    Round.key (embed v) rows N = embed (Round.key v rows N) := by
  funext i
  unfold embed Round.key
  rw [cast_iterate]
  push_cast
  rfl

lemma cast_count (v : Fin m → ℚ) : Round.count (embed v) = Round.count v := by
  simp [Round.count,embed]

lemma cast_code (v : Fin m → ℚ) (rows : List (Fin m)) :
    Round.code (embed v) rows (Round.count v) = Round.code v rows (Round.count v) := by
  funext i
  by_cases h : 0 < v i
  · have e : 0 < embed v i := Rat.cast_pos.mpr h
    obtain ⟨a,b,_⟩ := Round.ceiling_spec v rows le_rfl i h
    obtain ⟨a',b',_⟩ := Round.ceiling_spec (embed v) rows (cast_count v).le i e
    have ha := Rat.cast_le (K:=ℝ) |>.mpr a
    have hb := Rat.cast_lt (K:=ℝ) |>.mpr b
    push_cast at ha hb
    rw [cast_key] at a' b'
    simp only [embed] at a' b'
    have u : ((Round.code (embed v) rows (Round.count v) i : ℕ):ℝ) <
        (Round.code v rows (Round.count v) i : ℝ) + 1 := b'.trans_le (by linarith only [ha])
    have w : ((Round.code v rows (Round.count v) i : ℕ):ℝ) <
        (Round.code (embed v) rows (Round.count v) i : ℝ) + 1 := hb.trans_le (by linarith only [a'])
    have u' : Round.code (embed v) rows (Round.count v) i < Round.code v rows (Round.count v) i+1 :=
      by exact_mod_cast u
    have w' : Round.code v rows (Round.count v) i < Round.code (embed v) rows (Round.count v) i+1 :=
      by exact_mod_cast w
    omega
  · have e : ¬0 < embed v i := mt Rat.cast_pos.mp h
    simp only [Round.code,Round.rounded,ite_eq_right e,ite_eq_right h]

lemma positive_eq (v : Fin m → ℚ) :
    positiveRows (embed v) = univ.filter (fun i => 0 < v i) := by
  ext i; simp [positiveRows,embed]

lemma keys_eq (v L : Fin m → ℚ) :
    ((groups v L).sort (· ≤ ·)).map (fun z : ℚ => (z:ℝ)) =
      (keys (embed v) (embed L)).sort (· ≤ ·) := by
  let e : ℚ ↪ ℝ := ⟨Rat.cast,Rat.cast_injective⟩
  have h : (groups v L).map e = keys (embed v) (embed L) := by
    rw [keys,positive_eq,groups,map_eq_image,image_image]
    rfl
  rw [← h]
  exact Finset.map_sort e (groups v L) (· ≤ ·) (· ≤ ·) (fun _ _ _ _ => Rat.cast_le.symm)

lemma block_eq (v L : Fin m → ℚ) (z : ℚ) :
    members v L z = block (embed v) (embed L) (z:ℝ) := by
  rw [block,positive_eq,members]
  ext i
  simp [embed]

omit [Fintype V] in
lemma discard_eq (A : Fin m → Finset V) (v L : Fin m → ℚ) (z : ℚ) :
    discard A v L z = removed A (embed v) (embed L) (z:ℝ) := by
  unfold discard removed
  congr 1
  ext i
  simp [embed]

lemma solveGroup_eq (vs : List V) (A : Fin m → Finset V) (v L : Fin m → ℚ)
    (y : Fin m → ℕ) (N : ℕ) (z : ℚ) :
    solveGroup vs A v L y N z = columns vs A (embed v) (embed L) y N (z:ℝ) := by
  rw [solveGroup,block_eq,discard_eq]
  rfl

omit [DecidableEq V] [Fintype V] in
lemma lift_combine (l : List ℚ) (out : ℚ → List (Finset V × ℚ))
    (rout : ℝ → List (Finset V × ℚ)) (h : ∀ z, out z = rout (z:ℝ)) :
    liftList (combine l out) = combineAtoms (l.map fun z : ℚ => (z:ℝ)) rout := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change liftList (weight z (out z) ++ combine l out) =
      weighted (z:ℝ) (rout (z:ℝ)) ++ combineAtoms (l.map fun a : ℚ => (a:ℝ)) rout
    unfold liftList at *
    rw [List.map_append,h z,ih]
    simp [weight,weighted,List.map_map,Function.comp_def]

/-- Every atom, including repeated or zero-weight atoms, has the exact
    weight and index of the real-valued output after embedding. -/
theorem train_eq (vs : List V) (s : Sample V m) :
    liftList (train vs s) = sparse vs (liftSample s) := by
  let A := fun j => (s j).1
  let v := fun j => (s j).2
  let rows := List.finRange m
  let N := Round.count v
  let L := Round.key v rows N
  let y := Round.code v rows N
  have eq := lift_combine ((groups v L).sort (· ≤ ·)) _ _
    (solveGroup_eq vs A v L y (Round.bits N))
  rw [keys_eq] at eq
  unfold sparse
  change liftList (train vs s) =
    combineAtoms ((keys (embed v) (Round.key (embed v) rows (Round.count (embed v)))).sort (· ≤ ·))
      (columns vs A (embed v) (Round.key (embed v) rows (Round.count (embed v)))
        (Round.code (embed v) rows (Round.count (embed v))) (Round.bits (Round.count (embed v))))
  rw [cast_count,cast_key,cast_code]
  exact eq

omit [Fintype V] in
lemma amount_eq (l : List (Finset V × ℚ)) (T : Finset V) :
    (amount l T:ℝ) = evalAtoms (liftList l) T := by
  induction l with
  | nil => simp [amount,evalAtoms,liftList]
  | cons e l ih =>
    change (((if (T ∩ e.1).Nonempty then e.2 else 0) + amount l T : ℚ):ℝ) =
      (e.2:ℝ) * hit e.1 T + evalAtoms (liftList l) T
    rw [Rat.cast_add,ih,hit]
    by_cases h : (T ∩ e.1).Nonempty <;> simp [h]

/-- Pointwise identity for every sample and every query set, including
    training data with repeated rows, ties and zero labels. -/
theorem predict_eq (vs : List V) (s : Sample V m) (T : Finset V) :
    (predict (train vs s) T:ℝ) = sparsePredict (sparse vs (liftSample s)) T := by
  rw [predict,Rat.cast_div,amount_eq,train_eq,Rat.cast_mul,Rat.cast_ofNat]
  rfl

theorem train_length (vs : List V) (s : Sample V m) :
    (train vs s).length ≤ m * Project.calls m (Learner.factor V) := by
  have b := sparse_length vs (liftSample s)
  rw [← train_eq,liftList,List.length_map] at b
  exact b

end
end Cube.Fit.Bounded.Rational


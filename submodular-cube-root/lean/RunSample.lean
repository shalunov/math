import RunBlock
import ListFit

/-! Compose all groups into one output and counter. Both modes compute the
same sequence of rational projection problems on rational input. -/
namespace CubeRoot.Run
open Finset Cube.Fit Cube.Fit.Bounded
variable {V : Type} [Fintype V] [DecidableEq V] {m : ℕ}

def drive {K : Type} (rescale : K → ℚ → K)
    (job : K → List (Finset V × ℚ) × ℕ) : List K → List (Finset V × K) × ℕ
  | [] => ([], 0)
  | z :: zs =>
    let run := job z
    let rest := drive rescale job zs
    (run.1.map (fun e => (e.1, rescale z e.2)) ++ rest.1, run.2 + rest.2)

noncomputable def jobR (vs : List V) (A : Fin m → Finset V) (v L : Fin m → ℝ)
    (y : Fin m → ℕ) (N : ℕ) (z : ℝ) :=
  blockRun (Fintype.card V) m vs (Cube.Fit.Learner.ordered ↥(block v L z))
    (dataRows A v L z) (fun i => y i.val) N

def jobQ (vs : List V) (A : Fin m → Finset V) (v L : Fin m → ℚ)
    (y : Fin m → ℕ) (N : ℕ) (z : ℚ) :=
  let B := Rational.members v L z
  let skip := Rational.discard A v L z
  blockRun (Fintype.card V) m vs (Cube.Fit.Learner.ordered ↥B)
    (fun i => A i.val \ skip) (fun i => y i.val) N

def finish {K : Type} (m : ℕ) (out : List (Finset V × K) × ℕ) :=
  (out.1, prepMax (Fintype.card V) m + out.2 + out.1.length)

noncomputable def executeR (vs : List V) (s : Sample V m) :=
  let A := fun i => (s i).1
  let v := fun i => (s i).2
  let N := Round.count v
  let L := Round.key v (List.finRange m) N
  let y := Round.code v (List.finRange m) N
  finish m (drive (fun z : ℝ => fun q : ℚ => z * q)
    (jobR vs A v L y (Round.bits N)) ((keys v L).sort (· ≤ ·)))

def executeQ (vs : List V) (s : Rational.Sample V m) :=
  let A := fun i => (s i).1
  let v := fun i => (s i).2
  let N := Round.count v
  let L := Round.key v (List.finRange m) N
  let y := Round.code v (List.finRange m) N
  finish m (drive (fun z q : ℚ => z * q)
    (jobQ vs A v L y (Round.bits N)) ((Rational.groups v L).sort (· ≤ ·)))

omit [Fintype V] [DecidableEq V] in
private theorem drive_bounds (job : ℝ → List (Finset V × ℚ) × ℕ)
    (out : ℝ → List (Finset V × ℚ)) (l : List ℝ) (B : ℕ)
    (h : ∀ z ∈ l, (job z).1 = out z ∧ (job z).2 ≤ B) :
    let r := drive (fun z : ℝ => fun q : ℚ => z * q) job l
    r.1 = combineAtoms l out ∧ r.2 ≤ l.length * B := by
  induction l with
  | nil => simp [drive, combineAtoms]
  | cons z zs ih =>
    obtain ⟨he, hw⟩ := h z List.mem_cons_self
    obtain ⟨e,w⟩ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    simp only [drive, he, e, List.length_cons, Nat.add_mul, one_mul]
    exact ⟨rfl, by rw [Nat.add_comm (_ * B)]; exact Nat.add_le_add hw w⟩

variable {vs : List V}

theorem executeR_spec (nv : vs.Nodup) (s : Sample V m) :
    (executeR vs s).1 = sparse vs s ∧
    (executeR vs s).2 ≤ timeMax (Fintype.card V) m := by
  let n := Fintype.card V
  let A := fun i => (s i).1
  let v := fun i => (s i).2
  let N := Round.count v
  let L := Round.key v (List.finRange m) N
  let y := Round.code v (List.finRange m) N
  let l := (keys v L).sort (· ≤ ·)
  let job := jobR vs A v L y (Round.bits N)
  let out := columns vs A v L y (Round.bits N)
  have h : ∀ z ∈ l, (job z).1 = out z ∧ (job z).2 ≤ callsMax n m * stageMax n m := by
    intro z hz
    have ok := (exact_real_time nv s).1 z ((mem_sort (· ≤ ·)).mp hz)
    unfold job jobR
    rw [blockRun_spec ok]
    refine ⟨rfl, ?_⟩
    unfold blockTime
    refine (sum_le_sum (fun i hi => (ok.2 i (mem_range.mp hi)).2.2.2.2.2.2.2.1)).trans ?_
    rw [sum_const,smul_eq_mul,card_range]
    exact Nat.mul_le_mul_right _ ok.1
  obtain ⟨he, hw⟩ := drive_bounds job out l _ h
  have hlen : l.length ≤ m := by unfold l; rw [length_sort]; exact keys_size _ _
  let r := drive (fun z : ℝ => fun q : ℚ => z * q) job l
  have hout : r.1 = sparse vs s := he
  change r.1 = _ ∧ prepMax n m + r.2 + r.1.length ≤ _
  rw [hout]
  exact ⟨rfl, Nat.add_le_add (Nat.add_le_add le_rfl
    (hw.trans (Nat.mul_le_mul_right _ hlen))) (exact_real_time nv s).2.2⟩

omit [Fintype V] [DecidableEq V] in
private theorem drive_cast (p : ℚ → List (Finset V × ℚ) × ℕ)
    (q : ℝ → List (Finset V × ℚ) × ℕ) (h : ∀ z : ℚ, p z = q z) (l : List ℚ) :
    let r := drive (fun z x : ℚ => z * x) p l
    (Rational.liftList r.1, r.2) =
      drive (fun z : ℝ => fun x : ℚ => z * x) q (l.map fun z : ℚ => (z : ℝ)) := by
  induction l with
  | nil => rfl
  | cons z zs ih =>
    dsimp only at ih ⊢
    rw [drive, List.map_cons, drive, ← ih]
    simp [h, Rational.liftList, List.map_map, Function.comp_def]

theorem execute_cast (vs : List V) (s : Rational.Sample V m) :
    (Rational.liftList (executeQ vs s).1, (executeQ vs s).2) =
      executeR vs (Rational.liftSample s) := by
  let A := fun j => (s j).1
  let v := fun j => (s j).2
  let r := List.finRange m
  let N := Round.count v
  let L := Round.key v r N
  let y := Round.code v r N
  have jobs (z : ℚ) : jobQ vs A v L y (Round.bits N) z =
      jobR vs A (Rational.embed v) (Rational.embed L) y (Round.bits N) z := by
    unfold jobQ jobR
    rw [Rational.block_eq, Rational.discard_eq]
    rfl
  have e := drive_cast _ _ jobs ((Rational.groups v L).sort (· ≤ ·))
  dsimp only at e
  rw [Rational.keys_eq] at e
  let v' := Rational.embed v
  change _ = finish m (drive (fun z : ℝ => fun q : ℚ => z * q)
    (jobR vs A v' (Round.key v' r (Round.count v')) (Round.code v' r (Round.count v'))
      (Round.bits (Round.count v'))) ((keys v' (Round.key v' r (Round.count v'))).sort (· ≤ ·)))
  unfold v'
  rw [Rational.cast_count, Rational.cast_key, Rational.cast_code, ← e]
  dsimp only [finish, executeQ, Rational.liftList]
  rw [List.length_map]

omit [Fintype V] [DecidableEq V] in
private theorem lift_injective : Function.Injective (Rational.liftList (V := V)) := by
  apply List.map_injective_iff.mpr
  rintro ⟨x,a⟩ ⟨y,b⟩ h
  simpa using h

theorem executeQ_spec (nv : vs.Nodup) (s : Rational.Sample V m) :
    (executeQ vs s).1 = Rational.train vs s ∧
    (executeQ vs s).2 ≤ timeMax (Fintype.card V) m := by
  have h := executeR_spec nv (Rational.liftSample s)
  rw [← execute_cast, ← Rational.train_eq] at h
  exact ⟨lift_injective h.1, h.2⟩

end CubeRoot.Run

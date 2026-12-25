import Solution.Machine

/-! The two nested loops compute both the value and the cost. Each iteration
takes the preceding state as input. Finite functions denote indexed tables,
with the vectors in each loop materialized once per step. -/
namespace CubeRoot.Run
open Finset Cube.Fit Cube.Fit.Bounded
open Cube.Fit.Descent Cube.Fit.Descent.Bits

variable {J : Type} [Fintype J]

def search (R : List (Facet J)) (L K : ℕ) : ℕ → (J → ℚ) → (J → ℚ) × ℕ
  | 0, x => (x, 0)
  | t+1, x =>
    let scan := scanCost (Fintype.card J) R.length
    match select R L x with
    | none => (x, scan)
    | some r =>
      let next := search R L K t (step K r x)
      (next.1, scan + (stepCost (Fintype.card J) + next.2))

theorem search_spec (R : List (Facet J)) (L K t : ℕ) (x : J → ℚ) :
    search R L K t x = (run R L K t x, charge R L K t x) := by
  induction t generalizing x with
  | zero => rfl
  | succ t ih =>
    rw [search, run, charge]
    cases select R L x <;> simp only [Nat.add_zero, ih]

variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [DecidableEq V]
  {n m N : ℕ}

/-- Form the matrix, search, repair, separate and update. The schedule
pads skipped calls by doing the same scans. -/
def advance (n m : ℕ) (vs : List V) (js : List I) (A : I → Finset V)
    (v t : I → ℚ) (k : ℚ) (z : Project.State V I) : Project.State V I × ℕ :=
  let req := Project.request v k z.a z.b
  let R := Norm.facets vs js A v t req.2
  let K := Norm.K V t
  let point := search R (Norm.precision V) K (limit (Norm.X V t) K) (fun _ => 0)
  let cut := OracleCost.measured (testWidth n m) vs js A v t req.1 req.2 k
    (Norm.deltaOut point.1) (Norm.yOut A point.1)
  let next := Project.step A v k (fun _ _ => cut.answer) z
  (next, Norm.matrixCost vs js A v t req.2 + point.2 + cut.ops + Project.updateOps n m)

def loop (n m : ℕ) (vs : List V) (js : List I) (A : I → Finset V)
    (v t : I → ℚ) (k : ℚ) : ℕ → Project.State V I × ℕ
  | 0 => (⟨fun _ => 0, fun _ => 0, []⟩, 0)
  | i+1 =>
    let prior := loop n m vs js A v t k i
    let next := advance n m vs js A v t k prior.1
    (next.1, prior.2 + next.2)

variable {vs : List V} {js : List I} {A : I → Finset V} {y : I → ℕ}

private theorem advance_spec (v t : I → ℚ) (k : ℚ) (i : ℕ)
    (eq : let sep := Norm.oracle vs js A v t k
          let s := Project.run A v k sep i
          let r := Project.request v k s.a s.b
          (stage n m vs js A v t k i).answer = sep r.1 r.2) :
    let sep := Norm.oracle vs js A v t k
    advance n m vs js A v t k (Project.run A v k sep i) =
      (Project.run A v k sep (i+1), (stage n m vs js A v t k i).ops) := by
  dsimp only [advance]
  rw [search_spec]
  let sep := Norm.oracle vs js A v t k
  let s := Project.run A v k sep i
  let u := stage n m vs js A v t k i
  change (Project.step A v k (fun _ _ => u.answer) s, u.ops) =
    (Project.step A v k sep s, u.ops)
  have hr : Project.respond A v k (fun _ _ => u.answer) s.a s.b =
      Project.respond A v k sep s.a s.b := by
    rw [Project.respond_eq, Project.respond_eq]
    change u.answer = sep (Project.request v k s.a s.b).1 (Project.request v k s.a s.b).2 at eq
    split <;> simp only [eq]
  simp only [Project.step, hr]

theorem loop_spec (ok : BlockOK n m vs js A y N) (i : ℕ)
    (hi : i ≤ Project.calls (Fintype.card I) (Learner.factor V)) :
    let v := Learner.rationals y
    let t := fun j => roundedScale N (y j)
    let k := Learner.factor V
    let sep := Norm.oracle vs js A v t k
    loop n m vs js A v t k i =
      (Project.run A v k sep i, ∑ j ∈ range i, (stage n m vs js A v t k j).ops) := by
  dsimp only
  induction i with
  | zero => simp [loop, Project.run]
  | succ i ih =>
    have h := (ok.2 i hi).2.2.2.2.2.2.1
    rw [loop, ih (by omega), sum_range_succ]
    dsimp only
    rw [advance_spec _ _ _ _ h]

def blockRun (n m : ℕ) (vs : List V) (js : List I) (A : I → Finset V)
    (y : I → ℕ) (N : ℕ) : List (Finset V × ℚ) × ℕ :=
  let k := Learner.factor V
  let T := Project.calls (Fintype.card I) k
  let res := loop n m vs js A (Learner.rationals y) (fun j => roundedScale N (y j)) k T
  (res.1.atoms.map fun e => (e.1, Project.scale T * e.2), res.2)

theorem blockRun_spec (ok : BlockOK n m vs js A y N) :
    blockRun n m vs js A y N = (solveBlock vs js A y N, blockTime n m vs js A y N) := by
  dsimp only [blockRun]
  rw [loop_spec ok _ le_rfl]
  rfl

end CubeRoot.Run

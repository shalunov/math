import Solution.MatrixCost
import Solution.OracleCost
import Solution.UpdateCost
import Solution.OuterCost
import Solution.Front

/-! ## Composition of the two loops
Each iteration pays for forming the request and updating the state, creating
the dense halfspaces, running the bounded projection, repairing its output
and evaluating the separation tests. Even a skipped request pays this charge.
The sums below are over prefixes of a single execution. State vectors and
fixed tables are stored by index, with earlier rows shared. -/
open Finset
namespace Cube.Fit.Bounded
open Learner Cube.Fit.Norm
variable {I V : Type} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]
  {n m N : ℕ} {v t p q : I → ℚ} {k : ℚ}

def testWidth (n m : ℕ) := queryMax n m + solverWidth (queryMax n m) n m
def stageMax (n m : ℕ) :=
  matrixMax n m + solverTokens n m + OracleCost.arithmeticBound n m + Project.updateOps n m

/-- One call on the actual state at time i. -/
def stage (n m : ℕ) (vs : List V) (js : List I) (A : I → Finset V)
    (v t : I → ℚ) (k : ℚ) (i : ℕ) : Coin.Output V :=
  let z := Project.run A v k (oracle vs js A v t k) i
  let r := Project.request v k z.a z.b
  let x := compute vs js A v t r.2
  let cut := OracleCost.measured (testWidth n m) vs js A v t r.1 r.2 k (deltaOut x) (yOut A x)
  let rows := facets vs js A v t r.2
  let core := Descent.Bits.charge rows (precision V) (K V t)
    (Descent.limit (X V t) (K V t)) (fun _ => 0)
  ⟨cut.answer, matrixCost vs js A v t r.2 + core + cut.ops + Project.updateOps n m, cut.peak⟩

theorem stage_spec (vs : List V) (js : List I) (A : I → Finset V) (y : I → ℕ)
    (hn : Fintype.card V ≤ n) (hm : Fintype.card I ≤ m)
    (hvs : vs.length ≤ n) (hjs : js.length ≤ m)
    (hN : N ≤ 10 + m*(11+m)) (hp : ∀ i, 0 < y i) (hy : ∀ i, y i ≤ 2^N)
    (i : ℕ) (hi : i ≤ Project.calls (Fintype.card I) (factor V)) :
    let v := rationals y
    let t := fun j => roundedScale N (y j)
    let k := factor V
    let z := Project.run A v k (oracle vs js A v t k) i
    let r := Project.request v k z.a z.b
    let u := stage n m vs js A v t k i
    u.answer = oracle vs js A v t k r.1 r.2 ∧ u.ops ≤ stageMax n m ∧
      u.peak ≤ OracleCost.widthBound (testWidth n m) n m := by
  let v := rationals y
  let t := fun j => roundedScale N (y j)
  let k := factor V
  let z := Project.run A v k (oracle vs js A v t k) i
  let r := Project.request v k z.a z.b
  obtain ⟨hk,h⟩ := block_query_bounds vs js A y hn hm hN hp hy i hi
  have hv : ∀ j, Coin.Small (queryMax n m) (v j) := fun j => (h j).2.2.1
  have ht : ∀ j, Coin.Small (queryMax n m) (t j) := fun j => (h j).2.2.2
  have hq : ∀ j, Coin.Small (queryMax n m) (r.2 j) := fun j => (h j).2.1
  have a := solver_cost (A:=A) hn hm hvs hjs hv ht hq
  obtain ⟨hd,hw⟩ := solver_outputs (A:=A) (vs:=vs) (js:=js) hn hm hv ht hq
  have lo : queryMax n m ≤ testWidth n m := Nat.le_add_right .. 
  have up : solverWidth (queryMax n m) n m ≤ testWidth n m := Nat.le_add_left ..
  have cut := OracleCost.separate_cost (b:=testWidth n m) vs js A hn hm hvs hjs
    (fun j => (hv j).mono lo) (fun j => (ht j).mono lo) (fun j => (h j).1.mono lo)
    (fun j => (hq j).mono lo) (hk.mono lo) (fun j i => (hd (t j) i).mono up)
    (fun j i => (hw j i).mono up)
  exact ⟨cut.1,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
    (matrix_le vs js A v t r.2 hn hm hvs hjs) a.1) cut.2.1) le_rfl,cut.2.2.1⟩

def blockTime (n m : ℕ) (vs : List V) (js : List I) (A : I → Finset V) (y : I → ℕ)
    (N : ℕ) :=
  ∑ i ∈ range (Project.calls (Fintype.card I) (factor V)),
    (stage n m vs js A (rationals y) (fun j => roundedScale N (y j)) (factor V) i).ops

theorem block_time_le (vs : List V) (js : List I) (A : I → Finset V) (y : I → ℕ)
    (hn : Fintype.card V ≤ n) (hm : Fintype.card I ≤ m)
    (hvs : vs.length ≤ n) (hjs : js.length ≤ m)
    (hN : N ≤ 10 + m*(11+m)) (hp : ∀ i, 0 < y i) (hy : ∀ i, y i ≤ 2^N) :
    blockTime n m vs js A y N ≤ callsMax n m * stageMax n m := by
  unfold blockTime
  apply le_trans (b:=∑ _i ∈ range (Project.calls (Fintype.card I) (factor V)), stageMax n m)
  · exact sum_le_sum fun i hi =>
      (stage_spec vs js A y hn hm hvs hjs hN hp hy i (mem_range.mp hi).le).2.1
  rw [sum_const,smul_eq_mul,card_range]
  exact Nat.mul_le_mul_right _ (calls_max V I hn hm)

def timeMax (n m : ℕ) := prepMax n m + m*(callsMax n m * stageMax n m) + m*callsMax n m

noncomputable def work (vs : List V) (s : Sample V m) : ℕ :=
  let A := fun j => (s j).1
  let v := fun j => (s j).2
  let N := Round.count v
  let L := Round.key v (List.finRange m) N
  let y := Round.code v (List.finRange m) N
  prep s + (∑ z ∈ keys v L, blockTime (Fintype.card V) m vs (ordered ↥(block v L z))
    (dataRows A v L z) (fun i => y i.val) (Round.bits N)) + (sparse vs s).length

theorem work_le {vs : List V} (hvs : vs.length ≤ Fintype.card V) (s : Sample V m) :
    work vs s ≤ timeMax (Fintype.card V) m := by
  let n := Fintype.card V
  let A := fun i => (s i).1
  let v := fun i => (s i).2
  let r := List.finRange m
  let N := Round.count v
  let L := Round.key v r N
  let y := Round.code v r N
  have hN : N ≤ m := (card_le_univ _).trans (Fintype.card_fin m).le
  have sz : (keys v L).card ≤ m :=
    card_image_le.trans ((card_le_univ _).trans (Fintype.card_fin m).le)
  have g : Groups v L y N := make_groups v r List.mem_finRange _ le_rfl
  have h (z : ℝ) : blockTime n m vs (ordered ↥(block v L z)) (dataRows A v L z)
        (fun i => y i.val) (Round.bits N) ≤ callsMax n m * stageMax n m := by
    have hm : Fintype.card ↥(block v L z) ≤ m := by
      rw [Fintype.card_coe]
      exact (card_le_univ _).trans (Fintype.card_fin m).le
    have hl : (ordered ↥(block v L z)).length ≤ m := by
      rw [ordered,length_sort,card_univ]
      exact hm
    apply block_time_le _ _ _ _ le_rfl hm hvs hl (input_bits hN le_rfl)
    · intro i
      have p := g.data_pos i
      unfold dataLabels at p
      exact_mod_cast (show (0:ℝ) < y i.val by linarith)
    · intro i
      exact (Round.ceiling_spec v r (show Round.count v ≤ N from le_rfl)
        i.val (mem_block.mp i.property).1).2.2
  have ho : (sparse vs s).length ≤ m * callsMax n m :=
    (sparse_length vs s).trans (Nat.mul_le_mul_left m (by simpa using calls_max V (Fin m) le_rfl (Fintype.card_fin m).le))
  refine Nat.add_le_add (Nat.add_le_add (prep_le s) ?_) ho
  refine (sum_le_sum (s:=keys v L) (fun z _ => h z)).trans ?_
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ sz
end Cube.Fit.Bounded

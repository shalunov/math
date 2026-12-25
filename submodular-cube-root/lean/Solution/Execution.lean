import Solution.TrainCost

/-! ## Register certificates along the actual sequence of requests -/
open Finset
namespace Cube.Fit.Bounded
open Learner Cube.Fit.Norm
variable {I V : Type} [DecidableEq V] [Fintype V] [Fintype I] [DecidableEq I]
  {n m N : ℕ}

/-- Rational register and dense scan schedule for the normalized program. -/
def InnerOK (n m : ℕ) (vs : List V) (js : List I) (A : I → Finset V) (v t q : I → ℚ) : Prop :=
  let b := queryMax n m
  let R := facets vs js A v t q
  let x := compute vs js A v t q
  let N := Descent.limit (X V t) (K V t)
  Descent.Bits.Input (W b (Fintype.card V) (Fintype.card I)) R ∧
  (∃ w ≤ solverWidth b n m, Descent.Bits.SafeRun w R (precision V) (K V t) N (fun _ => 0)) ∧
  (∀ s i, Coin.Small (solverWidth b n m) (deltaOut x s i)) ∧
  (∀ j i, Coin.Small (solverWidth b n m) (yOut A x j i))

/-- The schedule even accounts for the call when the update skips it.
The next state and rescaled output use the unpadded horizon T. -/
def BlockOK (n m : ℕ) (vs : List V) (js : List I) (A : I → Finset V)
    (y : I → ℕ) (N : ℕ) : Prop :=
  let v := rationals y
  let t := fun j => roundedScale N (y j)
  let k := factor V
  let sep := oracle vs js A v t k
  let T := Project.calls (Fintype.card I) k
  T ≤ callsMax n m ∧
  ∀ i < T,
    let s := Project.run A v k sep i
    let ran := Project.measuredUpdate T A v k sep s
    let r := Project.request v k s.a s.b
    let u := stage n m vs js A v t k i
    ran.next = Project.run A v k sep (i+1) ∧ ran.localOps ≤ Project.updateOps n m ∧
    ran.queries ≤ 1 ∧
    (∃ w ≤ Project.stepWidth (dataMax n m) m (callsMax n m),
      Project.StepRegisters A v k sep s T w ∧ Coin.Small w ran.emit.2) ∧
    (∀ j, Coin.Small (queryMax n m) (r.1 j) ∧ Coin.Small (queryMax n m) (r.2 j)) ∧
    InnerOK n m vs js A v t r.2 ∧
    u.answer = sep r.1 r.2 ∧ u.ops ≤ stageMax n m ∧
    u.peak ≤ OracleCost.widthBound (testWidth n m) n m

theorem block_ok (vs : List V) (js : List I) (A : I → Finset V) (y : I → ℕ)
    (hn : Fintype.card V ≤ n) (hm : Fintype.card I ≤ m)
    (hvs : vs.length ≤ n) (hjs : js.length ≤ m)
    (hN : N ≤ 10 + m*(11+m)) (hp : ∀ i, 0 < y i) (hy : ∀ i, y i ≤ 2^N) :
    BlockOK n m vs js A y N := by
  let v := rationals y
  let t := fun j => roundedScale N (y j)
  let k := factor V
  let sep := oracle vs js A v t k
  let T := Project.calls (Fintype.card I) k
  have hT : T ≤ callsMax n m := calls_max V I hn hm
  refine ⟨hT,?_⟩
  intro i hi
  let s := Project.run A v k sep i
  let r := Project.request v k s.a s.b
  have hc := Project.round_charge (label_width (n:=n) y hN hy) (factor_bits (m:=m) V hn)
    hn hm hi.le A sep
  obtain ⟨_,h⟩ := block_query_bounds vs js A y hn hm hN hp hy i hi.le
  have hv : ∀ j, Coin.Small (queryMax n m) (v j) := fun j => (h j).2.2.1
  have ht : ∀ j, Coin.Small (queryMax n m) (t j) := fun j => (h j).2.2.2
  have hq : ∀ j, Coin.Small (queryMax n m) (r.2 j) := fun j => (h j).2.1
  have a := solver_cost (A:=A) hn hm hvs hjs hv ht hq
  have out := solver_outputs (A:=A) (vs:=vs) (js:=js) hn hm hv ht hq
  exact ⟨hc.1,hc.2.2.2.2.1,hc.2.2.2.1,⟨_,Project.stepWidth_mono le_rfl le_rfl hT,
    hc.2.1,hc.2.2.1⟩,fun j => ⟨(h j).1,hq j⟩,
    ⟨facets_bits hv ht hq,⟨_,a.2.1,a.2.2.2⟩,out⟩,stage_spec vs js A y hn hm hvs hjs hN hp hy i hi.le⟩

noncomputable def AllBlocks (vs : List V) (s : Sample V m) : Prop :=
  let A := fun j => (s j).1
  let v := fun j => (s j).2
  let N := Round.count v
  let L := Round.key v (List.finRange m) N
  let y := Round.code v (List.finRange m) N
  ∀ z ∈ keys v L, BlockOK (Fintype.card V) m vs (ordered ↥(block v L z))
    (dataRows A v L z) (fun i => y i.val) (Round.bits N)

theorem all_blocks {vs : List V} (hvs : vs.length ≤ Fintype.card V) (s : Sample V m) :
    AllBlocks vs s := by
  let v := fun i => (s i).2
  let r := List.finRange m
  let N := Round.count v
  let L := Round.key v r N
  let y := Round.code v r N
  have hN : N ≤ m := (card_le_univ _).trans (Fintype.card_fin m).le
  have g : Groups v L y N := make_groups v r List.mem_finRange _ le_rfl
  intro z _
  have hm : Fintype.card ↥(block v L z) ≤ m := by
    rw [Fintype.card_coe]
    exact (card_le_univ _).trans (Fintype.card_fin m).le
  have hl : (ordered ↥(block v L z)).length ≤ m := by
    rw [ordered,length_sort,card_univ]
    exact hm
  apply block_ok _ _ _ _ le_rfl hm hvs hl (input_bits hN le_rfl)
  · intro i
    have p := g.data_pos i
    unfold dataLabels at p
    exact_mod_cast (show (0:ℝ) < y i.val by linarith)
  · intro i
    exact (Round.ceiling_spec v r (show Round.count v ≤ N from le_rfl)
      i.val (mem_block.mp i.property).1).2.2

/-- The real RAM counts real arithmetic and order tests, together with
the scalar data and control operations of the indexed schedules. -/
theorem exact_real_time {vs : List V} (nv : vs.Nodup) (s : Sample V m) :
    AllBlocks vs s ∧ work vs s ≤ timeMax (Fintype.card V) m ∧
    (sparse vs s).length ≤ m * callsMax (Fintype.card V) m := by
  have hvs : vs.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup nv]
    exact card_le_univ _
  exact ⟨all_blocks hvs s,work_le hvs s,(sparse_length vs s).trans (Nat.mul_le_mul_left m
    (by simpa using calls_max V (Fin m) le_rfl (Fintype.card_fin m).le))⟩

end Cube.Fit.Bounded

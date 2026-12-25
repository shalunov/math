import PowerDefs
import Mathlib.Data.Nat.Pairing

/-! §2.4.2, L1010–1016. Fix the good-cylinder tests and their closed sets on
one copy. All tests refer to the actual relative topology on a closed set. -/
namespace InvariantsUniversality.ThirdOrbit
open Set Filter Topology TopologicalSpace InvariantsUniversality.ThirdPower
open scoped Classical
universe u v

/-- A single real records every good-cylinder test and every basic-open hit.
Choosing the first successful cylinder after fixing the real still leaves one
and the same closed set for both inputs. -/
theorem smooth_labels {T : Type u} {Y : Type v} [MeasurableSpace T] [TopologicalSpace Y]
    [PolishSpace Y] {P : T → T → Prop} {H : Y → Y → Prop}
    (h : Equivalence H) (d : Perp P (@Eq (ℕ → Bool))) (f : T → Y) (C : ℕ → T → Set Y)
    (cl : ∀ n x, IsClosed (C n x)) (ne : ∀ n x, (C n x).Nonempty)
    (hit : ∀ n (U : Set Y), IsOpen U → MeasurableSet {x | (C n x ∩ U).Nonempty})
    (inv : ∀ n x y, P x y → C n x = C n y)
    (same : ∀ x y, P x y → H (f x) (f y))
    (mb : ∀ n, MeasurableSet {x | ∀ᶠ z : ↥(C n x) in residual _, H z.val (f x)})
    (cov : ∀ x, ∃ n, ∀ᶠ z : ↥(C n x) in residual _, H z.val (f x)) :
    ∃ r : T → T, Measurable r ∧ Red P P r ∧ ∀ x y, H (f (r x)) (f (r y)) := by
  obtain ⟨U, basis⟩ := exists_seq_basis Y
  let good (D : Set Y) (b : Y) := ∀ᶠ z : D in residual _, H z.val b
  let test : ℕ → ℕ → Set T
    | n, 0 => {x | good (C n x) (f x)}
    | n, j+1 => {x | (C n x ∩ U j).Nonempty}
  have mt (n j : ℕ) : MeasurableSet (test n j) := by
    cases j with
    | zero => exact mb n
    | succ j => exact hit n (U j) (basis.isOpen (mem_range_self j))
  have it (n j : ℕ) (x y : T) (p : P x y) : x ∈ test n j ↔ y ∈ test n j := by
    cases j with
    | zero =>
      change good (C n x) (f x) ↔ good (C n y) (f y)
      rw [inv n x y p]
      exact ⟨fun hx => hx.mono fun _ hz => h.trans hz (same x y p),
        fun hy => hy.mono fun _ hz => h.trans hz (h.symm (same x y p))⟩
    | succ j =>
      change (C n x ∩ U j).Nonempty ↔ (C n y ∩ U j).Nonempty
      rw [inv n x y p]
  let code (x : T) (i : ℕ) : Bool :=
    if x ∈ test (Nat.unpair i).1 (Nat.unpair i).2 then true else false
  have mc : Measurable code := Measurable.of_eval fun i =>
    Measurable.ite (p := fun x => x ∈ test (Nat.unpair i).1 (Nat.unpair i).2)
      (mt _ _) measurable_const measurable_const
  have hc : Hom P Eq code := by
    intro x y p
    funext i
    simp only [code, it _ _ x y p]
  obtain ⟨r, mr, rr, fixed⟩ := d _ mc hc
  refine ⟨r, mr, rr, ?_⟩
  intro x y
  have agree (n j : ℕ) : r x ∈ test n j ↔ r y ∈ test n j := by
    simpa [code] using congrFun (fixed x y) (Nat.pair n j)
  let n := Nat.find (cov (r x))
  have gx : good (C n (r x)) (f (r x)) := Nat.find_spec (cov (r x))
  have gy : good (C n (r y)) (f (r y)) := (agree n 0).mp gx
  have hits (j : ℕ) : (U j ∩ C n (r x)).Nonempty ↔ (U j ∩ C n (r y)).Nonempty := by
    rw [inter_comm (U j), inter_comm (U j)]
    exact agree n (j+1)
  have eqC : C n (r x) = C n (r y) := by
    rw [← (cl n (r x)).closure_eq, ← (cl n (r y)).closure_eq]
    ext z
    simp only [basis.mem_closure_iff, forall_mem_range, hits]
  rw [← eqC] at gy
  let : PolishSpace ↥(C n (r x)) := (cl n (r x)).polishSpace
  let : Nonempty ↥(C n (r x)) := (ne n (r x)).to_subtype
  obtain ⟨z, hz, hz'⟩ := (dense_of_mem_residual (inter_mem gx gy)).nonempty
  exact h.trans (h.symm hz) hz'

end InvariantsUniversality.ThirdOrbit

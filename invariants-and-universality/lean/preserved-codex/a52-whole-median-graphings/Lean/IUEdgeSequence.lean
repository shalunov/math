import IUReadRows

/-!
The sequence-of-rows version in the paragraph before Theorem A.5.2.
There is a single threshold index for every prescribed edge error.
-/
noncomputable section
open scoped Classical
open SimpleGraph GH Finset MedianCore
namespace IUMedian
universe u
variable {X : Type u} {G : SimpleGraph X}
open Weiss MeasureTheory
open scoped ENat
variable [MeasurableSpace X]

def EdgeSequence (G : SimpleGraph X) : Prop :=
  ∃ p : ℕ → X → X → ℝ,
    (∀ n, Measurable (fun z : X × X => p n z.1 z.2)) ∧
    (∀ n x z, 0 ≤ p n x z) ∧
    (∀ n x z, ¬ G.Reachable x z → p n x z = 0) ∧
    (∀ n x, HasSum (p n x) 1) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, ∀ x y, G.Adj x y → l1 (p n x) (p n y) ≤ ε)

omit [MeasurableSpace X] in
theorem l1_tri {p q r : X → ℝ} (a : HasSum p 1) (b : HasSum q 1) (c : HasSum r 1) :
    l1 p r ≤ l1 p q + l1 q r := by
  have i := (a.summable.sub b.summable).abs
  have j := (b.summable.sub c.summable).abs
  have k := (a.summable.sub c.summable).abs
  exact (k.tsum_le_tsum (fun z => abs_sub_le _ (q z) _) (i.add j)).trans_eq (i.tsum_add j)

omit [MeasurableSpace X] in
theorem edge_error {p : X → X → ℝ} {ε : ℝ} (he : 0 ≤ ε)
    (m : ∀ x, HasSum (p x) 1) (a : ∀ x y, G.Adj x y → l1 (p x) (p y) ≤ ε)
    (r : ℕ) {x y : X} (t : Near G r x y) : l1 (p x) (p y) ≤ r * ε := by
  induction r generalizing x with
  | zero =>
    obtain rfl := near_zero.mp t
    simp [l1]
  | succ n ih =>
    rcases near_succ.mp t with e|⟨z,e,h⟩
    · subst y
      simp only [l1,sub_self,abs_zero,tsum_zero]
      positivity
    · have h' := (l1_tri (m x) (m z) (m y)).trans (add_le_add (a _ _ e) (ih h))
      exact h'.trans_eq (by push_cast; ring)

theorem sequence_iff : EdgeSequence G ↔ UAmenable G := by
  constructor
  · rintro ⟨p,m,pos,off,prob,t⟩ r ε he
    let e := ε / (r+1 : ℝ)
    have hp : 0 < e := by unfold e; positivity
    obtain ⟨N,h⟩ := t e hp
    refine ⟨p N,m N,pos N,off N,prob N,?_⟩
    intro x y near
    have eq : (r+1 : ℝ)*e = ε := mul_div_cancel₀ _ (by positivity)
    exact (edge_error hp.le (prob N) (h N le_rfl) r near).trans (by linarith)
  · intro h
    choose p hp using fun n : ℕ => h 1 (1/(n+1 : ℝ)) (by positivity)
    refine ⟨p,fun n => (hp n).joint,fun n => (hp n).pos,fun n => (hp n).supported,
      fun n => (hp n).prob,?_⟩
    intro ε he
    obtain ⟨N,hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N,?_⟩
    intro n hn x y a
    have t : Near G 1 x y := by simp [Near,edist_eq_one_iff_adj.mpr a]
    apply ((hp n).close x y t).trans
    rw [div_le_iff₀ (by positivity)]
    have lt := (div_lt_iff₀ he).mp (hN.trans_le (Nat.cast_le.mpr hn))
    linarith

end IUMedian

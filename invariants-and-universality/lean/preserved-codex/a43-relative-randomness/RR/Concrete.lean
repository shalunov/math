import RR.Variance
open MeasureTheory Set
open scoped Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open RR.Generators RR.Transport RR.Enum RR.Prune
namespace RR.Slice
noncomputable section

def Bank (a : Cube.Point) (f : Tape → Tape) (n : ℕ) :=
  ∃ (B : Set Tape) (F : Letter n → Record → Record) (W : Record → Record),
    MeasurableSet B ∧ fairHaar.real B ≤ 1/256 ∧
    (∀ v, v ∉ B → 8 * count (fun s : Letter n => action false s v ∈ B) < Fintype.card (Letter n)) ∧
    (∀ s, Operator (F s)) ∧
    (∀ s v, v ∉ B → F s (record a f v) = record a f (action false s v)) ∧
    Listed W ∧ ∀ (g : List (Letter n)) v, v ∉ B → walk (action false) g v ∉ B → ∀ k,
      Nat.pair (Words.code g) k ∈ W (record a f v) ↔
        k ∈ record a f (walk (action false) g v)

theorem bank_aux (a : Cube.Point) {f : Tape → Tape} (hf : Measurable f) (hi : Invariant f)
    (n m : ℕ) (d : n*2 = 2^18) (e : m*2 = 2^36) : Bank a f n := by
  let T := make n m d e
  have u : 0 < Fintype.card (Letter n) := by rw [T.d]; norm_num
  have v : 0 < Fintype.card (Letter m) := by rw [T.e]; norm_num
  exact common a hf hi T (Fourier.variance false u) (Fourier.variance true v)

theorem concrete_bank (a : Cube.Point) {f : Tape → Tape} (hf : Measurable f) (hi : Invariant f) :
    Bank a f (2^17) := bank_aux a hf hi (2^17) (2^35) (by norm_num) (by norm_num)

theorem node_correct {n m : ℕ} (d : Fintype.card (Letter n) = 8*m)
    {B : Set Tape} {H : Tape → Record} {F : Letter n → Record → Record}
    (read : ∀ s v, v ∉ B → F s (H v) = H (action false s v))
    {v : Tape} (small : 8 * count (fun s : Letter n => action false s v ∈ B) <
      Fintype.card (Letter n))
    {L : Letter n → Record} (exactOn : ∀ s, action false s v ∉ B → L s = H (action false s v))
    {j : ℕ} (hj : j < m) :
    threshold m j (fun s => F (inv s) (L s)) = H v := by
  apply threshold_exact m j hj d (bad:=fun s => action false s v ∈ B) (by omega)
  intro s u
  rw [exactOn s u,read _ _ u,action_inv]
end
end RR.Slice

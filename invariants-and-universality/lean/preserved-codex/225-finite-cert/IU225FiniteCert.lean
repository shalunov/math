import IU225PackedProgram

open IU16410 IU823FO Classical
open IU823FO.Machine IU225.PackedProgram
noncomputable section
namespace IU225.FiniteCert
universe u
variable {M : Model.{u}}
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 4700

/-- One internal numeral stores a finite partial table. Address (j,i)
has value cp (S answer) recursionTrace; tag zero means no certificate. -/
def cell (w j i : N M) :=
  if cp j i < lo w then look w (cp j i) else 0
def Ready (w j i : N M) := lo (cell w j i) ≠ 0
def value (w j i : N M) := pred (lo (cell w j i))
def Known (w j i y : N M) := lo (cell w j i) = S y

theorem known_ready {w j i y : N M} (h : Known w j i y) : Ready w j i := by
  unfold Ready
  rw [h]
  exact sn _
theorem known_value_eq {w j i y : N M} (h : Known w j i y) : value w j i = y := by
  unfold value
  rw [h,pred_s]
theorem known_value {w j i : N M} (h : Ready w j i) : Known w j i (value w j i) := by
  obtain ⟨a,e⟩ := (casesN (lo (cell w j i))).resolve_left h
  unfold Known value
  rw [e,pred_s]

/-- There is no oracle-dependent search bound in the input. Least search
checks every smaller numerical candidate; recursion verifies an explicit
internal finite word of all successive recursion states. -/
def Rule (o : Fn M) (r w k i y u : N M) : Prop :=
  let a := hi r
  let j := lo a
  let l := hi a
  (lo r = 0 ∧ a = 0 ∧ y = o i) ∨
  (lo r = 1 ∧ a = 0 ∧ y = i) ∨
  (lo r = S 1 ∧ a = y) ∨
  (lo r = S (S 1) ∧ a < k ∧ Ready w a i ∧ y = S (value w a i)) ∨
  (lo r = S (S (S 1)) ∧ a < k ∧ Ready w a i ∧ y = lo (value w a i)) ∨
  (lo r = S (S (S (S 1))) ∧ a < k ∧ Ready w a i ∧ y = hi (value w a i)) ∨
  (lo r = S (S (S (S (S 1)))) ∧ a < k ∧
    Known w a (cp i y) 0 ∧
    ∀ b, b < y → Ready w a (cp i b) ∧ value w a (cp i b) ≠ 0) ∨
  (lo r = S (S (S (S (S (S 1))))) ∧ j < k ∧ l < k ∧
    Ready w l i ∧ Known w j (value w l i) y) ∨
  (lo r = S (S (S (S (S (S (S 1)))))) ∧ j < k ∧ l < k ∧
    Ready w j i ∧ Ready w l i ∧ y = cp (value w j i) (value w l i)) ∨
  (lo r = S (S (S (S (S (S (S (S 1))))))) ∧ j < k ∧ l < k ∧
    hi i < lo u ∧ Known w j (lo i) (look u 0) ∧ y = look u (hi i) ∧
    ∀ b, b < hi i →
      Known w l (cp (lo i) (cp b (look u b))) (look u (S b))) ∨
  (lo r = S (S (S (S (S (S (S (S (S 1)))))))) ∧
    j < k ∧ lo l < k ∧ hi l < k ∧ Ready w j i ∧ Ready w (lo l) i ∧ Ready w (hi l) i ∧
    y = if value w j i = 0 then value w (lo l) i else value w (hi l) i)

def Valid (o : Fn M) (c w : N M) :=
  ∀ q, q < lo w → lo (look w q) ≠ 0 →
    lo q < lengthOf c ∧ Rule o (instruction c (lo q)) w (lo q) (hi q)
      (pred (lo (look w q))) (hi (look w q))

def Checks (o : Fn M) (c i y w : N M) :=
  outputOf c < lengthOf c ∧ Known w (outputOf c) i y ∧ Valid o c w

variable {o : Fn M}

theorem compute_cell {w j i : Fn M} (hw : Computes o w) (hj : Computes o j)
    (hᵢ : Computes o i) : Computes o (fun x => cell (w x) (j x) (i x)) :=
  (hj.pair hᵢ).iflt hw.left (hw.look (hj.pair hᵢ)) (Computes.kon _)

theorem compute_value {w j i : Fn M} (hw : Computes o w) (hj : Computes o j)
    (hᵢ : Computes o i) : Computes o (fun x => value (w x) (j x) (i x)) :=
  (compute_cell hw hj hᵢ).left.prev

theorem tests_ready {w j i : Fn M} (hw : Computes o w) (hj : Computes o j)
    (hᵢ : Computes o i) : Tests o (fun x => Ready (w x) (j x) (i x)) :=
  (Tests.zero (compute_cell hw hj hᵢ).left).not

theorem tests_known {w j i y : Fn M} (hw : Computes o w) (hj : Computes o j)
    (hᵢ : Computes o i) (hy : Computes o y) :
    Tests o (fun x => Known (w x) (j x) (i x) (y x)) :=
  Tests.eq (compute_cell hw hj hᵢ).left hy.succ

private theorem over_left {f : Fn M} (hf : Computes o f) : Computes o (fun x => f (lo x)) :=
  hf.ap Computes.ident.left

theorem tests_false : Tests o (fun _ => False) := (Computes.kon 1).cong (fun _ => by simp)

macro "cs" : tactic => `(tactic| repeat' first
  | assumption | with_reducible apply tests_false
  | with_reducible apply Tests.and | with_reducible apply Tests.or
  | with_reducible apply Tests.imp | with_reducible apply Tests.not
  | with_reducible apply Tests.lt | with_reducible apply Tests.eq
  | with_reducible apply Tests.allBelow | with_reducible apply tests_ready
  | with_reducible apply tests_known | with_reducible apply compute_value
  | with_reducible apply computes_instruction
  | with_reducible apply Computes.look | with_reducible apply Computes.ifz
  | with_reducible apply Computes.kon | with_reducible apply Computes.pair
  | with_reducible apply Computes.succ | with_reducible apply Computes.prev
  | with_reducible apply over_left
  | with_reducible apply Computes.left | with_reducible apply Computes.right
  | with_reducible apply Computes.ident)

theorem tests_rule (ho : Inside o) {r w k i y u : Fn M}
    (hr : Computes o r) (hw : Computes o w) (hk : Computes o k)
    (hᵢ : Computes o i) (hy : Computes o y) (hu : Computes o u) :
    Tests o (fun x => Rule o (r x) (w x) (k x) (i x) (y x) (u x)) := by
  have oracle_computes : Computes o (fun x => o (i x)) := (Computes.self ho).ap hᵢ
  unfold Rule
  cs

theorem tests_valid (ho : Inside o) {c w : Fn M} (hc : Computes o c) (hw : Computes o w) :
    Tests o (fun x => Valid o (c x) (w x)) := by
  unfold Valid
  apply Tests.allBelow
  · apply Tests.imp
    · cs
    · apply Tests.and
      · unfold lengthOf; cs
      · apply tests_rule ho <;> cs
  · cs

/-- A fixed certificate can be checked by the original internal
Turing-computability calculus, uniformly in the entire numeric input. -/
theorem tests_checks (ho : Inside o) {c i y w : Fn M}
    (hc : Computes o c) (hᵢ : Computes o i) (hy : Computes o y) (hw : Computes o w) :
    Tests o (fun x => Checks o (c x) (i x) (y x) (w x)) := by
  unfold Checks outputOf lengthOf
  apply Tests.and
  · cs
  apply Tests.and
  · cs
  · exact tests_valid ho hc hw

end IU225.FiniteCert

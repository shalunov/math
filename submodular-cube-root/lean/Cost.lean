import BinaryIO
import RunSample

/-! Uniform training and prediction bounds, including the sample and output
encodings. The schedule is the indexed arithmetic model of Solution.Machine.
Each bit-mode instruction is charged at the padded signed-integer price,
including the bounded Euclidean reduction for rational arithmetic. -/
namespace CubeRoot.Run
open Cube.Fit Cube.Fit.Bounded

theorem power_bound {f : ℕ → ℕ → ℕ → ℕ} (hf : Poly3 f) :
    ∃ C d : ℕ, ∀ {b n m r : ℕ}, b ≤ r → n ≤ r → m ≤ r → f b n m ≤ C * (r+1)^d := by
  induction hf with
  | enc => exact ⟨1,1,fun hb _ _ => by simpa using Nat.le_succ_of_le hb⟩
  | size => exact ⟨1,1,fun _ hn _ => by simpa using Nat.le_succ_of_le hn⟩
  | count => exact ⟨1,1,fun _ _ hm => by simpa using Nat.le_succ_of_le hm⟩
  | lit c => exact ⟨c,0,fun _ _ _ => by simp⟩
  | add _ _ i j =>
    obtain ⟨C, d, u⟩ := i
    obtain ⟨B, e, v⟩ := j
    refine ⟨C+B, max d e, ?_⟩
    intro b n m r hb hn hm
    rw [Nat.add_mul]
    exact Nat.add_le_add ((u hb hn hm).trans (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left d e))))
      ((v hb hn hm).trans (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right d e))))
  | mul _ _ i j =>
    obtain ⟨C, d, u⟩ := i
    obtain ⟨B, e, v⟩ := j
    refine ⟨C*B, d+e, ?_⟩
    intro b n m r hb hn hm
    exact (Nat.mul_le_mul (u hb hn hm) (v hb hn hm)).trans_eq (by rw [pow_add]; ring)
  | pow e _ i =>
    obtain ⟨C,d,u⟩ := i
    refine ⟨C^e,d*e,?_⟩
    intro b n m r hb hn hm
    exact (Nat.pow_le_pow_left (u hb hn hm) e).trans_eq (by rw [mul_pow, pow_mul])

/-- Input and output are dense streams. The I/O schedule reserves a length
pass, a unary or binary scan, a mask or magnitude update and a write,
including loop control. -/
def streams (i o : ℕ) := 16 * (1 + i + o)

def realLimit (b n m : ℕ) :=
  timeMax n m + streams b (m * callsMax n m * (n+1)) + queryMaxOps n m

def bitLimit (b n m : ℕ) :=
  let out := m * callsMax n m * (n + 4 * Rational.outputWidth b n m + 7)
  let w := Rational.registerWidth b n m
  (timeMax n m + streams b out) * Coin.tariff (2*w) + Rational.queryMaxBits b n m

theorem real_poly : Poly3 realLimit :=
  .add (.add polyTime (.mul (.lit 16) (.add (.add (.lit 1) .enc)
    (.mul (.mul .count polyCalls) (.add .size (.lit 1)))))) polyQuery

theorem width_poly : Poly3 Rational.outputWidth :=
  .add (.add .enc Certificate.step.proof) (.lit 1)

theorem bit_poly : Poly3 bitLimit :=
  .add (.mul (.add polyTime (.mul (.lit 16) (.add (.add (.lit 1) .enc)
      (.mul (.mul .count polyCalls)
        (.add (.add .size (.mul (.lit 4) width_poly)) (.lit 7))))))
    (.mul (.lit 64) (.pow 3 (.add (.mul (.lit 2) Certificate.register.proof) (.lit 2)))))
    Rational.polyQueryBits

/-- One uniform word function. The input begins with the dimension. -/
noncomputable def realProgram (xs : Machine.Word) : Machine.Word × ℕ :=
  let s := Machine.readInput Machine.readReal xs
  let run := executeR (List.finRange s.1) s.2.get
  let out := encode exactReal run.1
  (out, run.2 + streams xs.length out.length)

/-- Both the input and returned list of weighted masks are bit strings.
The numerical part is evaluated entirely over rationals and integers. -/
def bitProgram (xs : Bits.Tape) : Bits.Tape × ℕ :=
  let s := Bits.read xs
  let run := executeQ (List.finRange s.1) s.2.get
  let out := Bits.write run.1
  let w := Rational.registerWidth xs.length s.1 s.2.length
  (out, (run.2 + streams xs.length out.length) * Words.cost (2*w))

variable {n : ℕ}

noncomputable def predR (out : Rows ℝ n) (A : X n) : ℝ × ℕ :=
  let r := readList (List.finRange n) A out
  (r.1 / (99 * (Cube.Fit.Learner.factor (Fin n) : ℝ)), r.2+2)

def predQ (b m : ℕ) (out : Rows ℚ n) (A : X n) : ℚ × ℕ :=
  let r := readList (List.finRange n) A out
  (r.1 / (99 * Cube.Fit.Learner.factor (Fin n)),
    (r.2+2) * Words.cost (2 * Rational.registerWidth b n m))


theorem predR_value (out : Rows ℝ n) (A : X n) :
    (predR out A).1 = evalCover exactReal out A / (99 * (k n : ℝ)) := by
  have hk : (Cube.Fit.Learner.factor (Fin n) : ℝ) = k n := by
    rw [Cube.Fit.Learner.factor_cast, Cube.Stat.kappa, Fintype.card_fin]
    rfl
  simp only [predR, (readList_spec List.mem_finRange A out).1, hk, evalCover_real,
    evalAtoms, Cube.hit, mul_ite, mul_one, mul_zero]

theorem predQ_value (b m : ℕ) (out : Rows ℚ n) (A : X n) :
    ((predQ b m out A).1 : ℝ) = evalCover rationalBits out A / (99 * (k n : ℝ)) := by
  have hk : (Cube.Fit.Learner.factor (Fin n) : ℝ) = k n := by
    rw [Cube.Fit.Learner.factor_cast, Cube.Stat.kappa, Fintype.card_fin]
    rfl
  rw [evalCover_rat, ← Rational.amount_eq]
  simp only [predQ, (readList_spec List.mem_finRange A out).1,
    Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, hk, Rational.amount]

theorem real_spec (S : Rows ℝ n) :
    let input := Machine.unary n ++ encode exactReal S
    let run := realProgram input
    let out := fitReal n S
    run.1 = encode exactReal out ∧
    AllBlocks (List.finRange n) S.get ∧
    ∀ A : X n, run.2 + (predR out A).2 ≤ realLimit input.length n S.length := by
  let vs := List.finRange n
  obtain ⟨he,ht⟩ := executeR_spec (List.nodup_finRange n) S.get
  obtain ⟨hblk,_,hl⟩ := exact_real_time (List.nodup_finRange n) S.get
  rw [Fintype.card_fin] at ht hl
  dsimp only [realProgram, fitReal]
  rw [Machine.readRealInput]
  rw [he]
  refine ⟨rfl,hblk,?_⟩
  intro A
  have hq := (query_real (List.nodup_finRange n) List.mem_finRange S.get A).2
  rw [Fintype.card_fin] at hq
  rw [real_encoding_length (sparse vs S.get)]
  exact Nat.add_le_add (Nat.add_le_add ht (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hl) _))) hq

theorem bit_spec (S : Rows ℚ n) :
    let input := Bits.input S
    let b := input.length
    let run := bitProgram input
    let out := fitRat n S
    run.1 = Bits.write out ∧ Rational.Widths b (List.finRange n) S.get ∧
    ∀ A : X n, run.2 + (predQ b S.length out A).2 ≤ bitLimit b n S.length := by
  let b := (Bits.input S).length
  let w := Rational.registerWidth b n S.length
  have hb : Rational.sampleBits S.get ≤ b := by
    rw [show b = _ from Bits.input_length S]
    exact samples_bits_le S
  have hi (j) := (Rational.small_sample S.get j).mono hb
  have hwidth := (Rational.bit_time (List.nodup_finRange n) S.get hi).1
  obtain ⟨he,ht⟩ := executeQ_spec (List.nodup_finRange n) S.get
  have hl := Rational.count_bound (List.finRange n) S.get
  have hout := hwidth.emit
  rw [Fintype.card_fin] at ht hl hout
  have hlen := (output_bits_le _ hout).trans (Nat.mul_le_mul_right _ hl)
  dsimp only [bitProgram, fitRat]
  rw [Bits.read_input]
  rw [he]
  refine ⟨rfl,hwidth,?_⟩
  intro A
  have hq := query_ops (m := S.length) (List.nodup_finRange n) List.mem_finRange A _
    (Rational.count_bound (List.finRange n) S.get)
  rw [Fintype.card_fin] at hq
  rw [Bits.write_length]
  exact Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add ht
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left hlen _))) (Words.cost_le (2*w)))
    (Nat.mul_le_mul hq (Words.cost_le (2*w)))

/-- One polynomial for every dimension, every real sample and every test. -/
theorem real_time :
    ∃ C d : ℕ, ∀ n : ℕ, ∀ S : Rows ℝ n,
      let run := realProgram (Machine.unary n ++ encode exactReal S)
      let out := fitReal n S
      run.1 = encode exactReal out ∧
      AllBlocks (List.finRange n) S.get ∧
      ∀ A, run.2 + (predR out A).2 ≤ C * (n + S.length + 1)^d := by
  obtain ⟨C,d,h⟩ := power_bound real_poly
  refine ⟨C * 2^d,2*d,?_⟩
  intro n S
  obtain ⟨he,hw,ht⟩ := real_spec S
  refine ⟨he,hw,?_⟩
  intro A
  let m := S.length
  let r := n + m + 1
  have hr : 1 ≤ r := by unfold r; omega
  have sq : r ≤ r^2 := by simpa using Nat.pow_le_pow_right hr (show 1 ≤ 2 by decide)
  have hb : (Machine.unary n ++ encode exactReal S).length ≤ r^2 := by
    rw [List.length_append, real_encoding_length, Machine.unary, List.length_append,
      List.length_replicate, List.length_singleton]
    change n + 1 + m * (n+1) ≤ _
    rw [Nat.add_comm (n+1) _, ← Nat.succ_mul, pow_two]
    exact Nat.mul_le_mul (by unfold r; omega) (by unfold r; omega)
  refine (ht A).trans ((h hb ((show n ≤ r by unfold r; omega).trans sq)
    ((show m ≤ r by unfold r; omega).trans sq)).trans ?_)
  rw [mul_assoc, pow_mul, ← mul_pow]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show r^2 + 1 ≤ 2 * r^2 by omega) _)

/-- The uniform polynomial uses only the length of the actual input bit
string, which includes the dimension. Its coefficients and degree do not
depend on the labels or on the test. -/
theorem bit_time :
    ∃ C d : ℕ, ∀ n : ℕ, ∀ S : Rows ℚ n,
      let b := (Bits.input S).length
      let run := bitProgram (Bits.input S)
      let out := fitRat n S
      run.1 = Bits.write out ∧ Rational.Widths b (List.finRange n) S.get ∧
      ∀ A, run.2 + (predQ b S.length out A).2 ≤ C * (b + 1)^d := by
  obtain ⟨C,d,h⟩ := power_bound bit_poly
  refine ⟨C,d,?_⟩
  intro n S
  obtain ⟨he,hw,ht⟩ := bit_spec S
  have hn : n ≤ (Bits.input S).length := by simp [Bits.input, Bits.unary]
  have hm : S.length ≤ (Bits.input S).length := by
    rw [Bits.input_length]
    exact (Rational.length_le S.get).trans (samples_bits_le S)
  exact ⟨he,hw,fun A => (ht A).trans (h le_rfl hn hm)⟩

end CubeRoot.Run

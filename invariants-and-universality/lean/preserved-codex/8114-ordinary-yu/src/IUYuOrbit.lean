import IUYuRelativeGameOn871

open Set MeasureTheory Function
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.Chapter8.YuRawCone8114

/-! After a generator n the next digit indexes the complement of n.
Acting first by n cancels an initial n or prefixes n. -/
namespace OrbitWord

def cons (n w : ℕ) : ℕ := (Nat.pair n w).succ
def skip (n i : ℕ) : ℕ := if i < n then i else i + 1
def omitIndex (n i : ℕ) : ℕ := if i < n then i else i - 1

theorem skip_ne (n i : ℕ) : skip n i ≠ n := by
  unfold skip
  split <;> omega

theorem omit_skip (n i : ℕ) : omitIndex n (skip n i) = i := by
  unfold omitIndex skip
  split_ifs <;> omega

theorem skip_omit (n i : ℕ) (h : i ≠ n) : skip n (omitIndex n i) = i := by
  unfold skip omitIndex
  split_ifs <;> omega

def mapHead (f : ℕ → ℕ) (w : ℕ) : ℕ :=
  if w = 0 then 0 else cons (f w.pred.unpair.1) w.pred.unpair.2

theorem mapHead_zero (f : ℕ → ℕ) : mapHead f 0 = 0 := rfl
theorem mapHead_cons (f : ℕ → ℕ) (i w : ℕ) : mapHead f (cons i w) = cons (f i) w := by
  simp [mapHead, cons]

theorem cases_word (w : ℕ) : w = 0 ∨ ∃ i j, w = cons i j := by
  cases w with
  | zero => exact Or.inl rfl
  | succ w => exact Or.inr ⟨w.unpair.1, w.unpair.2, by simp [cons]⟩

def shift (n w : ℕ) : ℕ :=
  if w = 0 then cons n 0
  else if w.pred.unpair.1 = n then mapHead (skip n) w.pred.unpair.2
  else cons n (mapHead (omitIndex n) w)

theorem shift_zero (n : ℕ) : shift n 0 = cons n 0 := rfl

theorem shift_cancel (n w : ℕ) : shift n (cons n w) = mapHead (skip n) w := by
  simp [shift, cons]

theorem shift_prefix (n i w : ℕ) (h : i ≠ n) :
    shift n (cons i w) = cons n (cons (omitIndex n i) w) := by
  simp [shift, mapHead, cons, h]

theorem shift_involutive (n : ℕ) : Involutive (shift n) := by
  intro w
  rcases cases_word w with rfl | ⟨i, j, rfl⟩
  · rw [shift_zero, shift_cancel, mapHead_zero]
  by_cases h : i = n
  · subst i
    rw [shift_cancel]
    rcases cases_word j with rfl | ⟨l, m, rfl⟩
    · rw [mapHead_zero, shift_zero]
    rw [mapHead_cons, shift_prefix _ _ _ (skip_ne n l), omit_skip]
  rw [shift_prefix _ _ _ h, shift_cancel, mapHead_cons, skip_omit _ _ h]

theorem shift_bijective (n : ℕ) : Bijective (shift n) := (shift_involutive n).bijective

section Computability

open ActualTotalRecursiveIn
variable {O : Set (ℕ →. ℕ)}

theorem skip_recursive (n : ℕ) : ActualTotalRecursiveIn O (skip n) := by
  have h := branchZero (lessThan (ActualTotalRecursiveIn.id (O := O)) (const n)) succ
    ActualTotalRecursiveIn.id
  convert h using 1
  funext i
  by_cases hi : i < n <;> simp [skip, hi]

theorem omit_recursive (n : ℕ) : ActualTotalRecursiveIn O (omitIndex n) := by
  have h := branchZero (lessThan (ActualTotalRecursiveIn.id (O := O)) (const n)) pred
    ActualTotalRecursiveIn.id
  convert h using 1
  funext i
  by_cases hi : i < n <;> simp [omitIndex, hi, Nat.pred_eq_sub_one]

theorem cons_recursive {f g : ℕ → ℕ} (hf : ActualTotalRecursiveIn O f)
    (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun k => cons (f k) (g k)) :=
  ActualTotalRecursiveIn.comp succ (pair hf hg)

theorem mapHead_recursive {f : ℕ → ℕ} (hf : ActualTotalRecursiveIn O f) :
    ActualTotalRecursiveIn O (mapHead f) :=
  branchZero ActualTotalRecursiveIn.id zero (cons_recursive
    (ActualTotalRecursiveIn.comp hf (ActualTotalRecursiveIn.comp left pred))
    (ActualTotalRecursiveIn.comp right pred))

theorem shift_recursive (n : ℕ) : ActualTotalRecursiveIn O (shift n) :=
  branchZero ActualTotalRecursiveIn.id (const (cons n 0))
    (branchEqConst n (ActualTotalRecursiveIn.comp left pred)
      (ActualTotalRecursiveIn.comp (mapHead_recursive (skip_recursive n))
        (ActualTotalRecursiveIn.comp right pred))
      (cons_recursive (const n) (mapHead_recursive (omit_recursive n))))

def address (n k : ℕ) : ℕ := Nat.pair (shift n k.unpair.1) k.unpair.2

theorem address_involutive (n : ℕ) : Involutive (address n) := by
  intro k
  simp only [address, Nat.unpair_pair, shift_involutive n _, Nat.pair_unpair]

theorem address_recursive (n : ℕ) : ActualTotalRecursiveIn O (address n) :=
  pair (ActualTotalRecursiveIn.comp (shift_recursive n) left) right

end Computability

def len : ℕ → ℕ
  | 0 => 0
  | k + 1 => len k.unpair.2 + 1
termination_by k => k
decreasing_by exact Nat.lt_succ_of_le (Nat.unpair_right_le _)

theorem len_cons (i w : ℕ) : len (cons i w) = len w + 1 := by
  rw [cons, len, Nat.unpair_pair]

theorem len_mapHead (f : ℕ → ℕ) (w : ℕ) : len (mapHead f w) = len w := by
  rcases cases_word w with rfl | ⟨i, j, rfl⟩
  · rw [mapHead_zero]
  rw [mapHead_cons, len_cons, len_cons]

variable {X : Type*}

def act (T : ℕ → X → X) : ℕ → X → X
  | 0 => fun x => x
  | k + 1 => fun x =>
    act T (mapHead (skip k.unpair.1) k.unpair.2) (T k.unpair.1 x)
termination_by w => len w
decreasing_by rw [len_mapHead, len]; exact Nat.lt_succ_self _

theorem act_zero (T : ℕ → X → X) (x : X) : act T 0 x = x := by rw [act]

theorem act_cons (T : ℕ → X → X) (i w : ℕ) (x : X) :
    act T (cons i w) x = act T (mapHead (skip i) w) (T i x) := by
  rw [cons, act, Nat.unpair_pair]

theorem act_shift {T : ℕ → X → X} (hi : ∀ n, Involutive (T n)) (n w : ℕ) (x : X) :
    act T (shift n w) x = act T w (T n x) := by
  rcases cases_word w with rfl | ⟨i, j, rfl⟩
  · rw [shift_zero, act_cons, mapHead_zero]
  by_cases h : i = n
  · subst i
    rw [shift_cancel, act_cons, hi n]
  rw [shift_prefix _ _ _ h, act_cons, mapHead_cons, skip_omit _ _ h]

theorem act_measurable [MeasurableSpace X] {T : ℕ → X → X}
    (ht : ∀ n, Measurable (T n)) (w : ℕ) : Measurable (act T w) := by
  induction hw : len w using Nat.strong_induction_on generalizing w with
  | h k ih =>
    rcases cases_word w with rfl | ⟨i, j, rfl⟩
    · rw [act]
      exact measurable_id
    have he : act T (cons i j) = act T (mapHead (skip i) j) ∘ T i :=
      funext (act_cons T i j)
    rw [he]
    apply Measurable.comp _ (ht i)
    apply ih _ _ _ rfl
    rw [len_mapHead, ← hw, len_cons]
    exact Nat.lt_succ_self _

end OrbitWord

variable {X : Type*}

def orbitTape (T : ℕ → X → X) (h : X → Tape) (x : X) : Tape :=
  fun k => h (OrbitWord.act T k.unpair.1 x) k.unpair.2

theorem orbitTape_at (T : ℕ → X → X) (h : X → Tape) (x : X) (w i : ℕ) :
    orbitTape T h x (Nat.pair w i) = h (OrbitWord.act T w x) i := by
  simp only [orbitTape, Nat.unpair_pair]

theorem orbitTape_zero (T : ℕ → X → X) (h : X → Tape) (x : X) (i : ℕ) :
    orbitTape T h x (Nat.pair 0 i) = h x i := by
  rw [orbitTape_at, OrbitWord.act_zero]

theorem orbitTape_measurable [MeasurableSpace X] {T : ℕ → X → X} {h : X → Tape}
    (ht : ∀ n, Measurable (T n)) (hh : Measurable h) :
    Measurable (orbitTape T h) :=
  measurable_pi_iff.mpr fun k =>
    (measurable_pi_apply k.unpair.2).comp (hh.comp (OrbitWord.act_measurable ht k.unpair.1))

theorem orbitTape_reindex {T : ℕ → X → X} (hi : ∀ n, Involutive (T n))
    (h : X → Tape) (n : ℕ) (x : X) (k : ℕ) :
    orbitTape T h (T n x) k = orbitTape T h x (OrbitWord.address n k) := by
  rw [OrbitWord.address, orbitTape_at, OrbitWord.act_shift hi]
  rfl

private theorem readAt_recursive (a b : Tape) (f : ℕ → ℕ)
    (hf : ActualTotalRecursiveIn {physicalTapeOracle b} f)
    (h : ∀ k, a k = b (f k)) : physicalTapeReducesTo a b := by
  let O : Set (ℕ →. ℕ) := {physicalTapeOracle b}
  have hr : ActualTotalRecursiveIn O (fun k => (b k).toNat) := Nat.RecursiveIn.oracle _ rfl
  have he : (fun k => (a k).toNat) = (fun k => (b k).toNat) ∘ f :=
    funext fun k => congrArg Bool.toNat (h k)
  change ActualTotalRecursiveIn O (fun k => (a k).toNat)
  rw [he]
  exact ActualTotalRecursiveIn.comp hr hf

theorem orbitTape_reduces {T : ℕ → X → X} (hi : ∀ n, Involutive (T n))
    (h : X → Tape) (n : ℕ) (x : X) :
    physicalTapeReducesTo (orbitTape T h (T n x)) (orbitTape T h x) :=
  readAt_recursive _ _ _ (OrbitWord.address_recursive n) (orbitTape_reindex hi h n x)

theorem orbitTape_row (T : ℕ → X → X) (h : X → Tape) (x : X) (w : ℕ) :
    physicalTapeReducesTo (h (OrbitWord.act T w x)) (orbitTape T h x) :=
  readAt_recursive _ _ _ (ActualTotalRecursiveIn.pair (ActualTotalRecursiveIn.const w)
    ActualTotalRecursiveIn.id) (fun k => (orbitTape_at T h x w k).symm)

theorem orbitTape_extract (T : ℕ → X → X) (h : X → Tape) (x : X) :
    physicalTapeReducesTo (h x) (orbitTape T h x) := by
  simpa only [OrbitWord.act_zero] using orbitTape_row T h x 0

theorem orbitTape_degree {T : ℕ → X → X} (hi : ∀ n, Involutive (T n))
    (h : X → Tape) (n : ℕ) (x : X) :
    actualTapeDegreeSame (orbitTape T h x) (orbitTape T h (T n x)) := by
  refine ⟨?_, orbitTape_reduces hi h n x⟩
  have rev := orbitTape_reduces hi h n (T n x)
  rwa [hi n] at rev

end InvariantsUniversality.Chapter8.YuRawCone8114

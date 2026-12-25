import Native
import Mathlib.Data.Rat.Floor
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open InvariantsUniversality.SmoothFiber9416.JumpCode

namespace InvariantsUniversality.SmoothFiber9416.SteiferActualColumns
noncomputable section

abbrev LogicalColumnAddress := ℤ × ℚ
abbrev LogicalColumnTape := LogicalColumnAddress → Bool

def actualColumnColour (x : ℚ) : ℤ := ⌊64*x⌋ % 64

private def origin (s : Fin 64) (t : ℤ) : ℚ := t + (s.val : ℚ)/64
private def block (s : Fin 64) (x : ℚ) : ℤ := ⌊x-(s.val : ℚ)/64⌋

private theorem blockIff (s : Fin 64) (x : ℚ) (t : ℤ) :
    block s x = t ↔ origin s t ≤ x ∧ x < origin s t + 1 := by
  rw [block,Int.floor_eq_iff]
  unfold origin
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

private theorem inBlock (s : Fin 64) (x : ℚ) :
    origin s (block s x) ≤ x ∧ x < origin s (block s x) + 1 :=
  (blockIff _ _ _).mp rfl

private theorem colourInBlock (s : Fin 64) (x : ℚ) (t : ℤ)
    (h : origin s t ≤ x) (k : x < origin s t + 1) :
    actualColumnColour x = (s.val : ℤ) ↔ x < origin s t + 1/64 := by
  unfold origin at *
  have a : 64*t+(s.val:ℤ) ≤ ⌊64*x⌋ := by
    rw [Int.le_floor]
    push_cast
    linarith
  have b : ⌊64*x⌋ < 64*t+(s.val:ℤ)+64 := by
    rw [Int.floor_lt]
    push_cast
    linarith
  have c : ⌊64*x⌋ < 64*t+(s.val:ℤ)+1 ↔ x < (t:ℚ) + (s.val:ℚ)/64 + 1/64 := by
    rw [Int.floor_lt]
    push_cast
    constructor <;> intro u <;> linarith
  rw [actualColumnColour,← c]
  omega

/-- The increasing affine shuffle from Steifer Lemma 3.4. -/
def forward (s : Fin 64) (x : ℚ) : ℚ :=
  let a := origin s (block s x)
  if x < a + 1/64 then a + 1/64 + 63*(x-a)
  else a + 1 + (x - (a+1/64))/63

private theorem forwardIcc (s : Fin 64) (x : ℚ) :
    origin s (block s x) + 1/64 ≤ forward s x ∧
      forward s x < origin s (block s x) + 1 + 1/64 := by
  obtain ⟨h,k⟩ := inBlock s x
  unfold forward
  dsimp only
  split <;> constructor <;> linarith

theorem forward_strictMono (s : Fin 64) : StrictMono (forward s) := by
  intro x y h
  obtain ⟨hx,kx⟩ := inBlock s x
  obtain ⟨hy,ky⟩ := inBlock s y
  have he : block s x ≤ block s y := Int.floor_mono (by linarith : x-(s.val:ℚ)/64 ≤ y-(s.val:ℚ)/64)
  rcases he.eq_or_lt with e|e
  · rw [e] at hx kx
    unfold forward
    rw [e]
    dsimp only
    split <;> split <;> linarith
  · have gap : origin s (block s x) + 1 ≤ origin s (block s y) := by
      have h₁ : (block s x : ℚ) + 1 ≤ (block s y : ℚ) := by
        exact_mod_cast (show block s x + 1 ≤ block s y by omega)
      unfold origin
      linarith
    linarith [(forwardIcc s x).2,(forwardIcc s y).1]

private theorem origin_succ (s : Fin 64) (t : ℤ) : origin s (t+1) = origin s t + 1 := by
  unfold origin
  push_cast
  ring

theorem affineEquiv_switches_exactColour (s : Fin 64) (x : ℚ) :
    actualColumnColour (forward s x) = (s.val : ℤ) ↔ actualColumnColour x ≠ (s.val : ℤ) := by
  obtain ⟨hx,kx⟩ := inBlock s x
  rw [ne_eq,colourInBlock s x _ hx kx]
  by_cases h : x < origin s (block s x) + 1/64
  · have u : forward s x < origin s (block s x) + 1 := by
      simp only [forward,ite_eq_left h]
      linarith
    have := (forwardIcc s x).1
    rw [colourInBlock s _ (block s x) (by linarith) u]
    constructor <;> intro hh <;> linarith
  · have u : origin s (block s x + 1) ≤ forward s x := by
      simp only [forward,ite_eq_right h,origin_succ]
      linarith
    have v := (forwardIcc s x).2
    rw [colourInBlock s _ _ u (by rw [origin_succ]; linarith),origin_succ]
    exact iff_of_true v h

theorem forward_surjective (s : Fin 64) : Function.Surjective (forward s) := by
  intro y
  let t := block s (y - 1/64)
  let a := origin s t
  obtain ⟨h,k⟩ : a ≤ y-1/64 ∧ y-1/64 < a+1 := inBlock s (y-1/64)
  by_cases hy : y < a+1
  · let x := a + (y-(a+1/64))/63
    have he : block s x = t := (blockIff _ _ _).mpr (by
      change a ≤ x ∧ x < a + 1
      unfold x
      constructor <;> linarith)
    refine ⟨x,?_⟩
    unfold forward
    rw [he]
    change (if x < a+1/64 then _ else _) = _
    rw [ite_eq_left (by unfold x; linarith : x < a+1/64)]
    change a + 1/64 + 63*(x-a) = y
    unfold x
    ring
  · let x := a + 1/64 + 63*(y-(a+1))
    have he : block s x = t := (blockIff _ _ _).mpr (by
      change a ≤ x ∧ x < a + 1
      unfold x
      constructor <;> linarith)
    refine ⟨x,?_⟩
    unfold forward
    rw [he]
    change (if x < a+1/64 then _ else _) = _
    rw [ite_eq_right (by unfold x; linarith : ¬x < a+1/64)]
    change a + 1 + (x - (a+1/64))/63 = y
    unfold x
    ring

def affineEquiv (s : Fin 64) : Equiv.Perm ℚ :=
  Equiv.ofBijective (forward s) ⟨(forward_strictMono s).injective,forward_surjective s⟩

def steiferColumnAddressShuffle (s : Fin 64) : Equiv.Perm LogicalColumnAddress :=
  Equiv.prodCongr (Equiv.addRight (1:ℤ)) (affineEquiv s)

def logicalHaarCoordinateReindex (e : Equiv.Perm LogicalColumnAddress) (z : LogicalColumnTape) :
    LogicalColumnTape := z ∘ e

def logicalShuffledChild (s : Fin 64) : LogicalColumnTape → LogicalColumnTape :=
  logicalHaarCoordinateReindex (steiferColumnAddressShuffle s)

def actualSteiferLogicalFlip (b : Tape) (m : ℕ) (z : LogicalColumnTape) : LogicalColumnTape :=
  fun p => Bool.xor (z p) (if 0 ≤ (m : ℤ)+p.1 then b ((m:ℤ)+p.1).toNat else false)

theorem actualSteiferLogicalFlip_atRowZero (b : Tape) (m : ℕ) (z : LogicalColumnTape) :
    actualSteiferLogicalFlip b m z (0,0) = Bool.xor (z (0,0)) (b m) := by
  simp [actualSteiferLogicalFlip]

theorem actualSteiferLogicalFlip_shift (b : Tape) (m : ℕ) (z : LogicalColumnTape) (i : Fin 64) :
    logicalShuffledChild i (actualSteiferLogicalFlip b m z) =
      actualSteiferLogicalFlip b (m+1) (logicalShuffledChild i z) := by
  funext p
  have he : ((m+1:ℕ) : ℤ) + p.1 = (m:ℤ) + (p.1 + 1) := by omega
  change Bool.xor _ (if 0 ≤ (m : ℤ)+(p.1+1) then b ((m:ℤ)+(p.1+1)).toNat else false) =
    Bool.xor _ (if 0 ≤ ((m+1:ℕ):ℤ)+p.1 then b (((m+1:ℕ):ℤ)+p.1).toNat else false)
  rw [he]
  rfl

end
end InvariantsUniversality.SmoothFiber9416.SteiferActualColumns

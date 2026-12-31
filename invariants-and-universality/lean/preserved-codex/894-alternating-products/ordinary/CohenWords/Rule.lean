import CohenWords.Cuts
open Set MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.MissingMass (join split_join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
open Filter
noncomputable section
namespace CohenWords
local notation "R" => ActualTotalRecursiveIn
local notation "D" => ActualDegrees
local notation "δ" => actualDegree
local infixl:65 " ⊔ₜ " => fun x y => join (x,y)
local infix:50 " ≤ₜ " => ActualTuringLe
set_option maxHeartbeats 2500000
set_option maxRecDepth 4400
variable {A B G Z V S W T X Y : Tape}

local infix:50 " ≤ᴅ " => Le
inductive Letter where | C | L
open Letter

/-- The fallback to a is allowed exactly when no degree with a base is found. -/
def Old (a x y : D) := y ≤ᴅ x ∧ Has a y
def MaxOld (a x y : D) :=
  (Old a x y ∧ ∀ z, Old a x z → z ≤ᴅ y) ∨ (y = a ∧ ¬ ∃ z, Old a x z)
def Step (a x : D) : Letter → D → Prop
  | L, y => Base a x y ∧ ∀ z, Base a x z → y ≤ᴅ z
  | C, y => ¬ Has a x ∧ MaxOld a x y

variable {a x y z : D} {i j : Letter}

theorem step_unique (s : Step a x i y) (t : Step a x j z) : i = j ∧ y = z := by
  cases i <;> cases j <;> simp only [Step] at *
  · refine ⟨trivial,?_⟩
    rcases s.2 with ⟨p,f⟩|⟨rfl,p⟩ <;> rcases t.2 with ⟨q,g⟩|⟨rfl,q⟩
    · exact antisymm (g _ p) (f _ q)
    · exact (q ⟨_,p⟩).elim
    · exact (p ⟨_,q⟩).elim
    · rfl
  · exact (s.1 ⟨_,t.1⟩).elim
  · exact (t.1 ⟨_,s.1⟩).elim
  exact ⟨trivial,antisymm (s.2 _ t.1) (t.2 _ s.1)⟩

/-- A path is recorded from the endpoint back to the fixed base.
Each label carries the immediately preceding degree. -/
inductive Path (a : D) : D → List (Letter × D) → Prop where
  | stop : Path a a []
  | more {x y i t} : x ≠ a → Step a x i y → Path a y t → Path a x ((i,y)::t)

theorem path_unique {p q : List (Letter × D)} (s : Path a x p) (t : Path a x q) :
    p = q := by
  induction s generalizing q with
  | stop =>
    cases t with
    | stop => rfl
    | more e => exact (e rfl).elim
  | more e h _ ih =>
    cases t with
    | stop => exact (e rfl).elim
    | more _ k u =>
      obtain ⟨rfl,rfl⟩ := step_unique h k
      exact congrArg (List.cons _) (ih u)

/-- A single set-theoretic rule, returning the letters in chronological order
and the degree at the start of each letter. The end degree is the input. -/
def decode (a x : D) : List (Letter × D) :=
  if h : ∃ p, Path a x p then h.choose.reverse else []

theorem decode_eq {p : List (Letter × D)} (h : Path a x p) : decode a x = p.reverse := by
  rw [decode,dite_eq_left (show ∃ t, Path a x t from ⟨p,h⟩)]
  exact congrArg List.reverse (path_unique (Exists.choose_spec _) h)

theorem fresh (h : A ≤ₜ X) (t : ¬ T ≤ₜ X) : δ (X ⊔ₜ T) ≠ δ A :=
  fun e => t (((below_r _ _).trans ((actualDegree_eq_iff _ _).mp e).1).trans h)

theorem cat_step (h : CatEnd A B G) (s : ¬ G ≤ₜ B)
    (u : B = A ∨ Has (δ A) (δ B)) : Step (δ A) (δ (B ⊔ₜ G)) C (δ B) := by
  refine ⟨no_base h s,?_⟩
  have k : ∀ z, Old (δ A) (δ (B ⊔ₜ G)) z → z ≤ᴅ δ B :=
    fun _ z => cat_bound h z.1 z.2
  by_cases b : Has (δ A) (δ B)
  · exact .inl ⟨⟨le_iff.mpr (below_l _ _),b⟩,k⟩
  obtain rfl := u.resolve_right b
  refine .inr ⟨rfl,?_⟩
  rintro ⟨z,g⟩
  obtain ⟨v,d,V,S,rfl,m,e⟩ := g.2
  have l := k _ g
  rw [← e] at l
  exact ml_strict m (((below_r _ _).trans (le_iff.mp l)).trans (le_iff.mp d))

theorem fair_step (h : A ≤ₜ X) (m : MartinLofRelative X T)
    (u : X = A ∨ Recover A X X T) : Step (δ A) (δ (X ⊔ₜ T)) L (δ X) := by
  refine ⟨qualifies h m,fun v q => ?_⟩
  rcases u with rfl|t
  · exact q.1
  exact least_of_recover t q

/-- Lists are stored last letter first so the outer quantifier acts first. -/
def bank (A : Tape) : List Tape → Tape
  | [] => A
  | x::xs => bank A xs ⊔ₜ x
theorem bank_above (A : Tape) (xs : List Tape) : A ≤ₜ bank A xs := by
  induction xs with
  | nil => exact .refl _
  | cons x xs h => exact h.trans (below_l _ _)

def cuts (A : Tape) : List Letter → List Tape → List (Letter × D)
  | i::w, _::xs => (i,δ (bank A xs)) :: cuts A w xs
  | _, _ => []

def alternating : List Letter → Prop
  | [] => True
  | [_] => True
  | i::j::w => i ≠ j ∧ alternating (j::w)

def Sample : Letter → Filter Tape
  | C => residual Tape
  | L => ae fairHaar

def Full : List Letter → (List Tape → Prop) → Prop
  | [], p => p []
  | i::w, p => Full w (fun xs => ∀ᶠ x in Sample i, p (x::xs))

variable {w : List Letter} {p q : List Tape → Prop}
theorem Full.mono (h : Full w p) (k : ∀ xs, p xs → q xs) : Full w q := by
  induction w generalizing p q with
  | nil => exact k _ h
  | cons i w ih =>
    simp only [Full] at *
    exact ih h (fun xs a => a.mono fun x => k (x::xs))

theorem Full.inter (h : Full w p) (g : Full w q) :
    Full w (fun xs => p xs ∧ q xs) := by
  induction w generalizing p q with
  | nil => exact ⟨h,g⟩
  | cons i w ih =>
    simp only [Full] at *
    exact (ih h g).mono fun _ a => a.1.and a.2

theorem Full.lift (h : Full w p) (i : Letter) :
    Full (i::w) (fun xs => p xs.tail) := by
  exact h.mono fun _ q => Eventually.of_forall fun _ => q

theorem full_const (w : List Letter) : Full w (fun _ => True) := by
  induction w with
  | nil => trivial
  | cons i _ ih => exact ih.lift i

theorem sized (w : List Letter) : Full w (fun xs => xs.length = w.length) := by
  induction w with
  | nil => rfl
  | cons i _ ih => exact ih.mono fun _ e => Eventually.of_forall fun _ => congrArg Nat.succ e

/-- For a fixed word, each local condition is a statement about the actual
ordered experiment. No condition refers to the output of the parser. -/
def CatFull (A : Tape) (w : List Letter) :=
  Full w (fun xs => ∀ᶠ g in residual Tape, CatEnd A (bank A xs) g)
def MixFull (A : Tape) (w : List Letter) :=
  Full w (fun xs => ∀ᶠ g in residual Tape, ∀ᵐ r ∂fairHaar, MixEnd A (bank A xs) g r)

end CohenWords

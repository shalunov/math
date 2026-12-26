import IU821Mix

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.Chapter4.Eggleston InvariantsUniversality.Chapter8.LocalSelection
open Context
variable {M : Z}

/- The category selector defaults to the zero real off the common
domain. Each true bit on the domain is witnessed by an open initial
segment. -/
open Classical in
def restrictBits (U D : ℕ → Set Tape) (x : Tape) : Tape :=
  fun n => decide (x ∈ U n ∧ ∀ k, x ∈ D k)

theorem restrict_iff (U D : ℕ → Set Tape) (x : Tape) (n : ℕ) :
    restrictBits U D x n = true ↔ x ∈ U n ∧ ∀ k, x ∈ D k := by
  simp [restrictBits]

theorem restrict_coded (z : ZFModel M) {U D : ℕ → Set Tape}
    (u : openSequence M U) (d : openSequence M D) :
    codedSelector M (restrictBits U D) := by
  obtain ⟨A,ha,a⟩ := u
  obtain ⟨B,hb,b⟩ := d
  apply coded_of_bits z (U:=rows M A B true)
    ⟨_,mixed_mem z ha hb true,fun _ => rfl⟩
  intro x n
  rw [restrict_iff]
  constructor
  · rintro ⟨h,r⟩
    refine ⟨0,?_⟩
    rintro (_|k)
    · rw [row_zero z]
      exact a n ▸ h
    · rw [row_next z]
      exact b k ▸ r k
  · rintro ⟨j,h⟩
    exact ⟨by simpa [row_zero z,a] using h 0,
      fun k => by simpa [row_next z,b] using h (k+1)⟩

/-- Each E j is the complement of the jth compact domain. -/
def FirstPiece (E : ℕ → Set Tape) (x : Tape) (j : ℕ) :=
  x ∉ E j ∧ ∀ k < j, x ∈ E k

open Classical in
def pasteBits (U E : ℕ → Set Tape) (x : Tape) : Tape :=
  fun n => decide (∃ j, x ∈ U (Nat.pair n j) ∧ FirstPiece E x j)

theorem paste_iff (U E : ℕ → Set Tape) (x : Tape) (n : ℕ) :
    pasteBits U E x n = true ↔ ∃ j, x ∈ U (Nat.pair n j) ∧ FirstPiece E x j := by
  simp [pasteBits]

theorem paste_coded (z : ZFModel M) {U E : ℕ → Set Tape}
    (u : openSequence M U) (e : openSequence M E) :
    codedSelector M (pasteBits U E) := by
  obtain ⟨A,ha,a⟩ := u
  obtain ⟨B,hb,b⟩ := e
  apply coded_of_bits z (U:=rows M A B false)
    ⟨_,mixed_mem z ha hb false,fun _ => rfl⟩
  intro x n
  rw [paste_iff]
  refine exists_congr fun j => ?_
  constructor
  · rintro ⟨h,r,t⟩
    rintro (_|k)
    · simpa [row_zero z,a] using h
    · by_cases l : k < j
      · simpa [row_next z,l,b] using t k l
      · rw [b] at r
        simpa [row_next z,l] using (escape_open_iff z B j x).mpr r k (le_of_not_gt l)
  · intro h
    refine ⟨by simpa [row_zero z,a] using h 0,?_,?_⟩
    · rw [b,← escape_open_iff z]
      intro k l
      simpa [row_next z,not_lt.mpr l] using h (k+1)
    · intro k l
      simpa [row_next z,l,b] using h (k+1)

theorem firstPiece_exists {E : ℕ → Set Tape} {x : Tape} (h : x ∉ ⋂ n, E n) :
    ∃ j, FirstPiece E x j := by
  classical
  have a : ∃ j, x ∉ E j := by simpa [Set.mem_iInter] using h
  exact ⟨Nat.find a,Nat.find_spec a,fun k l => not_not.mp (Nat.find_min a l)⟩

theorem first_unique {E : ℕ → Set Tape} {x : Tape} {j k : ℕ}
    (h : FirstPiece E x j) (r : FirstPiece E x k) : j = k :=
  le_antisymm (le_of_not_gt fun a => r.1 (h.2 _ a)) (le_of_not_gt fun a => h.1 (r.2 _ a))

theorem paste_eval {U E : ℕ → Set Tape} {x y : Tape} {j : ℕ}
    (h : FirstPiece E x j) (r : ∀ n, y n = true ↔ x ∈ U (Nat.pair n j)) :
    pasteBits U E x = y := by
  funext n
  apply Bool.eq_iff_iff.mpr
  rw [paste_iff,r]
  constructor
  · rintro ⟨k,m,p⟩
    exact first_unique p h ▸ m
  exact fun e => ⟨j,e,h⟩

theorem restrict_eval {U D : ℕ → Set Tape} {x y : Tape}
    (h : x ∈ ⋂ n, D n) (r : ∀ n, y n = true ↔ x ∈ U n) :
    restrictBits U D x = y := by
  funext n
  apply Bool.eq_iff_iff.mpr
  rw [restrict_iff,r,and_iff_left (Set.mem_iInter.mp h)]

theorem paste_zero {U E : ℕ → Set Tape} {x : Tape} (h : x ∈ ⋂ n, E n) :
    pasteBits U E x = fun _ => false := by
  funext n
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,paste_iff]
  exact fun ⟨j,_,a⟩ => a.1 (Set.mem_iInter.mp h j)

theorem restrict_zero {U D : ℕ → Set Tape} {x : Tape} (h : x ∉ ⋂ n, D n) :
    restrictBits U D x = fun _ => false := by
  funext n
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,restrict_iff]
  exact fun a => h (Set.mem_iInter.mpr a.2)

end IU821Internal


import IU846Derivations

open FirstOrder FirstOrder.Language IU841 IU841.Link
open IU822Internal.Oracle IU842
namespace IU846.Machine
universe u
variable {M : Type u} [Language.graph.Structure M] {d : Data M} {α : Type}

theorem formFinite (z : M) {P : (α → M) → ℕ → Prop} (n : ℕ)
    (h : ∀ k, k < n → D (fun v => P v k)) :
    D (fun v => ∃ k : ℕ, k < n ∧ P v k) := by
  have : Nonempty M := ⟨z⟩
  induction n with
  | zero =>
    have e : D (fun _ : α → M => ¬ z = z) := by fm
    exact e.congr fun _ => by simp
  | succ n ih =>
    have a := ih fun k lt => h k (Nat.lt_succ_of_lt lt)
    apply (a.or (h n (Nat.lt_succ_self _))).congr
    intro v
    constructor
    · rintro (⟨k,b,e⟩|e)
      · exact ⟨k,Nat.lt_succ_of_lt b,e⟩
      · exact ⟨n,Nat.lt_succ_self _,e⟩
    · rintro ⟨k,b,e⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ b) with l|rfl
      · exact .inl ⟨k,l,e⟩
      · exact .inr e

variable {t A e f i j : (α → M) → M}

macro "solveCoords" : tactic =>
  `(tactic| (first | assumption | apply Coord.arg | apply Coord.par))

theorem formAction [Nonempty M] (ht : Coord t) (ha : Coord A) (hi : Coord i) (hj : Coord j)
    (hf : Coord f) (k : ℕ) :
    D (fun v => action (t v) (ap (A v)) (i v) (j v) (f v) k) := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 =>
    simp only [action]
    ofm <;> first | solveCoords | (cases ha <;> solveCoords) | (cases hf <;> solveCoords) |
      (cases hi <;> solveCoords) | (cases hj <;> solveCoords)

theorem formStamp (z : d.ZF) (k : ℕ) (hi : Coord i) (hj : Coord j) (he : Coord e) :
    D (fun v => stamp z k (i v) (j v) (e v)) := by
  have : Nonempty M := ⟨d.z⟩
  fm <;> first | (cases hi <;> solveCoords) | (cases hj <;> solveCoords) |
    (cases he <;> solveCoords)

theorem formNode (z : d.ZF) (ht : Coord t) (ha : Coord A) (he : Coord e) (hf : Coord f) :
    D (fun v => node z (t v) (ap (A v)) (e v) (f v)) := by
  have : Nonempty M := ⟨d.z⟩
  apply D.ex
  apply D.ex
  apply formFinite d.z
  intro k _
  apply D.and
  · cases he <;> apply formStamp <;> first | apply Coord.arg | apply Coord.par
  · cases ht <;> cases ha <;> cases hf <;> apply formAction <;>
      first | apply Coord.arg | apply Coord.par

theorem formTraced (z : d.ZF) (ht : Coord t) (he : Coord e) (hf : Coord f) :
    D (fun v => traced z (t v) (e v) (f v)) := by
  have : Nonempty M := ⟨d.z⟩
  apply D.ex
  apply D.and
  · apply D.all
    apply D.all
    apply D.imp
    · fm
    · cases ht <;> apply formNode <;> first | apply Coord.arg | apply Coord.par
  · cases he <;> cases hf <;> fm

macro "tfm" : tactic =>
  `(tactic| (first | unfold IU842.D₁ | unfold IU842.D₂ | skip
             repeat' first | apply IU842.Coord.arg | apply IU842.Coord.par | apply IU842.D.mem |
               apply formTraced | apply formMem | apply IU842.D.eq | apply formnat | apply formApp |
               apply formpartialGraph | apply formpairCode | apply formprecRun | apply formsearchRun |
               apply IU842.D.and | apply IU842.D.or | apply IU842.D.iff | apply IU842.D.not |
               apply IU842.D.imp | apply IU842.D.all | apply IU842.D.ex | apply IU842.D.unique))

end IU846.Machine

module

public import FiniteGluing

@[expose] public section

open Set Function

namespace InvariantsUniversality.HKLTerminal

/-- The concrete list representation of the recursively encoded words. -/
def wordList (n : ℕ) : Word n → List Bool :=
  Nat.rec (motive := fun k => Word k → List Bool) (fun _ => [])
    (fun _ rec w => rec w.1 ++ [w.2]) n

/-- The literal tail word in Miller's wire enumeration. -/
def wireList (n : ℕ) : Wire n → List Bool :=
  Nat.rec (motive := fun k => Wire k → List Bool) Empty.elim
    (fun _ rec => Sum.elim (fun _ => []) (fun w => rec w.1 ++ [w.2])) n

@[simp] theorem wordList_succ {n : ℕ} (w : Word n) (i : Bool) :
    wordList (n+1) ((w,i) : Word (n+1)) = wordList n w ++ [i] := rfl

@[simp] theorem wireList_root (n : ℕ) :
    wireList (n+1) (Sum.inl () : Wire (n+1)) = [] := rfl

@[simp] theorem wireList_succ {n : ℕ} (w : Wire n) (i : Bool) :
    wireList (n+1) (Sum.inr (w,i) : Wire (n+1)) = wireList n w ++ [i] := rfl

theorem wordList_length (n : ℕ) (w : Word n) : (wordList n w).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => change Word n × Bool at w; rcases w with ⟨w,i⟩; simp [ih w]

theorem wireList_length_birth (n : ℕ) (w : Wire n) :
    (wireList n w).length + birth n w + 1 = n := by
  induction n with
  | zero => exact Empty.elim w
  | succ n ih =>
    change Unit ⊕ (Wire n × Bool) at w
    rcases w with u | ⟨w,i⟩
    · cases u; simp [birth]
    · have h := ih w
      simp only [wireList_succ,birth,List.length_append,List.length_singleton]
      omega

theorem wordList_injective (n : ℕ) : Injective (wordList n) := by
  induction n with
  | zero => intro x y _; change Unit at x y; cases x; cases y; rfl
  | succ n ih =>
    intro x y h
    change Word n × Bool at x y
    obtain ⟨a,i⟩ := x
    obtain ⟨b,j⟩ := y
    have hab : a = b := ih (by
      simpa only [wordList_succ,List.dropLast_concat] using congrArg List.dropLast h)
    subst b
    have hij : i = j := by simpa using h
    subst j
    rfl

theorem wireList_injective (n : ℕ) : Injective (wireList n) := by
  induction n with
  | zero => intro x; exact Empty.elim x
  | succ n ih =>
    intro x y h
    change Unit ⊕ (Wire n × Bool) at x y
    rcases x with u | ⟨a,i⟩ <;> rcases y with v | ⟨b,j⟩
    · cases u; cases v; rfl
    · cases u
      have h' := congrArg List.length h
      simp at h'
    · cases v
      have h' := congrArg List.length h
      simp at h'
    · have hab : a = b := ih (by
        simpa only [wireList_succ,List.dropLast_concat] using congrArg List.dropLast h)
      subst b
      have hij : i = j := by simpa using h
      subst j
      rfl

theorem wordList_surjective_length (n : ℕ) (l : List Bool) (hl : l.length = n) :
    ∃ w : Word n, wordList n w = l := by
  induction n generalizing l with
  | zero => exact ⟨(),(List.length_eq_zero_iff.mp hl).symm⟩
  | succ n ih =>
    have hne : l ≠ [] := by intro h; simp [h] at hl
    have hdrop : l.dropLast.length = n := by simp [hl]
    obtain ⟨w,hw⟩ := ih l.dropLast hdrop
    exact ⟨snoc w (l.getLast hne),by
      simpa only [wordList_succ,snoc,hw] using List.dropLast_concat_getLast hne⟩

theorem wireList_surjective_length (n : ℕ) (l : List Bool) (hl : l.length < n) :
    ∃ w : Wire n, wireList n w = l := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    by_cases h : l = []
    · exact ⟨root n,h.symm⟩
    · have hh : l.length ≠ 0 := fun hn => h (List.length_eq_zero_iff.mp hn)
      have hd : l.dropLast.length < n := by rw [List.length_dropLast]; omega
      obtain ⟨w,hw⟩ := ih l.dropLast hd
      exact ⟨extendWire w (l.getLast h),by
        simpa only [wireList_succ,extendWire,hw] using List.dropLast_concat_getLast h⟩

/-- This is the exact same finite set of indices, not a surrogate for the
words of length less than n in the printed proof. -/
theorem wireList_bijective_lt (n : ℕ) : Bijective (fun w : Wire n =>
    (⟨wireList n w, by have h := wireList_length_birth n w; omega⟩ :
      {l : List Bool // l.length < n})) := by
  refine ⟨fun a b h => wireList_injective n (congrArg Subtype.val h),?_⟩
  intro l
  obtain ⟨w,hw⟩ := wireList_surjective_length n l.val l.property
  exact ⟨w,Subtype.ext hw⟩

/-- Each end of the decoded edge is the corresponding head word, followed
by its branch bit and the SAME inherited tail. -/
theorem ports_wordList {X : Type*} (D : Diagram X) (n : ℕ) (w : Wire n) :
    wordList n (ports D n w).1 = wordList (birth n w) (D.head (birth n w) false) ++
      false :: wireList n w ∧
    wordList n (ports D n w).2 = wordList (birth n w) (D.head (birth n w) true) ++
      true :: wireList n w := by
  induction n with
  | zero => exact Empty.elim w
  | succ n ih =>
    change Unit ⊕ (Wire n × Bool) at w
    rcases w with u | ⟨w,b⟩
    · cases u; exact ⟨rfl,rfl⟩
    · obtain ⟨h0,h1⟩ := ih w
      exact ⟨by simp [ports,birth,snoc,h0,List.append_assoc],
        by simp [ports,birth,snoc,h1,List.append_assoc]⟩

end InvariantsUniversality.HKLTerminal

end


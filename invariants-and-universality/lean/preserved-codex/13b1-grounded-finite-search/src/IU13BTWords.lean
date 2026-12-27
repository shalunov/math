import IU13BTSchedule

/-! Ordinary finite words, including their header. The set in M is exactly
the image under an injective code. Every initial segment is again in it. -/
noncomputable section
namespace IU13B.Search
open IUActualGroundForcing IU13B.First.Ground IU13B.Arith IU13B.Tables IU13B.Internal IU13B.Factor ZFSet
open scoped Classical
variable {M : Z} {P : InternalForcing M}
variable {a : Assignment} {e : Enum} {v : ℕ → Second} {T : Z} {k : ℕ} {s : Stem}

def spell : List Z → Z
  | [] => ∅
  | h :: t => pair h (pair (digit t.length) (tab t.length t.get))

theorem spell_inj : Function.Injective spell := by
  rintro (_ | ⟨h,t⟩) (_ | ⟨g,u⟩) eq
  · rfl
  · exact ((pair_ne _ _) eq.symm).elim
  · exact ((pair_ne _ _) eq).elim
  · obtain ⟨rfl,he⟩ := pair_inj.mp eq
    obtain ⟨hl,hg⟩ := pair_inj.mp he
    have l : t.length = u.length := digit_inj hl
    apply congrArg (List.cons h)
    apply List.ext_getElem l
    intro i a b
    exact (tab_at u.get ⟨i,b⟩ (t.get ⟨i,a⟩)).mp
      (by rw [← hg]; exact (tab_at t.get ⟨i,a⟩ _).mpr rfl)

theorem spell_word (h : Z) {n : ℕ} (w : Fin n → Z) :
    spell (h :: List.ofFn w) = pair h (pair (digit n) (tab n w)) := by
  simp only [spell,pair_inj,List.length_ofFn,true_and]
  apply ZFSet.ext
  intro z
  rw [tab,tab,mem_range,mem_range]
  constructor
  · rintro ⟨⟨i,b⟩,rfl⟩
    refine ⟨⟨i,by simpa using b⟩,?_⟩
    simp [List.get_eq_getElem]
  · rintro ⟨⟨i,b⟩,rfl⟩
    refine ⟨⟨i,by simpa using b⟩,?_⟩
    simp [List.get_eq_getElem]

theorem words (tr : Tree a e v T) (z : Z) :
    z ∈ T ↔ ∃ l : List Z, z = spell l ∧
      (l = [] ∨ ∃ (s : Stem) (k n : ℕ) (f : Fin n → Frame k),
        l = tag s k :: List.ofFn (Frame.key ∘ f) ∧ Valid a e v s f) := by
  rw [tr]
  constructor
  · rintro (rfl | ⟨s,k,n,f,rfl,h⟩)
    · exact ⟨[],rfl,.inl rfl⟩
    · exact ⟨_,(spell_word _ _).symm,.inr ⟨_,_,_,f,rfl,h⟩⟩
  · rintro ⟨l,rfl,rfl | ⟨s,k,n,f,rfl,h⟩⟩
    · exact .inl rfl
    · exact .inr ⟨_,_,_,f,spell_word _ _,h⟩

theorem take_word {n m : ℕ} (le : m ≤ n) (w : Fin n → Z) :
    (List.ofFn w).take m = List.ofFn (w ∘ Fin.castLE le) := by
  apply List.ext_getElem (by simp [Nat.min_eq_left le])
  intro i h₁ h₂
  rw [List.getElem_take,List.getElem_ofFn,List.getElem_ofFn]
  rfl

theorem prefix_closed (tr : Tree a e v T) (l : List Z) (h : spell l ∈ T) (m : ℕ) :
    spell (l.take m) ∈ T := by
  have root : spell [] ∈ T := (tr _).mpr (.inl rfl)
  obtain ⟨u,eq,g⟩ := (words tr _).mp h
  obtain rfl := spell_inj eq
  rcases g with rfl | ⟨s,k,n,f,rfl,t⟩
  · simpa using root
  cases m with
  | zero => exact root
  | succ m =>
    rw [List.take_succ_cons]
    by_cases p : m ≤ n
    · rw [take_word p,spell_word]
      exact truncate tr (s := s) (k := k) (w := Frame.key ∘ f)
        ((node_iff tr _ _ _ _).mpr ⟨f,rfl,t⟩) p
    · rw [List.take_of_length_le (by simp; omega)]
      exact h

end IU13B.Search

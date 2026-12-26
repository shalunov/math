import IU892MCategory

/-! Internal Baire pasting over the cylinder basis. All indices, words,
codes and subsets in this file belong to the same membership model. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

open FirstOrder Language
namespace IU.SmallTests.Paste
universe u
variable {M : Type u} [L.Structure M]
variable {w c W J A s b y i j k n x : M}

/-- The k-th pair may occur more than once in the enumeration. -/
def PairAt (J k i j : M) : Prop := ∃ p, Get J k p ∧ OP p i j

theorem dPairAt {α : Type*} (J k i j : α) :
    D fun e : α → M => PairAt (e J) (e k) (e i) (e j) := by
  unfold PairAt
  apply D.ex; apply D.conj; apply D.Get; apply D.OP

def ListsWords (W w : M) : Prop :=
  Graph W w ∧ ∀ s, (∃ i, Get W i s) ↔ Word s w

def ListsPairs (J w : M) : Prop :=
  Graph J w ∧ ∀ p, (∃ k, Get J k p) ↔ ∃ i j, i ∈ₘ w ∧ j ∈ₘ w ∧ OP p i j

theorem ListsPairs.hit (h : ListsPairs J w) (Z : ZF M) (hi : i ∈ₘ w) (hj : j ∈ₘ w) :
    ∃ k, PairAt J k i j := by
  obtain ⟨p,hp⟩ := Z.op i j
  obtain ⟨k,hk⟩ := (h.2 p).mpr ⟨i,j,hi,hj,hp⟩
  exact ⟨k,p,hk,hp⟩

theorem ListsPairs.read (h : ListsPairs J w) (hk : k ∈ₘ w) :
    ∃ i j, i ∈ₘ w ∧ j ∈ₘ w ∧ PairAt J k i j := by
  obtain ⟨p,hp⟩ := h.1.2.1 k hk
  obtain ⟨i,j,hi,hj,e⟩ := (h.2 p).mp ⟨k,hp⟩
  exact ⟨i,j,hi,hj,p,hp,e⟩

theorem PairAt.unique {i' j' : M} (a : PairAt J k i j) (b : PairAt J k i' j')
    (h : ListsPairs J w) : i = i' ∧ j = j' := by
  obtain ⟨p,hp,e⟩ := a
  obtain ⟨q,hq,g⟩ := b
  have he := h.1.2.2 k p q hp hq
  subst q
  exact e.inj g

def Marked (y k : M) : Prop := ∃ o, Get y k o ∧ ¬ EmptySet o

theorem dMarked {α : Type*} (y k : α) :
    D fun e : α → M => Marked (e y) (e k) := by
  unfold Marked
  apply D.ex; apply D.conj; apply D.Get; apply D.neg; apply D.EmptySet

/-- Internal characteristic functions of formula predicates are Cantor reals. -/
theorem marked_real (Z : ZF M) (hc : CantorSpace c w) (P : Env M → Prop) (hp : D P) :
    ∃ y, y ∈ₘ c ∧ ∀ k, k ∈ₘ w → (Marked y k ↔ P (Sum.elim id (fun _ => k))) := by
  obtain ⟨b,⟨z,o,hz,ho,hb⟩,hc⟩ := hc
  have hzo := (ho z).mpr (.inr rfl)
  have hzb := (hb z).mpr (.inl hzo)
  have hob := (hb o).mpr (.inr rfl)
  let Q : Env2 M → Prop := fun e =>
    (P (e ∘ Sum.inl) ∧ e sndV = e (par o)) ∨ (¬ P (e ∘ Sum.inl) ∧ e sndV = e (par z))
  have hQ : D Q := by
    unfold Q
    apply D.disj
    · apply D.conj; exact hp.rename Sum.inl; apply D.eq
    · apply D.conj; apply D.neg; exact hp.rename Sum.inl; apply D.eq
  have total (k : M) (_ : k ∈ₘ w) : ∃! d, d ∈ₘ b ∧ Q (put k d) := by
    by_cases h : P (Sum.elim id (fun _ => k))
    · refine ⟨o,⟨hob,.inl ⟨h,rfl⟩⟩,?_⟩
      rintro d ⟨_,⟨_,e⟩ | ⟨hn,_⟩⟩
      · exact e
      · exact (hn h).elim
    · refine ⟨z,⟨hzb,.inr ⟨h,rfl⟩⟩,?_⟩
      rintro d ⟨_,⟨hp',_⟩ | ⟨_,e⟩⟩
      · exact (h hp').elim
      · exact e
  obtain ⟨y,hy,he⟩ := Z.makeMap w b Q hQ total
  refine ⟨y,(hc y).mpr hy,fun k hk => ?_⟩
  constructor
  · rintro ⟨d,hd,hne⟩
    rcases he k d hd with ⟨hp',_⟩ | ⟨_,e⟩
    · exact hp'
    · exact (hne ((show d = z from e).symm ▸ hz)).elim
  · intro h
    obtain ⟨d,hd⟩ := hy.total hk
    rcases he k d hd with ⟨_,e⟩ | ⟨hn,_⟩
    · have heq : d = o := e
      subst d
      exact ⟨o,hd,fun h' => h' z hzo⟩
    · exact (hn h).elim

#check marked_real
#print axioms dPairAt
#print axioms ListsPairs.hit
#print axioms ListsPairs.read
#print axioms PairAt.unique
#print axioms dMarked
#print axioms marked_real
end IU.SmallTests.Paste

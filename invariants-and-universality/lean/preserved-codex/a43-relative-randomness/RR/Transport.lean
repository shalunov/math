import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Linarith

/-! Paper Section 2. Deterministic part of the two-endpoint construction
and exact rational implementation of the shared threshold. -/
namespace RR.Transport
open Finset
open scoped Classical
noncomputable section

abbrev Record := Set ℕ
variable {I X S : Type} [Fintype I]

def count (P : I → Prop) : ℕ := (univ.filter P).card

theorem count_mono {P Q : I → Prop} (h : ∀ i, P i → Q i) : count P ≤ count Q :=
  card_le_card fun i hi => mem_filter.mpr ⟨mem_univ _, h i (mem_filter.mp hi).2⟩

theorem complement_count (P : I → Prop) : count P + count (fun i => ¬ P i) = Fintype.card I :=
  (@card_filter_add_card_filter_not I univ P (fun _ => Classical.propDecidable _)
    (fun _ => Classical.propDecidable _)).trans card_univ

theorem union_count (P Q : I → Prop) :
    count (fun i => P i ∨ Q i) ≤ count P + count Q := by
  unfold count
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro i hi
  simpa using hi

def votes (L : I → Record) (k : ℕ) := count (fun i => k ∈ L i)
def majority (L : I → Record) : Record := {k | Fintype.card I < 2 * votes L k}

theorem vote_bounds {L : I → Record} {A : Record} {bad : I → Prop}
    (h : ∀ i, ¬bad i → L i = A) (k : ℕ) :
    (k ∈ A → Fintype.card I ≤ votes L k + count bad) ∧
    (k ∉ A → votes L k ≤ count bad) := by
  constructor
  · intro hk
    have hh := count_mono (P := fun i => ¬ bad i) (Q := fun i => k ∈ L i)
      fun i hi => (h i hi).symm ▸ hk
    have := complement_count bad
    unfold votes
    omega
  · intro hk
    exact count_mono fun i hi => by
      by_contra hn
      exact hk ((h i hn) ▸ hi)

theorem majority_correct {L : I → Record} {A : Record} {bad : I → Prop}
    (small : 2 * count bad < Fintype.card I) (h : ∀ i, ¬bad i → L i = A) :
    majority L = A := by
  ext k
  change Fintype.card I < 2 * votes L k ↔ k ∈ A
  obtain ⟨p,q⟩ := vote_bounds h k
  constructor
  · intro hn
    by_contra hk
    have := q hk
    omega
  · intro hk
    have := p hk
    omega

/-- S is the first generator alphabet and I the auxiliary alphabet.
The final program represents the shift s u^{-1}. -/
structure Atlas (X S I : Type) [Fintype I] where
  step : S → X → X
  back : S → X → X
  aux : I → X → X
  undo : ∀ s v, back s (step s v) = v
  comm : ∀ s i v, step s (aux i v) = aux i (step s v)
  C : Set X
  h : X → Record
  enter : I → Record → Record
  exit : S → I → Record → Record
  readIn : ∀ i v, v ∈ C → enter i (h v) = h (aux i v)
  readOut : ∀ s i v, aux i v ∈ C → exit s i (h (aux i v)) = h (step s v)
  sparse : ∀ v ∈ C, 8 * count (fun i => aux i v ∉ C) < Fintype.card I
  sparseBack : ∀ s v, v ∈ C →
    8 * count (fun i => aux i (back s v) ∉ C) < Fintype.card I

namespace Atlas
variable (a : Atlas X S I)
def act : List S → X → X
  | [], v => v
  | s :: g, v => a.step s (act g v)

def transport : List S → Record → Record
  | [], z => z
  | s :: g, z => majority (fun i => a.exit s i (transport g (a.enter i z)))

theorem act_aux (g : List S) (v : X) (i : I) :
    a.act g (a.aux i v) = a.aux i (a.act g v) := by
  induction g with
  | nil => rfl
  | cons s g ih => rw [act, ih, a.comm, act]

theorem two_endpoints (g : List S) (v : X) (hv : v ∈ a.C) (hw : a.act g v ∈ a.C) :
    a.transport g (a.h v) = a.h (a.act g v) := by
  induction g generalizing v with
  | nil => rfl
  | cons s g ih =>
    rw [act] at hw ⊢
    have h₁ := a.sparse v hv
    have h₂ := a.sparseBack s _ hw
    rw [a.undo] at h₂
    rw [transport]
    apply majority_correct (bad := fun i => a.aux i v ∉ a.C ∨ a.aux i (a.act g v) ∉ a.C)
    · have := union_count (fun i => a.aux i v ∉ a.C) (fun i => a.aux i (a.act g v) ∉ a.C)
      omega
    · intro i hi
      simp only [not_or, not_not] at hi
      rw [a.readIn i v hv, ih _ hi.1 (by rw [a.act_aux]; exact hi.2), a.act_aux]
      exact a.readOut s i _ hi.2
end Atlas

/-- d=8*m, and j ranges from 0 to m-1, one value per *record*. -/
def threshold (m j : ℕ) (L : I → Record) : Record :=
  {k | 5*m + j < votes L k}

theorem threshold_exact (m j : ℕ) (hj : j < m) (hd : Fintype.card I = 8*m)
    {L : I → Record} {A : Record} {bad : I → Prop}
    (hs : count bad < m) (h : ∀ i, ¬bad i → L i = A) : threshold m j L = A := by
  ext k
  change 5*m + j < votes L k ↔ k ∈ A
  obtain ⟨p,q⟩ := vote_bounds h k
  constructor
  · intro hn
    by_contra hk
    have := q hk
    omega
  · intro hk
    have := p hk
    omega

theorem votes_one {L M : I → Record} (i : I) (h : ∀ j, j ≠ i → L j = M j) (k : ℕ) :
    votes L k ≤ votes M k + 1 := by
  have hsub : univ.filter (fun j => k ∈ L j) ⊆ insert i (univ.filter (fun j => k ∈ M j)) := by
    intro j hj
    by_cases he : j = i
    · exact mem_insert.mpr (.inl he)
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _, h j he ▸ (mem_filter.mp hj).2⟩))
  unfold votes
  exact (card_le_card hsub).trans (card_insert_le _ _)

def Wins (m : ℕ) (U : Set Record) (L : I → Record) :=
  (range m).filter (fun j => threshold m j L ∈ U)

/-- Among m equally likely choices the number of successes can increase
by at most one, simultaneously controlling every increasing event. -/
theorem shared_bound {L M : I → Record} (m : ℕ) {U : Set Record}
    (inc : ∀ ⦃P Q⦄, P ⊆ Q → P ∈ U → Q ∈ U)
    (i : I) (h : ∀ j, j ≠ i → L j = M j) :
    (Wins m U L).card ≤ (Wins m U M).card + 1 := by
  have hs : Wins m U L ⊆ insert 0 ((Wins m U M).image Nat.succ) := by
    intro j hj
    cases j with
    | zero => exact mem_insert.mpr (.inl rfl)
    | succ j =>
      obtain ⟨hj,hw⟩ := mem_filter.mp hj
      refine mem_insert.mpr (.inr (mem_image.mpr ⟨j, mem_filter.mpr
        ⟨mem_range.mpr (Nat.lt_of_succ_lt (mem_range.mp hj)), inc ?_ hw⟩,rfl⟩))
      intro k hk
      change 5*m + j.succ < votes L k at hk
      change 5*m + j < votes M k
      have := votes_one i h k
      omega
  exact (card_le_card hs).trans ((card_insert_le _ _).trans (Nat.add_le_add_right card_image_le _))

end
end RR.Transport

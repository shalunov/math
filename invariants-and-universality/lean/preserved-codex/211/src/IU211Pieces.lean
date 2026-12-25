import IU211Capture

/-! The disjoint differences and their exact least-support meaning. -/
open Set Function Filter MeasureTheory ProbabilityTheory Topology
open scoped ENNReal Topology Classical
noncomputable section
namespace InvariantsUniversality.RowCore
open InvariantsUniversality.RowPermutation

/-- Add every finite set to the requested collection. -/
def heads (Q : Set (Set ℕ)) := {S : Set ℕ | S.Finite ∨ S ∈ Q}

def piece (L : Filter Ω) (A : Family) (F : Window) (x : Ω) :=
  sectionList L A F x \ ⋃ E : Window, ⋃ (_ : E ⊂ F), sectionList L A E x

def Least (L : Filter Ω) (Q : Set (Set ℕ)) (A : Family) (x : Ω) (v : C) (F : Window) :=
  v ∈ sectionList L A F x ∧ ∀ S ∈ heads Q, v ∈ sectionList L A S x → (F : Set ℕ) ⊆ S

structure Splits (L : Filter Ω) (Q : Set (Set ℕ)) (A : Family) (x : Ω) : Prop where
  included : ∀ S ∈ heads Q, sectionList L A S x ⊆ A x
  mono : ∀ S ∈ heads Q, ∀ T ∈ heads Q, S ⊆ T → sectionList L A S x ⊆ sectionList L A T x
  meet_eq : ∀ S ∈ heads Q, ∀ T ∈ heads Q,
    sectionList L A S x ∩ sectionList L A T x = sectionList L A (S ∩ T) x
  least : ∀ v F, v ∈ piece L A F x ↔ Least L Q A x v F
  disjoint : Pairwise (Disjoint on fun F => piece L A F x)
  whole : A x = ⋃ F : Window, piece L A F x
  restricted : ∀ S ∈ heads Q,
    sectionList L A S x = ⋃ F : Window, ⋃ (_ : (F : Set ℕ) ⊆ S), piece L A F x

variable {L : Filter Ω} {Q : Set (Set ℕ)} {A : Family} {x : Ω} {v : C} {F E : Window}

lemma fin_head (Q : Set (Set ℕ)) (F : Window) : (F : Set ℕ) ∈ heads Q := Or.inl F.finite_toSet

lemma count_heads (c : Q.Countable) : (heads Q).Countable := by
  refine ((countable_range fun F : Window => (F : Set ℕ)).union c).mono ?_
  rintro S (h|h)
  · exact Or.inl ⟨h.toFinset,h.coe_toFinset⟩
  · exact Or.inr h

lemma piece_mem : v ∈ piece L A F x ↔
    v ∈ sectionList L A F x ∧ ∀ E : Window, E ⊂ F → v ∉ sectionList L A E x := by
  simp [piece]

lemma piece_dep (L : Filter Ω) (A : Family) (F : Window) : DependsOn (piece L A F) (↑F : Set ℕ) := by
  intro x y h
  ext v
  rw [piece_mem,piece_mem,sec_dep L A F h]
  have e (E : Window) (s : E ⊂ F) : sectionList L A E x = sectionList L A E y :=
    sec_dep L A E fun i hi => h i (s.1 hi)
  exact and_congr_right fun _ => forall_congr' fun E => forall_congr' fun s => by rw [e E s]

lemma exists_piece (h : ∃ F : Window, v ∈ sectionList L A F x) :
    ∃ F : Window, v ∈ piece L A F x := by
  have q : ∃ n : ℕ, ∃ F : Window, F.card = n ∧ v ∈ sectionList L A F x := by
    obtain ⟨F,hF⟩ := h
    exact ⟨_,F,rfl,hF⟩
  obtain ⟨F,hF,hv⟩ := Nat.find_spec q
  refine ⟨F,piece_mem.mpr ⟨hv,fun E s he => ?_⟩⟩
  exact (Finset.card_lt_card s).not_ge (hF.symm ▸ Nat.find_min' q ⟨E,rfl,he⟩)

lemma Least.unique (l : Least L Q A x v F) (r : Least L Q A x v E) : F = E :=
  Finset.Subset.antisymm (Finset.coe_subset.mp (l.2 _ (fin_head Q E) r.1))
    (Finset.coe_subset.mp (r.2 _ (fin_head Q F) l.1))

lemma split_of (cap : ∀ v ∈ A x, ∃ F : Window, v ∈ sectionList L A F x)
    (inc : ∀ S ∈ heads Q, sectionList L A S x ⊆ A x)
    (mon : ∀ S ∈ heads Q, ∀ T ∈ heads Q, S ⊆ T → sectionList L A S x ⊆ sectionList L A T x)
    (mt : ∀ S ∈ heads Q, ∀ T ∈ heads Q,
      sectionList L A S x ∩ sectionList L A T x = sectionList L A (S ∩ T) x) :
    Splits L Q A x := by
  have least (v F) : v ∈ piece L A F x ↔ Least L Q A x v F := by
    rw [piece_mem]
    refine and_congr_right fun h => ⟨?_,?_⟩
    · intro n S hs hv
      have g : v ∈ sectionList L A ((F : Set ℕ) ∩ S) x :=
        (mt _ (fin_head Q F) _ hs) ▸ (show v ∈ sectionList L A F x ∩
          sectionList L A S x from ⟨h,hv⟩)
      have fin := F.finite_toSet.inter_of_left S
      by_contra hn
      refine n fin.toFinset (Finset.coe_ssubset.mp ?_) (by rwa [fin.coe_toFinset])
      rw [fin.coe_toFinset]
      exact ⟨inter_subset_left,fun e => hn (e.trans inter_subset_right)⟩
    · exact fun l E s hv => s.2 (Finset.coe_subset.mp (l _ (fin_head Q E) hv))
  refine ⟨inc,mon,mt,least,?_,?_,?_⟩
  · intro F E ne
    exact Set.disjoint_left.mpr fun v h k =>
      ne (((least v F).mp h).unique ((least v E).mp k))
  · ext v
    rw [mem_iUnion]
    exact ⟨fun hv => exists_piece (cap v hv),fun ⟨F,h⟩ =>
      inc _ (fin_head Q F) (piece_mem.mp h).1⟩
  · intro S hs
    ext v
    simp only [mem_iUnion]
    constructor
    · intro hv
      obtain ⟨F,h⟩ := exists_piece (cap v (inc S hs hv))
      exact ⟨F,((least v F).mp h).2 S hs hv,h⟩
    · rintro ⟨F,s,h⟩
      exact mon _ (fin_head Q F) S hs s (piece_mem.mp h).1

end InvariantsUniversality.RowCore

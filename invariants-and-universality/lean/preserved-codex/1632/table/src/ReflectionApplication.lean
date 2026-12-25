import ElementaryReflection1632

/-! §16.3.2, lines 3203 and 3222–3223. The two-color estimate cited
from line 3148 is adapted from the supplied source to Index.piece.
The cardinality assumption is precisely the equality in (uni:part). -/
noncomputable section
namespace IU1632
open Cardinal
universe u
variable {B K : Type u} [CompleteBooleanAlgebra B]

namespace Index

open Classical in
private def binaryPart (a b : K) (q : B) (k : K) : B :=
  if k = a then q else if k = b then qᶜ else ⊥

private theorem firstPart (a b : K) (q : B) : binaryPart a b q a = q := by
  unfold binaryPart
  rw [ite_eq_left rfl]

private theorem secondPart {a b : K} (hab : a ≠ b) (q : B) :
    binaryPart a b q b = qᶜ := by
  unfold binaryPart
  rw [ite_eq_right hab.symm, ite_eq_left rfl]

private theorem otherPart {a b k : K} (ha : k ≠ a) (hb : k ≠ b) (q : B) :
    binaryPart a b q k = ⊥ := by
  unfold binaryPart
  rw [ite_eq_right ha, ite_eq_right hb]

private def binary {a b : K} (hab : a ≠ b) (q : B) : Index B K where
  piece := binaryPart a b q
  total := by
    apply top_unique
    calc
      ⊤ = q ⊔ qᶜ := sup_compl_eq_top.symm
      _ ≤ ⨆ k, binaryPart a b q k := sup_le
        (by simpa only [firstPart] using le_iSup (binaryPart a b q) a)
        (by simpa only [secondPart hab] using le_iSup (binaryPart a b q) b)
  apart := by
    intro x y hxy
    by_cases ha : x = a
    · subst x
      rw [firstPart]
      by_cases hy : y = b
      · subst y
        rw [secondPart hab]
        exact disjoint_compl_right
      · rw [otherPart hxy.symm hy]
        exact disjoint_bot_right
    · by_cases hb : x = b
      · subst x
        rw [secondPart hab]
        by_cases hy : y = a
        · subst y
          rw [firstPart]
          exact disjoint_compl_left
        · rw [otherPart hy hxy.symm]
          exact disjoint_bot_right
      · rw [otherPart ha hb]
        exact disjoint_bot_left

private theorem binary_injective {a b : K} (hab : a ≠ b) :
    Function.Injective (binary (B := B) hab) := by
  intro q r hqr
  have h := congrArg (fun z : Index B K => z.piece a) hqr
  change binaryPart a b q a = binaryPart a b r a at h
  simpa only [firstPart] using h

end Index

/-- The family condition always holds under the printed partition equality. -/
theorem familyOfPartitions [Infinite K] (p : B) (hn : #(Index B K) = #K) :
    Nonempty (Family K p) := by
  obtain ⟨a,b,hab⟩ := exists_pair_ne K
  have hB : #B ≤ #K :=
    (mk_le_of_injective (Index.binary_injective (B := B) hab)).trans_eq hn
  obtain ⟨hi, U, hu, hm⟩ := throughEachCondition p hn
  exact ⟨⟨{q : B // ⊥ < q ∧ q ≤ p}, hi.trans hB, U,
    fun i => (hu i).2.1, fun i => (hu i).2.2, hm⟩⟩

open FirstOrder FirstOrder.Language

/-- Proposition 16.3.2 in its four printed clauses. -/
theorem proposition1632 [Infinite K] {L : Language.{u,u}} {p : B}
    (hp : ⊥ < p) (hL : L.card ≤ #K) :
    (∀ H : Host L p, H.small K → (∃ U : Ultra B, U.holds p ∧ SmallQuotient K U) →
      ∃ (N : Type u) (_ : L.Structure N), Nonempty N ∧ #N ≤ #K ∧
        ∃ c : Index B H.X → N, H.Reflects p N c) ∧
    (∀ (τ : Type u) (H : τ → Host L p), (∀ t, (H t).small K) → Family K p →
      ∃ (J : Type u) (N : J → Type u) (_ : ∀ j, L.Structure (N j)),
        #J ≤ #K * #τ ∧ (∀ j, Nonempty (N j) ∧ #(N j) ≤ #K) ∧
        Descends H N ∧ Covers H N) ∧
    (∀ (τ : Type u) (H : τ → Host L p), (∀ t, (H t).small K) → Family K p →
      ∀ T : L.Theory, T.IsComplete → (∀ t, ∀ φ ∈ T, p ≤ (H t).sentence φ) →
      ∃ (N : τ → Type u) (_ : ∀ t, L.Structure (N t)),
        (∀ t, Nonempty (N t) ∧ (N t ⊨ T) ∧ #(N t) ≤ #K) ∧
        (∀ (t : τ) (q : B), ⊥ < q → q ≤ p →
          ∃ c : Index B (H t).X → N t, (H t).Reflects q (N t) c) ∧ Covers H N) ∧
    (#(Index B K) = #K → Nonempty (Family K p)) :=
  ⟨fun H hs h => elementaryReflection H hs h,
    fun _ H hs F => listReflection H hp hs F,
    fun _ H hs F _ ht hm => completeReflection H hp hs F hL ht hm,
    familyOfPartitions p⟩

end IU1632

#print axioms IU1632.familyOfPartitions
#print axioms IU1632.proposition1632

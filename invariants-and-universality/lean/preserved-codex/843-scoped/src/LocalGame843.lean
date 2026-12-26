import PrintedClassBoundingFull843

/-! A local transport for a single alternating game on the naturals.
Each round consists of the demand followed by a code for the report.
Neither the uniform bound nor determinacy for any other game is assumed. -/

open Set Function MeasureTheory
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests

namespace IU843.LocalGame

abbrev Play := ℕ → ℕ × ℕ

def past (z : Play) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | n + 1 => past z n ++ [z n]

/-- Full-history strategies. The second player also sees the current demand. -/
def Determined (P : Play → Prop) : Prop :=
  (∃ s : List (ℕ × ℕ) → ℕ, ∀ z : Play, (∀ n, (z n).1 = s (past z n)) → P z) ∨
  (∃ s : List (ℕ × ℕ) → ℕ → ℕ, ∀ z : Play,
    (∀ n, (z n).2 = s (past z n) (z n).1) → ¬ P z)

noncomputable def code : TreeReply ≃ ℕ := nonempty_equiv_of_countable.some

noncomputable def encode (H : SparseHistory) : List (ℕ × ℕ) :=
  H.map fun a => (a.1, code a.2)

noncomputable def decode (H : List (ℕ × ℕ)) : SparseHistory :=
  H.map fun a => (a.1, code.symm a.2)

private theorem decode_encode (H : SparseHistory) : decode (encode H) = H := by
  induction H with
  | nil => rfl
  | cons a H ih =>
    change (a.1, code.symm (code a.2)) :: decode (encode H) = a :: H
    rw [Equiv.symm_apply_apply, ih]

private theorem encode_step (H : SparseHistory) (d : ℕ) (a : TreeReply) :
    encode (historyStep H d a) = encode H ++ [(d, code a)] := by
  simp [encode, historyStep]

/-- I wins if II reports illegally or the legal reports fail the actual
sparse-tree objective. Every natural number is an allowed demand. -/
def payoff (G : Set NatWord → Prop) (z : Play) : Prop :=
  (∀ n, legalTreeReply (decode (past z n)) (z n).1 (code.symm (z n).2)) →
    ¬ Nonempty (SparseTreeSuccess G (fun n => decode (past z n)))

private theorem extendDemand (D : NatWord) (d : ℕ) :
    ∃ v : Baire, natPrefix v D.length = D ∧ v D.length = d := by
  let v : Baire := fun n => D[n]?.getD d
  refine ⟨v, ?_, by simp [v]⟩
  apply List.ext_getElem (natPrefix_len v D.length)
  intro i _ _
  simp [natPrefix, v]

/-- Only this payoff needs to be determined. -/
theorem transport (G : Set NatWord → Prop) (det : Determined (payoff G)) :
    SparseTreeGameDetermined G := by
  rcases det with ⟨s, hs⟩ | ⟨s, hs⟩
  · let σ : TreeI := fun H => s (encode H)
    refine Or.inl ⟨σ, ?_⟩
    intro w legal
    let z : Play := fun n => (σ (againstI σ w n), code (w n))
    have hp (n : ℕ) : past z n = encode (againstI σ w n) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [past, ih, againstI, encode_step]
    have win := hs z (fun n => by rw [hp])
    have hist : (fun n => decode (past z n)) = againstI σ w :=
      funext fun n => by rw [hp, decode_encode]
    unfold payoff at win
    rw [hist] at win
    apply win
    intro n
    simpa only [hp, decode_encode, z, Equiv.symm_apply_apply] using legal n
  · let σ : TreeII := fun H d => code.symm (s (encode H) d)
    have plays (v : Baire) :
        (∀ n, legalTreeReply (againstII σ v n) (v n) (σ (againstII σ v n) (v n))) ∧
        Nonempty (SparseTreeSuccess G (againstII σ v)) := by
      let z : Play := fun n => (v n, code (σ (againstII σ v n) (v n)))
      have hp (n : ℕ) : past z n = encode (againstII σ v n) := by
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [past, ih]
          unfold againstII
          rw [natPrefix_append, expectedII_append, encode_step]
          rfl
      have win := hs z (fun n => by
        rw [hp]
        exact code.apply_symm_apply _)
      have hist : (fun n => decode (past z n)) = againstII σ v :=
        funext fun n => by rw [hp, decode_encode]
      unfold payoff at win
      rw [hist, not_imp, not_not] at win
      exact ⟨fun n => by simpa only [hp, decode_encode, z, Equiv.symm_apply_apply] using win.1 n, win.2⟩
    refine Or.inr ⟨σ, ?_, fun v => (plays v).2⟩
    intro D d
    obtain ⟨v, hv, hd⟩ := extendDemand D d
    simpa only [againstII, hv, hd] using (plays v).1 D.length

end IU843.LocalGame

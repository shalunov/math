import IUMarkedPositiveIdealTypesStock

namespace InvariantsUniversality.MarkedFreeze

open Set Function MeasureTheory
open MarkedRoster (Base HeadT T sameBase)

-- The finite row blocks of 9.4.1(iv). Each row has its own finite exception set.
private theorem finite_block_read {K : Type} [Finite K] (e : K × ℕ ≃ ℕ) (a b : Base) :
    HeadT a b ↔ ∀ i, HeadT (readBlocks e a i) (readBlocks e b i) := by
  simp only [headT_finite]
  constructor
  · rintro ⟨hR,hD⟩ i
    refine ⟨fun j => hR (e (i,j)), ?_⟩
    exact hD.preimage (show InjOn (fun j => e (i,j)) _ from
      fun _ _ _ _ h => congrArg Prod.snd (e.injective h))
  · intro h
    refine ⟨?_, ?_⟩
    · intro k
      obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective k
      exact (h i).1 j
    · apply (Set.finite_iUnion (fun i => (h i).2.image (fun j => e (i,j)))).subset
      intro k hk
      obtain ⟨⟨i,j⟩,rfl⟩ := e.surjective k
      exact mem_iUnion.mpr ⟨i, j, hk, rfl⟩

/-- The positive finite powers in Theorem 9.4.1(iv), with the displayed head marking. -/
theorem marked_finite_powers (n : ℕ) (hn : 0 < n) :
    BorelRed (fun a b : Fin n → Base => ∀ i, HeadT (a i) (b i)) HeadT.r ∧
    BorelRed HeadT.r (fun a b : Fin n → Base => ∀ i, HeadT (a i) (b i)) := by
  let : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨e⟩ : Nonempty (Fin n × ℕ ≃ ℕ) := nonempty_equiv_of_countable
  refine ⟨⟨writeBlocks e, writeBlocks_measurable e, ?_⟩,
    ⟨readBlocks e, readBlocks_measurable e, finite_block_read e⟩⟩
  intro a b
  rw [finite_block_read e, read_writeBlocks, read_writeBlocks]

/-- The countable power in 9.4.1(iv) is strictly larger, by the product obstruction. -/
theorem marked_countable_power_strict :
    BorelRed HeadT.r (fun a b : ℕ → Base => ∀ i, HeadT (a i) (b i)) ∧
    ¬ BorelRed (fun a b : ℕ → Base => ∀ i, HeadT (a i) (b i)) HeadT.r := by
  constructor
  · exact ⟨fun a _ => a, measurable_pi_iff.mpr (fun _ => measurable_id),
      fun _ _ => ⟨fun h _ => h, fun h => h 0⟩⟩
  · intro h
    exact marked_power_not_eOneThree
      (((headPower_markedPower (K := ℕ)).2.trans h).trans
        (head_marked_bireduction.1.trans marked_to_eOneThree))

end InvariantsUniversality.MarkedFreeze

#print axioms InvariantsUniversality.MarkedFreeze.marked_finite_powers
#print axioms InvariantsUniversality.MarkedFreeze.marked_countable_power_strict

import IU1853BadMonotonicity

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

/-- Keep the root and then use precisely the selected original levels. -/
def sampled (a n : ℕ → ℕ) : ℕ → ℕ
  | 0 => a 0
  | p+1 => a (n p)

theorem sampled_strict {a n : ℕ → ℕ} (ha : StrictMono a) (hn : StrictMono n)
    (h0 : 0 < n 0) : StrictMono (sampled a n) := by
  apply strictMono_nat_of_lt_succ
  intro p
  cases p with
  | zero => exact ha h0
  | succ p => exact ha (hn (Nat.lt_succ_self p))

/-- Extend the given roots to the target level. Complete each factor
outside those narrower cones, then use the section at the target
level to force a hit inside the original factors. -/
theorem complete_to_level {ι : Type} {a : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}
    {y : BinNode} {k m : ℕ} {r : ι → BinNode} {M : ι → Set BinNode}
    (hkm : a k ≤ a m) (hr : ∀ i, (r i).length ≤ a k) (hM : Covers a m M)
    (hHit : ∀ B : ι → Set BinNode, (∀ i, B i ⊆ M i) → Covers a m B → Hits a P k y B)
    (N : ι → Set BinNode) (hN : ∀ i,N i ⊆ M i) (hCov : CoversAbove a m r N) :
    ∃ z, InProduct N z ∧ P z y := by
  let s (i : ι) := padLevel (a k) (r i)
  have hs : s ∈ vectorLevel a k := fun i => padLevel_length (hr i)
  let B (i : ι) := {z ∈ M i | s i <+: z → z ∈ N i}
  have hBM (i : ι) : B i ⊆ M i := fun _ hz => hz.1
  have hB : Covers a m B := by
    intro i u hu
    by_cases hsu : s i <+: u
    · obtain ⟨z,hz,huz⟩ := hCov i u hu ((padLevel_prefix _ _).trans hsu)
      exact ⟨z,⟨hN i hz,fun _ => hz⟩,huz⟩
    · obtain ⟨z,hz,huz⟩ := hM i u hu
      refine ⟨z,⟨hz,fun hsz => ?_⟩,huz⟩
      apply False.elim
      apply hsu
      apply List.prefix_of_prefix_length_le hsz huz
      rw [hs i,hu]
      exact hkm
  obtain ⟨z,hz,hExt,hP⟩ := hHit B hBM hB s hs
  exact ⟨z,fun i => (hz i).2 (hExt i),hP⟩

theorem completed_hits {ι : Type} {a n : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}
    {y : BinNode} {p : ℕ} {r : ι → BinNode} {M : ι → Set BinNode}
    (ha : StrictMono a) (hn : StrictMono n)
    (hr : ∀ i, (r i).length ≤ a (n p)) (hM : Covers a (n (p+1)) M)
    (hHit : ∀ B : ι → Set BinNode, (∀ i, B i ⊆ M i) → Covers a (n (p+1)) B →
      Hits a P (n p) y B)
    (N : ι → Set BinNode) (hN : ∀ i, N i ⊆ M i)
    (hCov : CoversAbove a (n (p+1)) r N) :
    ∃ z, InProduct N z ∧ P z y :=
  complete_to_level (ha (hn (Nat.lt_succ_self p))).le hr hM hHit N hN hCov

/-- The successor case of the sampled density test. -/
theorem sampled_hits {ι : Type} {a n : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}
    {y : BinNode} {p : ℕ} {r : ι → BinNode} {M : ι → Set BinNode}
    (ha : StrictMono a) (h0 : a 0 = 0) (hn : StrictMono n) (hk : 0 < n 0)
    (hr : ∀ i, (r i).length ≤ sampled a n p) (hM : Covers a (n (p+1)) M)
    (hHit : ∀ B : ι → Set BinNode, (∀ i, B i ⊆ M i) → Covers a (n (p+1)) B →
      Hits a P (n p) y B)
    (N : ι → Set BinNode) (hN : ∀ i, N i ⊆ M i)
    (hCov : CoversAbove (sampled a n) (p+2) r N) :
    ∃ z, InProduct N z ∧ P z y := by
  have hle : sampled a n p ≤ a (n p) := by
    cases p with
    | zero => exact h0.trans_le (Nat.zero_le _)
    | succ p => exact (sampled_strict ha hn hk (Nat.lt_succ_self (p+1))).le
  exact completed_hits ha hn (fun i => (hr i).trans hle) hM hHit N hN hCov

#print axioms sampled_strict
#print axioms complete_to_level
#print axioms completed_hits
#print axioms sampled_hits

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL

import IU1853SectionSequence
import IU1853SampledMatrix
import IU1853SampledTransfer

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type} {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}

/-- The exact conclusion of 3.16. -/
def SectionGoal (a b : ℕ → ℕ) (P : (ι → BinNode) → BinNode → Prop)
    (k : ℕ) (t : BinNode) : Prop :=
  ∃ y, InTree b y ∧ t <+: y ∧ ∃ l, Tall b y l ∧
    ∃ M, OnLevel a l M ∧ Covers a k M ∧ ∀ z, InProduct M z → P z y

/-- Retain the root, then read the sampled tree starting at n₁.
At its first split a negative matrix must dominate depth n₁, so
(4) applies with p = 0. Positive coverage there implies coverage at k. -/
def splitSchedule (a n : ℕ → ℕ) := sampled a (fun j => n (j+1))

theorem splitSchedule_strict {n : ℕ → ℕ} (ha : StrictMono a) (hn : StrictMono n) :
    StrictMono (splitSchedule a n) :=
  sampled_strict ha (fun _ _ h => hn (Nat.succ_lt_succ h)) (hn.id_le 1)

theorem splitSchedule_level (a n : ℕ → ℕ) {l : ℕ} (hl : 0 < l) :
    splitSchedule a n l = a (n l) := by
  cases l with
  | zero => exact False.elim (Nat.lt_irrefl _ hl)
  | succ j => rfl

/-- A failure on the original trees would defeat every finite test
on this sampled tree. No infinite partition premise is used. -/
theorem section_failure_excludes_split (ha : StrictMono a) (hb : StrictMono b)
    {k : ℕ} {t : BinNode} {n : ℕ → ℕ} {X : ℕ → Set BinNode}
    (hs : SectionSequence a b P k t n X) (hf : ¬ SectionGoal a b P k t)
    (l : ℕ) (hl : 2 ≤ l) : ¬ FiniteSplit ι (splitSchedule a n) l := by
  classical
  intro hsplit
  obtain ⟨hn0,hn,hX0,hanti,hd,hsec⟩ := hs
  obtain ⟨v,hv,hden⟩ := (hd l).2
  obtain ⟨y,hy,_⟩ := hden v hv List.prefix_rfl
  have hyt : InTree b y ∧ t <+: y := by
    have h0 := hanti (Nat.zero_le l) hy
    rw [hX0] at h0
    exact h0
  obtain ⟨j,hj⟩ := hyt.1
  let L := max l (j+1)
  have hle : l ≤ L := le_max_left _ _
  have hTall : Tall b y (n L) :=
    hj.trans_lt (hb ((Nat.lt_succ_self _).trans_le ((le_max_right l _).trans (hn.id_le L))))
  obtain ⟨M,hM,hcov,_hinj,_hlev,_hproj⟩ := sampled_matrix (ι := ι) ha hn hle
  have hsCov : Covers (splitSchedule a n) l M := by
    intro i u hu
    rw [splitSchedule_level a n (by omega : 0 < l)] at hu
    exact hcov i u hu
  let c (z : ι → BinNode) : Bool := if P z y then false else true
  rcases hsplit M hsCov c with ⟨N,hsub,hN,hpos⟩ | ⟨p,hp,r,hr,N,hsub,hN,hneg⟩
  · apply hf
    have hn1 : Covers a (n 1) N := hN
    refine ⟨y,hyt.1,hyt.2,n L,hTall,N,fun i z hz => hM i z (hsub i hz),
      hn1.mono ha (hn0.symm.trans_le (hn.monotone (Nat.zero_le _))),?_⟩
    intro z hz
    by_contra h
    simpa only [c,if_neg h,Bool.true_eq_false] using hpos z hz
  · have hr' (i : ι) : (r i).length ≤ a (n p) := by
      rw [hr i]
      cases p with
      | zero => exact ha.monotone (Nat.zero_le _)
      | succ p => exact le_rfl
    have hcov' := hcov.mono ha (hn.monotone (show p+1 ≤ l from hp))
    have hhit (B : ι → Set BinNode) (hB : ∀ i, B i ⊆ M i) (hC : Covers a (n (p+1)) B) :
        Hits a P (n p) y B :=
      hsec p y (hanti hp hy) (n L) (hn.monotone (Nat.le_trans hp hle)) hTall B
        (fun i z hz => hM i z (hB i hz)) hC
    obtain ⟨z,hz,hP⟩ := completed_hits ha hn hr' hcov' hhit N hsub hN
    simpa only [c,if_pos hP,Bool.false_eq_true] using hneg z hz

#print axioms splitSchedule_strict
#print axioms splitSchedule_level
#print axioms section_failure_excludes_split

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL

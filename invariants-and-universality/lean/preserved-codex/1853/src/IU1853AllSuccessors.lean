import IU1853MatrixSplice
import IU1853ConeDensity
import IU1853BadMonotonicity

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type} {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}

/-- Finite induction in Lemma 3.15. For the next section take a new
avoiding matrix beyond the current level, then prune its factors to
descendants of the old matrix before retaining the earlier sections. -/
theorem splice_finite_successors (ha : StrictMono a) (hb : StrictMono b)
    (hp : Normalized a b P) {r : ι → BinNode} (k : ℕ) {U : Set BinNode} (hf : U.Finite)
    (hw : ∀ u ∈ U, ∀ n : ℕ, ∃ y, InTree b y ∧ u <+: y ∧ Avoid a P (Tall b) n r y) :
    ∃ (L : ℕ) (M : ι → Set BinNode) (Y : Set BinNode), k ≤ L ∧ OnLevel a L M ∧
      CoversAbove a k r M ∧ (∀ y ∈ Y, InTree b y ∧ Tall b y L) ∧
      (∀ u ∈ U, ∃ y ∈ Y, u <+: y) ∧ ∀ y ∈ Y, ∀ z, InProduct M z → ¬ P z y := by
  induction U, hf using Set.Finite.induction_on with
  | empty =>
    refine ⟨k,fun _ => {v | v.length = a k},∅,le_rfl,fun _ _ h => h,?_,?_,?_,?_⟩
    · exact fun _ u hu _ => ⟨u,hu,List.prefix_rfl⟩
    · exact fun _ h => (notMem_empty _ h).elim
    · exact fun _ h => (notMem_empty _ h).elim
    · exact fun _ h => (notMem_empty _ h).elim
  | @insert u U _ _ ih =>
    obtain ⟨L,M,Y,hk,hl,hm,hY,hU,havoid⟩ :=
      ih (fun v hv => hw v (mem_insert_of_mem _ hv))
    obtain ⟨y,hy,huy,L',hL',ht,M',hl',hm',hnew⟩ := hw u (mem_insert _ _) (L+1)
    have hle : L ≤ L' := (Nat.le_succ L).trans hL'
    obtain ⟨N,hn,hc,hs,hprev⟩ :=
      matrix_splice ha hb hp hl hm hl' (hm'.mono ha (Nat.le_succ L)) hle hY havoid
    refine ⟨L',N,insert y Y,hk.trans hle,hn,hc,?_,?_,?_⟩
    · rintro v (rfl | hv)
      · exact ⟨hy,ht⟩
      · obtain ⟨hv',htv⟩ := hY v hv
        exact ⟨hv',lt_of_lt_of_le htv (hb.monotone hle)⟩
    · rintro v (rfl | hv)
      · exact ⟨y,mem_insert _ _,huy⟩
      · obtain ⟨w,hw',hvw⟩ := hU v hv
        exact ⟨w,mem_insert_of_mem _ hw',hvw⟩
    · rintro v (rfl | hv) z hz
      · exact hnew z (fun i => hs i (hz i))
      · exact hprev v hv z hz

/-- All successors at the next selected level are covered by one
set of sections avoided on one level matrix. -/
theorem splice_successors (ha : StrictMono a) (hb : StrictMono b) (hp : Normalized a b P)
    {r : ι → BinNode} {l : ℕ} {t : BinNode}
    (hw : ∀ u : BinNode, u.length = b (l+1) → t <+: u → ∀ n : ℕ,
      ∃ y, InTree b y ∧ u <+: y ∧ Avoid a P (Tall b) n r y) :
    ∃ (L : ℕ) (M : ι → Set BinNode) (Y : Set BinNode), l+1 ≤ L ∧ OnLevel a L M ∧
      CoversAbove a (l+1) r M ∧ (∀ y ∈ Y, InTree b y ∧ Tall b y L) ∧
      (∀ u : BinNode, u.length = b (l+1) → t <+: u → ∃ y ∈ Y, u <+: y) ∧
      ∀ y ∈ Y, ∀ z, InProduct M z → ¬ P z y := by
  obtain ⟨L,M,Y,hk,hl,hm,hY,hU,havoid⟩ :=
    splice_finite_successors ha hb hp (r := r) (l+1) (successors_finite b l t)
      (fun u hu => hw u hu.1 hu.2)
  exact ⟨L,M,Y,hk,hl,hm,hY,fun u hu htu => hU u ⟨hu,htu⟩,havoid⟩

#print axioms splice_finite_successors
#print axioms splice_successors

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL

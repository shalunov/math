import IU1853CarrierHDHL

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type} {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}

/-- Process a finite part of the first level in the last coordinate.
Each new section starts at the current height. Pruning its matrix to
extensions of the previous one preserves all earlier positive sections. -/
theorem positive_finite_assembly (ha : StrictMono a) (hb : StrictMono b)
    (hp : Normalized a b P) (hgoal : ∀ k : ℕ, ∀ t, InTree b t → SectionGoal a b P k t)
    {U : Set BinNode} (hf : U.Finite) (hu : ∀ u ∈ U, u.length = b 1) :
    ∃ (L : ℕ) (M : ι → Set BinNode) (Y : Set BinNode), 1 ≤ L ∧ OnLevel a L M ∧
      Covers a 1 M ∧ (∀ y ∈ Y, InTree b y ∧ Tall b y L) ∧
      (∀ u ∈ U, ∃ y ∈ Y, u <+: y) ∧ ∀ y ∈ Y, ∀ z, InProduct M z → P z y := by
  induction U, hf using Set.Finite.induction_on with
  | empty =>
    refine ⟨1,fun _ => {v | v.length = a 1},∅,le_rfl,fun _ _ h => h,?_,?_,?_,?_⟩
    · exact fun _ u h => ⟨u,h,List.prefix_rfl⟩
    · exact fun _ h => (notMem_empty _ h).elim
    · exact fun _ h => (notMem_empty _ h).elim
    · exact fun _ h => (notMem_empty _ h).elim
  | @insert u U _ _ ih =>
    obtain ⟨L,M,Y,hL,hl,hm,hY,hU,hpos⟩ := ih (fun v hv => hu v (mem_insert_of_mem _ hv))
    have hpad : (padLevel (b L) u).length = b L :=
      padLevel_length ((hu u (mem_insert _ _)).trans_le (hb.monotone hL))
    obtain ⟨y,hy,hpy,L',ht,M',hl',hm',hnew⟩ := hgoal L _ ⟨L,hpad⟩
    have hle : L ≤ L' := (hb.lt_iff_lt.1 ((hpad.symm.trans_le hpy.length_le).trans_lt ht)).le
    obtain ⟨N,hn,hc,hs,hprev⟩ :=
      matrix_splice_positive ha hb hp (r := fun _ => []) (k := 1)
        hl (fun i x hx _ => hm i x hx) hl' (fun i x hx _ => hm' i x hx) hle hY hpos
    refine ⟨L',N,insert y Y,hL.trans hle,hn,fun i x hx => hc i x hx List.nil_prefix,?_,?_,?_⟩
    · rintro v (rfl | hv)
      · exact ⟨hy,ht⟩
      · obtain ⟨hv',htv⟩ := hY v hv
        exact ⟨hv',lt_of_lt_of_le htv (hb.monotone hle)⟩
    · rintro v (rfl | hv)
      · exact ⟨y,mem_insert _ _,(padLevel_prefix _ _).trans hpy⟩
      · obtain ⟨w,hw,hvw⟩ := hU v hv
        exact ⟨w,mem_insert_of_mem _ hw,hvw⟩
    · rintro v (rfl | hv) z hz
      · exact hnew z (fun i => hs i (hz i))
      · exact hprev v hv z hz

/-- Todorcevic, Theorem 3.2, final positive assembly at (5). Every
first-level node of the last tree is represented, and the same matrix
on the other trees works in all of the selected sections. -/
theorem positive_assembly (ha : StrictMono a) (hb : StrictMono b)
    (hp : Normalized a b P) (hgoal : ∀ k : ℕ, ∀ t, InTree b t → SectionGoal a b P k t) :
    ∃ (M : ι → Set BinNode) (Y : Set BinNode), OnTree a M ∧ Covers a 1 M ∧ (∀ y ∈ Y, InTree b y) ∧
      (∀ u : BinNode, u.length = b 1 → ∃ y ∈ Y, u <+: y) ∧
      ∀ y ∈ Y, ∀ z, InProduct M z → P z y := by
  obtain ⟨_,M,Y,_,hl,hm,hY,hU,hpos⟩ :=
    positive_finite_assembly ha hb hp hgoal (List.finite_length_eq Bool (b 1)) (fun _ h => h)
  exact ⟨M,Y,hl.onTree,hm,fun y hy => (hY y hy).1,hU,hpos⟩

#print axioms positive_finite_assembly
#print axioms positive_assembly

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL

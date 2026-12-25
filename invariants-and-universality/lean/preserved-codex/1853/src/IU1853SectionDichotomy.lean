import IU1853MinimalFrontier
import IU1853AllSuccessors

open Set Function

namespace InvariantsUniversality.Return.CountableSeparation.Milliken.HL

variable {ι : Type} {a b : ℕ → ℕ} {P : (ι → BinNode) → BinNode → Prop}

/-- No somewhere dense matrix in the complement. Both schedules are
used, and the representatives need not have equal heights. -/
def NoAvoidProduct (a b : ℕ → ℕ) (P : (ι → BinNode) → BinNode → Prop) : Prop :=
  ∀ (d : ℕ) (r : ι → BinNode) (t : BinNode),
    (∀ i, ∃ j < d, (r i).length = a j) → (∃ j < d, t.length = b j) →
    ∀ (M : ι → Set BinNode) (Y : Set BinNode),
      (∀ i, ∀ x ∈ M i, InTree a x) → (∀ y ∈ Y, InTree b y) →
      CoversAbove a d r M →
      (∀ u : BinNode,u.length = b d → t <+: u → ∃ y ∈ Y,u <+: y) →
      ∃ z y, InProduct M z ∧ y ∈ Y ∧ P z y

/-- The full successor argument of (2)–(3) for matrices above their
sections. This is the range on which (*) gives the needed read. -/
theorem section_above [Finite ι] (ha : StrictMono a) (hb : StrictMono b)
    (hp : Normalized a b P) (hno : NoAvoidProduct a b P)
    (k : ℕ) {X : Set BinNode} (hx : Somewhere b X) :
    SectionConclusion a b P (Tall b) k X := by
  by_contra hfail
  obtain ⟨_,_,⟨r,hr⟩,hd,_,_,Y,_,hs,_,l,hl,t,ht,_,_,hpers⟩ :=
    persistent_frontier ha hb hx hfail
  have hw : ∀ u : BinNode, u.length = b (l+1) → t <+: u → ∀ n : ℕ,
      ∃ y, InTree b y ∧ u <+: y ∧ Avoid a P (Tall b) n r y := by
    intro u hu htu n
    obtain ⟨y,⟨hy,_,hav⟩,huy⟩ := hpers r hr n u ⟨_,hu⟩ htu
    exact ⟨y,hs.1 y hy,huy,hav⟩
  obtain ⟨L,M,W,_,hL,hm,hW,hU,havoid⟩ := splice_successors ha hb hp hw
  obtain ⟨z,y,hz,hy,hP⟩ :=
    hno (l+1) r t (fun i => ⟨k,Nat.lt_succ_of_le hl,hd hr i⟩) ⟨l,Nat.lt_succ_self _,ht⟩ M W
      (fun i x h => ⟨L,hL i x h⟩) (fun y h => (hW y h).1) hm hU
  exact havoid y hy z hz hP

/-- At all sufficiently late depths any residual failure of the
unrestricted assertion is witnessed densely, solely at heights where
(*) does not apply. The last quantifier tests every offending matrix. -/
theorem short_section_obstruction [Finite ι] (ha : StrictMono a) (hb : StrictMono b)
    (hp : Normalized a b P) (hno : NoAvoidProduct a b P)
    {k : ℕ} {X : Set BinNode} (hx : Somewhere b X)
    (hf : ¬ SectionConclusion a b P (fun _ _ => True) k X) :
    ∃ n₀ : ℕ, ∃ Y ⊆ X, Somewhere b Y ∧ ∃ t, InTree b t ∧
      ∀ n ≥ n₀, DenseAbove b {y | y ∈ Y ∧ Bad a P (fun _ _ => True) k n y ∧
        ∀ l ≥ n, ∀ M, OnLevel a l M → Covers a n M → ¬ Hits a P k y M → b l ≤ y.length} t := by
  obtain ⟨n₀,Y,hy,hs,hgood⟩ := section_above ha hb hp hno k hx
  obtain ⟨t,ht,hden⟩ := hs.2
  refine ⟨n₀,Y,hy,hs,t,ht,?_⟩
  intro n hn u hu htu
  obtain ⟨y,⟨hy',hbad⟩,huy⟩ := failure_bad_dense hf hy hs.1 hden n u hu htu
  refine ⟨y,⟨hy',hbad,?_⟩,huy⟩
  intro l hl M hL hm hfail
  exact le_of_not_gt fun h => hgood y hy' ⟨l,hn.trans hl,h,M,hL,hm.mono ha hn,hfail⟩

#print axioms section_above
#print axioms short_section_obstruction

end InvariantsUniversality.Return.CountableSeparation.Milliken.HL

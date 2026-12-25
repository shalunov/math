import IU1853AnalyticPair
import IU1853Separators
import IU1852ActualCoherentBaireBranches

open Set Function
open scoped Topology

namespace InvariantsUniversality.Return.CountableSeparation
namespace PairReader

variable {N : Type*} {I : PrintedIdeal N} (R : PairReader I)

/-- Each piece of (*) is read by the union of its left sets.
Conversely every fixed separator yields such a piece. -/
def Covered (D : Set BaireCode) : Prop :=
  ∃ C : ℕ → Set N, ∀ z ∈ D, ∃ k, bitSubset (R.bits false z) ⊆ C k ∧
    Disjoint (bitSubset (R.bits true z)) (C k)

theorem covered_of_countable {D : Set BaireCode} {ι : Type*} [Countable ι]
    (C : ι → Set N) (h : ∀ z ∈ D, ∃ i, bitSubset (R.bits false z) ⊆ C i ∧
      Disjoint (bitSubset (R.bits true z)) (C i)) : R.Covered D := by
  classical
  obtain ⟨e,he⟩ := exists_surjective_nat (Option ι)
  refine ⟨fun n => (Option.map C (e n)).getD ∅,?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := h z hz
  obtain ⟨n,hn⟩ := he (some i)
  exact ⟨n,by simpa only [hn,Option.map_some,Option.getD_some] using hi⟩

theorem covered_univ_implies_separation [Countable N] (hF : IsFrechet I)
    (h : R.Covered univ) : IsCountablySeparated I := by
  obtain ⟨C,hC⟩ := h
  apply separation_of_disjoint_readers I hF C
  intro A ha B hb hd
  obtain ⟨z,hz,hz'⟩ := R.onto A ha B hb hd
  rw [← hz,← hz']
  exact hC z (mem_univ _)

def live (D : Set BaireCode) : Set BaireCode :=
  D \ ⋃ s : {s : BaireWord // R.Covered s.cylinder}, s.val.cylinder

/-- Claim 1. Only countably many source cylinders are discarded. -/
theorem live_not_covered {D : Set BaireCode} (hD : ¬ R.Covered D) :
    ¬ R.Covered (R.live D) := by
  classical
  rintro ⟨C,hC⟩
  let S := {s : BaireWord // R.Covered s.cylinder}
  choose F hF using (fun s : S => s.property)
  let U : Option S × ℕ → Set N := fun (o,k) =>
    (o.map fun s => F s k).getD (C k)
  apply hD
  apply R.covered_of_countable U
  intro z hz
  by_cases hx : z ∈ ⋃ s : S, s.val.cylinder
  · obtain ⟨s,hs⟩ := mem_iUnion.1 hx
    obtain ⟨k,hk⟩ := hF s z hs
    exact ⟨(some s,k),hk⟩
  · obtain ⟨k,hk⟩ := hC z ⟨hz,hx⟩
    exact ⟨(none,k),hk⟩

/-- Claim 2. If all cross-intersections are trapped in F, the union
of left sets outside F plus the individual finite traces separates. -/
theorem fresh_cross [Countable N] {D : Set BaireCode} (hD : ¬ R.Covered D)
    (F : Set N) (hF : F.Finite) :
    ∃ k ∉ F, ∀ i, ∃ z ∈ R.live D, R.bits i z k = true := by
  classical
  by_contra hn
  let L := ⋃ z ∈ R.live D, bitSubset (R.bits false z)
  apply R.live_not_covered hD
  apply R.covered_of_countable (fun E : Finset N => (L \ F) ∪ (E : Set N))
  intro z hz
  have hfin : (bitSubset (R.bits false z) ∩ F).Finite := hF.subset inter_subset_right
  refine ⟨hfin.toFinset,?_,?_⟩
  · intro k hk
    by_cases h : k ∈ F
    · exact Or.inr (hfin.mem_toFinset.2 ⟨hk,h⟩)
    · exact Or.inl ⟨mem_iUnion.2 ⟨z,mem_iUnion.2 ⟨hz,hk⟩⟩,h⟩
  · apply Set.disjoint_left.2
    intro k hk hm
    rcases hm with ⟨hL,hout⟩ | htr
    · obtain ⟨w,hw⟩ := mem_iUnion.1 hL
      obtain ⟨hw',hwk⟩ := mem_iUnion.1 hw
      apply hn
      refine ⟨k,hout,?_⟩
      intro i
      cases i
      · exact ⟨w,hw',hwk⟩
      · exact ⟨z,hz,hk⟩
    · exact Set.disjoint_left.1 (R.apart z) (hfin.mem_toFinset.1 htr).1 hk

abbrev Node := {s : BaireWord // ¬ R.Covered s.cylinder}

def Splits (s : R.Node) (k : N) (c : Bool → R.Node) : Prop :=
  ∀ i, s.val.1 < (c i).val.1 ∧ (c i).val.cylinder ⊆ s.val.cylinder ∧
    ∀ z ∈ (c i).val.cylinder, R.bits i z k = true

/-- Claim 3. Both witnesses have live cylinders on which the new bit
is forced. The two cylinders are disjoint because each pair is disjoint. -/
theorem split_node [Countable N] (s : R.Node) (F : Set N) (hF : F.Finite) :
    ∃ k, k ∉ F ∧ ∃ c, R.Splits s k c := by
  obtain ⟨k,hk,h⟩ := R.fresh_cross s.property F hF
  have one (i : Bool) : ∃ t : R.Node, s.val.1 < t.val.1 ∧
      t.val.cylinder ⊆ s.val.cylinder ∧ ∀ z ∈ t.val.cylinder, R.bits i z k = true := by
    obtain ⟨z,hz,hzk⟩ := h i
    have hc : Continuous (fun y => R.bits i y k) := (continuous_apply k).comp (R.cont i)
    have ho := s.val.cylinder_isOpen.inter ((isOpen_discrete ({true} : Set Bool)).preimage hc)
    obtain ⟨n,hn,hsub⟩ := BaireWord.exists_take_subset_of_mem_nhds
      (ho.mem_nhds (show z ∈ _ from ⟨hz.1,hzk⟩)) (s.val.1+1)
    have hn' : ¬ R.Covered (BaireWord.take z n).cylinder :=
      fun he => hz.2 (mem_iUnion.2 ⟨⟨_,he⟩,BaireWord.self_mem_take z n⟩)
    exact ⟨⟨_,hn'⟩,hn,fun _ hy => (hsub hy).1,fun _ hy => (hsub hy).2⟩
  choose c hstep using one
  exact ⟨k,hk,c,hstep⟩

theorem split_disjoint {s : R.Node} {k : N} {c : Bool → R.Node}
    (hc : R.Splits s k c) :
    Disjoint (c false).val.cylinder (c true).val.cylinder :=
  Set.disjoint_left.2 fun z hz hz' => Set.disjoint_left.1 (R.apart z)
    (show k ∈ bitSubset (R.bits false z) from (hc false).2.2 z hz) ((hc true).2.2 z hz')

#print axioms live_not_covered
#print axioms fresh_cross
#print axioms split_node

end PairReader
end InvariantsUniversality.Return.CountableSeparation

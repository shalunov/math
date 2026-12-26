import IU311RepeatedSupport

open Set Function Filter Topology
open InvariantsUniversality.GregoryFragment
open IU311FiniteSymbols IU311MarkedBank IU311OrdinalReadout IU311Omit IU311BoardLaw
open IU311ActualSupport IU311UnaryBlocks IU311UnaryTests IU311RepeatedSymbols IU311RepeatedSupport
open scoped Classical IU311FiniteSymbols Topology

namespace IU311InfiniteBlocks

def singletonX (r : Cantor) : Xh := ⟨{r},countable_singleton r⟩

theorem fresh_real {S : Set Cantor} (hS : S.Countable) : ∃ r : Cantor, r ∉ S := by
  obtain ⟨q,rfl⟩ := exists_denote hS
  let u : Cantor := fun n => match q n with
    | none => false
    | some v => !v n
  refine ⟨u,?_⟩
  rintro ⟨n,h⟩
  have same : u n = !u n := congrArg (fun z : Option Cantor => match z with
    | none => false
    | some v => !v n) h
  exact (Bool.not_eq_self (u n)).mp same.symm

theorem disjoint_singleton_from_fresh {S : Set Cantor} {r : Cantor} (h : r ∉ S) :
    Disjoint S {r} := by
  rw [Set.disjoint_left]
  intro t ht e
  exact h ((mem_singleton_iff.mp e) ▸ ht)

variable {K : Type} {m : K → ℕ} {H : ∀ k, ListObservation (m k)}
  {U : ℕ → Set ValueList} {B : ActualThreeColumnBank U}

def Varies (B : ActualThreeColumnBank U) (H : ∀ k, ListObservation (m k))
    (k : K) (one : m k = 1) : Prop :=
  ∃ s t : Xh, answerOf (H := H) B k one s ≠ answerOf (H := H) B k one t

theorem answer_mono (bank : GoodBank m H B) (pos : ∀ k, 0 < m k)
    (k : K) (one : m k = 1) {s t : Xh} (le : s.val ⊆ t.val) :
    answerOf (H := H) B k one s ⊆ answerOf (H := H) B k one t := by
  intro w hw
  have r := unary_value_support bank pos k one ⟨s,hw⟩
  exact (r t).mpr (((r s).mp hw).trans le)

/-- In the real ordinary copy, either the unary map is constant or every
disjoint nonempty pair fails inclusion. Empty input is covered by the
literal support characterization, not discarded as exceptional. -/
theorem varying_disjoint_not_subset (bank : GoodBank m H B) (pos : ∀ k, 0 < m k)
    (uniform : UniformInclusion B H) (k : K) (one : m k = 1) (vary : Varies B H k one)
    (s t : Xh) (hs : s.val.Nonempty) (ht : t.val.Nonempty) (d : Disjoint s.val t.val) :
    ¬ answerOf (H := H) B k one s ⊆ answerOf (H := H) B k one t := by
  intro h
  let f := answerOf (H := H) B k one
  have same (x y : Xh) (hx : x.val.Nonempty) (hy : y.val.Nonempty) (hd : Disjoint x.val y.val) :
      f x = f y :=
    le_antisymm ((uniform k one s t x y hs ht hx hy d hd).mp h)
      ((uniform k one s t y x hs ht hy hx d hd.symm).mp h)
  have all (x y : Xh) (hx : x.val.Nonempty) (hy : y.val.Nonempty) : f x = f y := by
    obtain ⟨r,hr⟩ := fresh_real (x.property.union y.property)
    have dx : Disjoint x.val (singletonX r).val :=
      disjoint_singleton_from_fresh (fun k => hr (Or.inl k))
    have dy : Disjoint y.val (singletonX r).val :=
      disjoint_singleton_from_fresh (fun k => hr (Or.inr k))
    exact (same x (singletonX r) hx (singleton_nonempty _) dx).trans
      (same y (singletonX r) hy (singleton_nonempty _) dy).symm
  let a : Cantor := fun _ => false
  let b : Cantor := fun _ => true
  have ne : a ≠ b := fun e => Bool.noConfusion (congrFun e 0)
  let A := singletonX a
  let C := singletonX b
  have eqC : f A = f C := all A C (singleton_nonempty _) (singleton_nonempty _)
  have decisive (x : Xh) : f x = f A := by
    by_cases hx : x.val.Nonempty
    · exact all x A hx (singleton_nonempty _)
    · apply le_antisymm
      · exact answer_mono bank pos k one (by rw [not_nonempty_iff_eq_empty.mp hx]; exact empty_subset _)
      · intro w hw
        have hc : w ∈ f C := eqC ▸ hw
        have law := unary_value_support bank pos k one ⟨A,hw⟩
        have hA := (law A).mp hw
        have hC := (law C).mp hc
        apply (law x).mpr
        intro r hr
        exact (ne ((mem_singleton_iff.mp (hA hr)).symm.trans (mem_singleton_iff.mp (hC hr)))).elim
  obtain ⟨x,y,hxy⟩ := vary
  exact hxy ((decisive x).trans (decisive y).symm)

theorem single_symbol_gets_label (bank : GoodBank m H B) (pos : ∀ k, 0 < m k)
    (uniform : UniformInclusion B H) (k : K) (one : m k = 1) (vary : Varies B H k one)
    {r t : Cantor} (ne : r ≠ t) :
    ∃ w ∈ answerOf (H := H) B k one (singletonX r),
      intersectionSupport m H B w = ({r} : Set Cantor) := by
  have dis : Disjoint (singletonX r).val (singletonX t).val :=
    disjoint_singleton_from_fresh (fun ht => ne (mem_singleton_iff.mp ht).symm)
  obtain ⟨w,hw,no⟩ := not_subset.mp (varying_disjoint_not_subset bank pos uniform k one vary
    (singletonX r) (singletonX t) (singleton_nonempty _) (singleton_nonempty _) dis)
  refine ⟨w,hw,?_⟩
  have law := unary_value_support bank pos k one ⟨singletonX r,hw⟩
  have oneMember := (law (singletonX r)).mp hw
  apply le_antisymm oneMember
  intro x hx
  by_contra hn
  apply no
  apply (law (singletonX t)).mpr
  intro y hy
  have e : y = x := (mem_singleton_iff.mp (oneMember hy)).trans (mem_singleton_iff.mp hx).symm
  exact (hn (e ▸ hy)).elim

def RepeatedVaries (B : ActualThreeColumnBank U) (H : ∀ k, ListObservation (m k))
    (k : K) (one : m k = 1) : Prop :=
  ∃ s t : Xh, answerOf (H := H) B k one (repeatEmbedding s) ≠
    answerOf (H := H) B k one (repeatEmbedding t)

theorem repeated_label_exact_F (bank : GoodBank m H B) (pos : ∀ k, 0 < m k)
    (k : K) (one : m k = 1) (F : Finset Cantor) (i : ℕ) {w : Cantor}
    (hw : w ∈ answerOf (H := H) B k one (singletonX (symbol F i)))
    (old : intersectionSupport m H B w = ({symbol F i} : Set Cantor)) :
    w ∈ repeatBlock (H := H) (B := B) k one F := by
  let x : Xh := ⟨F,F.finite_toSet.countable⟩
  have em : repUnary (H := H) (B := B) k one x w := by
    apply (repUnary_agrees k one x w).mpr
    apply (unary_value_support bank pos k one ⟨_,hw⟩ _).mpr
    rw [old]
    apply singleton_subset_iff.mpr
    exact (symbol_mem x.val F i).mpr subset_rfl
  refine ⟨⟨x,em⟩,?_⟩
  ext r
  constructor
  · intro hr k' s hs
    have tag : symbol F i ∈ intersectionSupport m H B w := old.symm ▸ mem_singleton _
    obtain ⟨j,hj⟩ := mem_iUnion.mp (tag k' (s.trans repeatEmbedding) hs)
    exact mem_iUnion.mpr ⟨j,((symbol_mem (s j).val F i).mp hj) hr⟩
  · intro hr
    change r ∈ x.val
    rw [← unary_tupleUnion one x]
    exact hr k (unaryTuple one x) em

/-- Actual label infinitude, including the empty block. Different
genuinely independent symbols for the very same finite F force
different list labels, not merely infinitely many addresses. -/
theorem varying_every_block_infinite (bank : GoodBank m H B) (pos : ∀ k, 0 < m k)
    (uniform : UniformInclusion B H) (k : K) (one : m k = 1)
    (vary : RepeatedVaries B H k one) (F : Finset Cantor) :
    (repeatBlock (H := H) (B := B) k one F).Infinite := by
  obtain ⟨s,t,h⟩ := vary
  have varied : Varies B H k one := ⟨repeatEmbedding s,repeatEmbedding t,h⟩
  have oneLabel (i : ℕ) : ∃ w ∈ answerOf (H := H) B k one (singletonX (symbol F i)),
      intersectionSupport m H B w = ({symbol F i} : Set Cantor) := by
    apply single_symbol_gets_label bank pos uniform k one varied (t := symbol F (i+1))
    intro eq
    have e : (F,i) = (F,i+1) := symbol_injective eq
    exact (Nat.ne_of_lt (Nat.lt_succ_self i)) (Prod.mk.inj e).2
  choose w hw old using oneLabel
  have inj : Injective w := by
    intro a b eq
    have eo : intersectionSupport m H B (w a) = intersectionSupport m H B (w b) := congrArg _ eq
    have tagEq : ({symbol F a} : Set Cantor) = {symbol F b} := (old a).symm.trans (eo.trans (old b))
    have hh : symbol F a = symbol F b := mem_singleton_iff.mp (tagEq ▸ mem_singleton _)
    exact (Prod.mk.inj (show (F,a) = (F,b) from symbol_injective hh)).2
  apply (infinite_range_of_injective inj).mono
  rintro _ ⟨i,rfl⟩
  exact repeated_label_exact_F bank pos k one F i (hw i) (old i)

theorem repeated_block_countable (bank : GoodBank m H B) (pos : ∀ k, 0 < m k)
    (k : K) (one : m k = 1) (F : Finset Cantor) :
    (repeatBlock (H := H) (B := B) k one F).Countable := by
  let x : Xh := ⟨F,F.finite_toSet.countable⟩
  have count := ((H k).value ((unaryTuple one (repeatEmbedding x)).trans (embedding (remaining B 0)))).property
  apply count.mono
  intro w hw
  apply (repUnary_agrees k one x w).mp
  apply (repeated_unary_support bank pos k one hw.1 x).mpr
  rw [← hw.2]

end IU311InfiniteBlocks

#print axioms IU311InfiniteBlocks.varying_disjoint_not_subset
#print axioms IU311InfiniteBlocks.varying_every_block_infinite
#print axioms IU311InfiniteBlocks.repeated_block_countable

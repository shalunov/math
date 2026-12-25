import ChangingHost
import HostJump
import IUGregoryActualInjectiveFirstJumpOrderedTransfer
import Mathlib.Data.Nat.Pairing

namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment InvariantsUniversality.GregoryPairs
open scoped Classical
noncomputable section

universe u v i

/-- The actual second Friedman--Stanley jump: equality of countable
sets of countable sets of Cantor reals, allowing repeated entries. -/
abbrev printedSecondJump := hostJump rawRangeSetoid

private def flattenSecondJump (t : ℕ → ValueList) : ValueList :=
  fun n => t (Nat.unpair n).1 (Nat.unpair n).2

private theorem flattenSecondJump_measurable : Measurable flattenSecondJump :=
  measurable_pi_iff.mpr fun n =>
    (measurable_pi_apply (Nat.unpair n).2).comp (measurable_pi_apply (Nat.unpair n).1)

private theorem range_row_subset_flatten (t : ℕ → ValueList) (r : ℕ) :
    range (t r) ⊆ range (flattenSecondJump t) := by
  rintro _ ⟨n, rfl⟩
  exact ⟨Nat.pair r n, by simp only [flattenSecondJump, Nat.unpair_pair]⟩

private theorem flattenSecondJump_eq {s t : ℕ → ValueList}
    (h : printedSecondJump.r s t) :
    rawRangeSetoid.r (flattenSecondJump s) (flattenSecondJump t) := by
  change range (flattenSecondJump s) = range (flattenSecondJump t)
  have step (a b : ℕ → ValueList) (hle : ∀ n, ∃ k, rawRangeSetoid.r (a n) (b k)) :
      range (flattenSecondJump a) ⊆ range (flattenSecondJump b) := by
    rintro _ ⟨n, rfl⟩
    obtain ⟨k, hk⟩ := hle (Nat.unpair n).1
    have he : range (a (Nat.unpair n).1) = range (b k) := hk
    have hm : flattenSecondJump a n ∈ range (b k) := by
      rw [← he]
      exact mem_range_self (Nat.unpair n).2
    exact range_row_subset_flatten b k hm
  exact Subset.antisymm (step s t h.1) (step t s h.2)

private def localSecondJumpCode (p : ValueList) (t : ℕ → ValueList) : ValueList :=
  fun i n => decide (p n ∈ range (t i))

private theorem localSecondJumpCode_measurable (p : ValueList) :
    Measurable (localSecondJumpCode p) := by
  refine measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun n => ?_
  have hm : MeasurableSet {t : ℕ → ValueList | p n ∈ range (t i)} := by
    have he : {t : ℕ → ValueList | p n ∈ range (t i)} =
        ⋃ k : ℕ, {t : ℕ → ValueList | t i k = p n} := by
      ext t
      change (∃ k : ℕ, t i k = p n) ↔
        t ∈ ⋃ k : ℕ, {t : ℕ → ValueList | t i k = p n}
      simp only [mem_iUnion, mem_ofPred_eq]
    rw [he]
    exact MeasurableSet.iUnion fun k =>
      measurableSet_eq_fun ((measurable_pi_apply k).comp (measurable_pi_apply i)) measurable_const
  refine measurable_to_countable' fun b => ?_
  change MeasurableSet {t : ℕ → ValueList | localSecondJumpCode p t i n = b}
  cases b
  · simp only [localSecondJumpCode, decide_eq_false_iff_not]
    exact hm.compl
  · simpa only [localSecondJumpCode, decide_eq_true_eq] using hm

private theorem localSecondJumpCode_exact (p : ValueList) {s t : ℕ → ValueList}
    (hs : ∀ i, range (s i) ⊆ range p) (ht : ∀ i, range (t i) ⊆ range p) :
    printedSecondJump.r s t ↔ rawRangeSetoid.r (localSecondJumpCode p s) (localSecondJumpCode p t) := by
  have row (i j : ℕ) :
      rawRangeSetoid.r (s i) (t j) ↔ localSecondJumpCode p s i = localSecondJumpCode p t j := by
    change range (s i) = range (t j) ↔ _
    constructor
    · intro e
      funext n
      simp only [localSecondJumpCode, e]
    · intro e
      have bits (n : ℕ) : p n ∈ range (s i) ↔ p n ∈ range (t j) := by
        have h := congrFun e n
        exact ⟨fun a => of_decide_eq_true (h.symm.trans (decide_eq_true a)),
          fun b => of_decide_eq_true (h.trans (decide_eq_true b))⟩
      apply Subset.antisymm
      · intro a ha
        obtain ⟨n, hn⟩ := hs i ha
        rw [← hn] at ha ⊢
        exact (bits n).mp ha
      · intro a ha
        obtain ⟨n, hn⟩ := ht j ha
        rw [← hn] at ha ⊢
        exact (bits n).mpr ha
  constructor
  · intro h
    exact Subset.antisymm (by
      rintro _ ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := h.1 i
      exact ⟨j, ((row i j).mp hj).symm⟩) (by
      rintro _ ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := h.2 j
      exact ⟨i, (row i j).mp (rawRangeSetoid.symm hi)⟩)
  · intro h
    change range (localSecondJumpCode p s) = range (localSecondJumpCode p t) at h
    refine ⟨fun i => ?_, fun j => ?_⟩
    · have hi : localSecondJumpCode p s i ∈ range (localSecondJumpCode p t) := by
        rw [← h]
        exact mem_range_self i
      obtain ⟨j, hj⟩ := hi
      exact ⟨j, (row i j).mpr hj.symm⟩
    · have hj : localSecondJumpCode p t j ∈ range (localSecondJumpCode p s) := by
        rw [h]
        exact mem_range_self j
      obtain ⟨i, hi⟩ := hj
      exact ⟨i, rawRangeSetoid.symm ((row i j).mpr hi)⟩

private theorem rawRead_to_firstJump {X : Type u} [MeasurableSpace X] (F : Setoid X)
    (g : X → ValueList) (mg : Measurable g)
    (rg : ∀ x y, F.r x y ↔ rawRangeSetoid.r (g x) (g y)) :
    PrintedInjectiveFirstJumpReduction F :=
  ⟨firstJumpEncode ∘ g, firstJumpEncode_measurable.comp mg,
    fun x y => (rg x y).trans (firstJumpEncode_exact (g x) (g y)).symm⟩

section TwoLevels
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [MeasurableSpace Y]
    (E : Setoid X) (F : Setoid Y)

/-- First-difference compression at the actual two levels. The fixed union
branch uses that union's own enumeration; the other branch just reads the union. -/
theorem twojump_arrow_target_below
    (f : X → ℕ → ValueList) (mf : Measurable f)
    (hf : ∀ x y, E.r x y ↔ printedSecondJump.r (f x) (f y))
    (a : BorelHostArrow E F) : PrintedInjectiveFirstJumpReduction F := by
  let flat : X → ValueList := flattenSecondJump ∘ f
  let col (x y : X) := rawRangeSetoid.r (flat x) (flat y)
  have mflat : Measurable flat := flattenSecondJump_measurable.comp mf
  have mc : MeasurableSet {p : X × X | col p.1 p.2} :=
    measurable_rawRangeSetoid.preimage
      ((mflat.comp measurable_fst).prodMk (mflat.comp measurable_snd))
  have inv (x x' y y' : X) (ex : E.r x x') (ey : E.r y y') :
      col x y ↔ col x' y' := by
    have hx : range (flat x) = range (flat x') := flattenSecondJump_eq ((hf _ _).mp ex)
    have hy : range (flat y) = range (flat y') := flattenSecondJump_eq ((hf _ _).mp ey)
    change (range (flat x) = range (flat y)) ↔ (range (flat x') = range (flat y'))
    rw [hx, hy]
  obtain ⟨H, _mH, hom, g, mg, gin, red⟩ := a col mc
    (fun _ _ => ⟨rawRangeSetoid.symm, rawRangeSetoid.symm⟩) inv
  rcases hom with no | yes
  · refine rawRead_to_firstJump F (flat ∘ g) (mflat.comp mg) (fun x y => ⟨?_, ?_⟩)
    · intro h
      exact flattenSecondJump_eq ((hf _ _).mp ((red _ _).mp h))
    · intro h
      by_contra ne
      exact no _ (gin x) _ (gin y) (fun e => ne ((red _ _).mpr e)) h
  · by_cases hy : Nonempty Y
    · let y₀ := Classical.choice hy
      let p := flat (g y₀)
      have same (x : Y) : range (flat (g x)) = range p := by
        by_cases e : E.r (g x) (g y₀)
        · exact flattenSecondJump_eq ((hf _ _).mp e)
        · exact yes _ (gin x) _ (gin y₀) e
      have sub (x : Y) (j : ℕ) : range (f (g x) j) ⊆ range p := by
        rw [← same x]
        exact range_row_subset_flatten (f (g x)) j
      exact rawRead_to_firstJump F (localSecondJumpCode p ∘ f ∘ g)
        ((localSecondJumpCode_measurable p).comp (mf.comp mg))
        (fun x y => (red _ _).trans ((hf _ _).trans (localSecondJumpCode_exact p (sub x) (sub y))))
    · exact rawRead_to_firstJump F (fun _ _ _ => false) measurable_const
        (fun x _ => (hy ⟨x⟩).elim)
end TwoLevels

/-- The countable-palette arrow on actual inequivalent pairs. A natural-valued
Borel map represents an arbitrary countable palette by a fixed injection. -/
def PrintedCountableHostArrow {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] (E : Setoid X) (F : Setoid Y) : Prop :=
  ∀ col : PairApart E → ℕ, Measurable col →
    (∀ x y (hxy : ¬E.r x y), col ⟨(x,y),hxy⟩ =
      col ⟨(y,x),fun hyx => hxy (E.symm hyx)⟩) →
    (∀ p q : PairApart E, E.r p.val.1 q.val.1 → E.r p.val.2 q.val.2 → col p = col q) →
    ∃ (H : Set X) (f : Y → H), MeasurableSet H ∧ Measurable f ∧
      (∀ x y, F.r x y ↔ E.r (f x).val (f y).val) ∧
      ∀ (a b c d : H) (hab : ¬E.r a.val b.val) (hcd : ¬E.r c.val d.val),
        col ⟨(a.val,b.val),hab⟩ = col ⟨(c.val,d.val),hcd⟩

private theorem ordered_to_countable {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] (E : Setoid X) (F : Setoid Y)
    (a : OrderedHostArrow.{u,v,0,0} E F) : PrintedCountableHostArrow E F := by
  intro col mc _ mi
  obtain ⟨H, f, mH, _, mf, red, mono⟩ := a
    (I := Unit) (W := fun _ => ℕ) (fun _ => col) (fun _ => mc) (fun _ => mi)
  exact ⟨H, f, mH, mf, red, mono ()⟩

/-- The printed simultaneous family of unordered Borel two-colorings. -/
def PrintedSimultaneousBinaryHostArrow {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] (E : Setoid X) (F : Setoid Y) : Prop :=
  ∀ read : ℕ → PairApart E → Bool, (∀ n, Measurable (read n)) →
    (∀ n x y (hxy : ¬E.r x y), read n ⟨(x,y),hxy⟩ =
      read n ⟨(y,x),fun hyx => hxy (E.symm hyx)⟩) →
    (∀ n (p q : PairApart E), E.r p.val.1 q.val.1 → E.r p.val.2 q.val.2 →
      read n p = read n q) →
    ∃ (H : Set X) (f : Y → H), MeasurableSet H ∧ Measurable f ∧
      (∀ x y, F.r x y ↔ E.r (f x).val (f y).val) ∧
      ∀ n (a b c d : H) (hab : ¬E.r a.val b.val) (hcd : ¬E.r c.val d.val),
        read n ⟨(a.val,b.val),hab⟩ = read n ⟨(c.val,d.val),hcd⟩

private theorem ordered_to_simultaneousBinary {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] (E : Setoid X) (F : Setoid Y)
    (a : OrderedHostArrow.{u,v,0,0} E F) : PrintedSimultaneousBinaryHostArrow E F := by
  intro read mr _ ri
  obtain ⟨H, f, mH, _, mf, red, mono⟩ := a (W := fun _ : ℕ => Bool) read mr ri
  exact ⟨H, f, mH, mf, red, mono⟩

private theorem simultaneousBinary_to_countable {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] (E : Setoid X) (F : Setoid Y)
    (a : PrintedSimultaneousBinaryHostArrow E F) : PrintedCountableHostArrow E F := by
  intro col mc cs ci
  let test (n : ℕ) (p : PairApart E) : Bool := decide (col p = n)
  have mt (n : ℕ) : Measurable (test n) := by
    have m : MeasurableSet {p : PairApart E | col p = n} :=
      measurableSet_eq_fun mc measurable_const
    refine measurable_to_countable' fun b => ?_
    change MeasurableSet {p : PairApart E | test n p = b}
    cases b
    · simp only [test, decide_eq_false_iff_not]
      exact m.compl
    · simpa only [test, decide_eq_true_eq] using m
  have ts (n : ℕ) (x y : X) (hxy : ¬E.r x y) :
      test n ⟨(x,y),hxy⟩ = test n ⟨(y,x),fun hyx => hxy (E.symm hyx)⟩ :=
    congrArg (fun k : ℕ => decide (k = n)) (cs x y hxy)
  have ti (n : ℕ) (p q : PairApart E) (x : E.r p.val.1 q.val.1)
      (y : E.r p.val.2 q.val.2) : test n p = test n q :=
    congrArg (fun k : ℕ => decide (k = n)) (ci p q x y)
  obtain ⟨H, f, mH, mf, red, mono⟩ := a test mt ts ti
  refine ⟨H, f, mH, mf, red, ?_⟩
  intro x y z w hxy hzw
  let n := col ⟨(x.val,y.val),hxy⟩
  have h := mono n x y z w hxy hzw
  exact (of_decide_eq_true (h.symm.trans (decide_eq_true (rfl : col ⟨(x.val,y.val),hxy⟩ = n)))).symm

section FirstLayer
variable {I : Type i} [LinearOrder I] [WellFoundedLT I] [Countable I]
  {X : Type u} [MeasurableSpace X] (R : I → X → X → Prop)

private def printedFirstLayer (j : I) (x y : X) : Prop :=
  (∀ k, k < j → hostLayerAgreement R k x y) ∧ ¬hostLayerAgreement R j x y

omit [WellFoundedLT I] [Countable I] [MeasurableSpace X] in
private theorem printedFirstLayer_unique {j k : I} {x y : X}
    (hj : printedFirstLayer R j x y) (hk : printedFirstLayer R k x y) : j = k := by
  rcases lt_trichotomy j k with h | h | h
  · exact (hj.2 (hk.1 j h)).elim
  · exact h
  · exact (hk.2 (hj.1 k h)).elim

omit [Countable I] [MeasurableSpace X] in
private theorem printedFirstLayer_exists (E : Setoid X)
    (rE : ∀ x y, E.r x y ↔ ∀ j, hostLayerAgreement R j x y) (p : PairApart E) :
    ∃ j, printedFirstLayer R j p.val.1 p.val.2 := by
  have hn : ({j | ¬hostLayerAgreement R j p.val.1 p.val.2} : Set I).Nonempty := by
    by_contra h
    apply p.property
    apply (rE _ _).mpr
    intro j
    by_contra hj
    exact h ⟨j,hj⟩
  obtain ⟨j, hj, hmin⟩ := wellFounded_lt.has_min _ hn
  exact ⟨j, fun k hk => by
    by_contra h
    exact hmin k h hk, hj⟩

omit [WellFoundedLT I] in
private theorem printedFirstLayer_borel
    (mr : ∀ j, MeasurableSet {p : X × X | R j p.1 p.2}) (j : I) :
    MeasurableSet {p : X × X | printedFirstLayer R j p.1 p.2} := by
  have e : {p : X × X | printedFirstLayer R j p.1 p.2} =
      (⋂ k : Iio j, {p : X × X | hostLayerAgreement R k.val p.1 p.2}) ∩
        {p : X × X | hostLayerAgreement R j p.1 p.2}ᶜ := by
    ext p
    simp [printedFirstLayer]
  rw [e]
  exact (MeasurableSet.iInter fun k : Iio j => hostLayerAgreement_borel R mr k.val).inter
    (hostLayerAgreement_borel R mr j).compl

omit [WellFoundedLT I] [Countable I] [MeasurableSpace X] in
private theorem printedLayer_agree_congr (E : Setoid X)
    (rE : ∀ x y, E.r x y ↔ ∀ j, hostLayerAgreement R j x y)
    (tr : ∀ j x y z, R j x y → R j y z → R j x z)
    {x x' y y' : X} (a : E.r x x') (b : E.r y y') (j : I) :
    hostLayerAgreement R j x y ↔ hostLayerAgreement R j x' y' := by
  obtain ⟨a₁,a₂⟩ := (rE _ _).mp a j
  obtain ⟨b₁,b₂⟩ := (rE _ _).mp b j
  exact ⟨fun h => ⟨tr j _ _ _ a₂ (tr j _ _ _ h.1 b₁), tr j _ _ _ b₂ (tr j _ _ _ h.2 a₁)⟩,
    fun h => ⟨tr j _ _ _ a₁ (tr j _ _ _ h.1 b₂), tr j _ _ _ b₁ (tr j _ _ _ h.2 a₂)⟩⟩

private theorem printed_countable_arrow_of_layers {Y : Type v} [MeasurableSpace Y]
    (E : Setoid X) (F : Setoid Y)
    (rE : ∀ x y, E.r x y ↔ ∀ j, hostLayerAgreement R j x y)
    (tr : ∀ j x y z, R j x y → R j y z → R j x z)
    (mr : ∀ j, MeasurableSet {p : X × X | R j p.1 p.2})
    (read : ∀ j p, ∃ g : X → ValueList, Measurable g ∧ ∀ x y,
      (∀ k, k < j → hostLayerAgreement R k p x) →
      (∀ k, k < j → hostLayerAgreement R k p y) →
      (R j x y ↔ range (g x) ⊆ range (g y)))
    (a : PrintedCountableHostArrow E F) : PrintedInjectiveFirstJumpReduction F := by
  let rank (p : PairApart E) := Classical.choose (printedFirstLayer_exists R E rE p)
  have rs (p : PairApart E) : printedFirstLayer R (rank p) p.val.1 p.val.2 :=
    Classical.choose_spec (printedFirstLayer_exists R E rE p)
  obtain ⟨enc, enc_inj⟩ := exists_injective_nat I
  let col (p : PairApart E) : ℕ := enc (rank p)
  have mc : Measurable col := by
    refine measurable_to_countable' fun n => ?_
    change MeasurableSet {p : PairApart E | col p = n}
    by_cases h : ∃ j : I, enc j = n
    · obtain ⟨j, rfl⟩ := h
      have e : {p : PairApart E | col p = enc j} =
          Subtype.val ⁻¹' {p : X × X | printedFirstLayer R j p.1 p.2} := by
        ext p
        change enc (rank p) = enc j ↔ printedFirstLayer R j p.val.1 p.val.2
        exact ⟨fun h => (enc_inj h) ▸ rs p, fun h =>
          congrArg enc (printedFirstLayer_unique R (rs p) h)⟩
      rw [e]
      exact (printedFirstLayer_borel R mr j).preimage measurable_subtype_coe
    · have e : {p : PairApart E | col p = n} = ∅ := by
        ext p
        exact ⟨fun hp => (h ⟨rank p, hp⟩).elim, fun hp => (show False from hp).elim⟩
      rw [e]
      exact MeasurableSet.empty
  have sym (x y : X) (hxy : ¬E.r x y) :
      col ⟨(x,y),hxy⟩ = col ⟨(y,x),fun hyx => hxy (E.symm hyx)⟩ := by
    let p : PairApart E := ⟨(x,y),hxy⟩
    let q : PairApart E := ⟨(y,x),fun hyx => hxy (E.symm hyx)⟩
    have hp := rs p
    have hq : printedFirstLayer R (rank p) q.val.1 q.val.2 :=
      ⟨fun k hk => (hp.1 k hk).symm, fun h => hp.2 h.symm⟩
    exact congrArg enc (printedFirstLayer_unique R hq (rs q))
  have mi (p q : PairApart E) (a : E.r p.val.1 q.val.1) (b : E.r p.val.2 q.val.2) :
      col p = col q := by
    have hp := rs p
    have hq : printedFirstLayer R (rank p) q.val.1 q.val.2 :=
      ⟨fun k hk => (printedLayer_agree_congr R E rE tr a b k).mp (hp.1 k hk),
        fun h => hp.2 ((printedLayer_agree_congr R E rE tr a b _).mpr h)⟩
    exact congrArg enc (printedFirstLayer_unique R hq (rs q))
  obtain ⟨H, f, _mH, mf, red, mono⟩ := a col mc sym mi
  by_cases h : ∃ x y : Y, ¬F.r x y
  · obtain ⟨x₀,y₀,h₀⟩ := h
    have ne₀ : ¬E.r (f x₀).val (f y₀).val := fun e => h₀ ((red _ _).mpr e)
    let p₀ : PairApart E := ⟨((f x₀).val,(f y₀).val),ne₀⟩
    let j := rank p₀
    have first (x y : Y) (ne : ¬E.r (f x).val (f y).val) :
        printedFirstLayer R j (f x).val (f y).val := by
      let p : PairApart E := ⟨((f x).val,(f y).val),ne⟩
      have e : col p = col p₀ := mono (f x) (f y) (f x₀) (f y₀) ne ne₀
      have eq : rank p = j := enc_inj e
      exact eq ▸ rs p
    have lower (x : Y) (k : I) (hk : k < j) :
        hostLayerAgreement R k (f x₀).val (f x).val := by
      by_cases e : E.r (f x₀).val (f x).val
      · exact (rE _ _).mp e k
      · exact (first x₀ x e).1 k hk
    obtain ⟨g, mg, rg⟩ := read j (f x₀).val
    let q : Y → ValueList := g ∘ Subtype.val ∘ f
    have mq : Measurable q := mg.comp (measurable_subtype_coe.comp mf)
    have incl (x y : Y) : R j (f x).val (f y).val ↔ range (q x) ⊆ range (q y) :=
      rg _ _ (lower x) (lower y)
    refine rawRead_to_firstJump F q mq (fun x y => ⟨?_,?_⟩)
    · intro e
      have agree := (rE _ _).mp ((red _ _).mp e) j
      exact Subset.antisymm ((incl _ _).mp agree.1) ((incl _ _).mp agree.2)
    · intro e
      by_contra n
      exact (first x y (fun e => n ((red _ _).mpr e))).2
        ⟨(incl _ _).mpr e.le, (incl _ _).mpr e.ge⟩
  · apply rawRead_to_firstJump F (fun _ _ _ => false) measurable_const
    intro x y
    exact ⟨fun _ => rfl, fun _ => by
      by_contra ne
      exact h ⟨x,y,ne⟩⟩
end FirstLayer

section ActualEndpoints
variable {X : Type u} {Y : Type v} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y] (E : Setoid X) (F : Setoid Y)
  (mE : MeasurableSet {p : X × X | E.r p.1 p.2})
  (mF : MeasurableSet {p : Y × Y | F.r p.1 p.2})
include mE mF

/-- The printed binary arrow at every host between the two actual first
jumps. The lower relation between the host and J₁ is given in that direction. -/
theorem printed_first_two_jumps_binary_4_5_7
    (hi : ∃ j : InjectiveFirstJumpList → X, Measurable j ∧
      ∀ a b, injectiveFirstJumpSetoid.r a b ↔ E.r (j a) (j b))
    (lo : ∃ f : X → ℕ → ValueList, Measurable f ∧
      ∀ x y, E.r x y ↔ printedSecondJump.r (f x) (f y)) :
    BorelHostArrow E F ↔
      PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpLiteralPosetPinned F := by
  obtain ⟨f,mf,hf⟩ := lo
  have clsJ₁ : Scott.Classifiable rawRangeSetoid :=
    below_classifiable rawRangeSetoid (rawRead_to_firstJump rawRangeSetoid id measurable_id (fun _ _ => Iff.rfl))
  obtain ⟨M,mM,rM⟩ := jump_classifiable rawRangeSetoid clsJ₁
  have cls : Scott.Classifiable E := ⟨M ∘ f,mM.comp mf,fun x y => (hf x y).trans (rM _ _)⟩
  constructor
  · intro a
    have below := twojump_arrow_target_below E F f mf hf a
    exact ⟨below,(ar_host_ordinary E F mE cls hi mF below).mp a⟩
  · rintro ⟨below,pin⟩
    exact (ar_host_ordinary E F mE cls hi mF below).mpr pin

/-- The printed countable-color and simultaneous conclusions for an arbitrary
classifiable host carrying J₁. Both use the very same Borel-domain arrow. -/
theorem printed_first_two_jumps_countable_4_5_7
    (cls : Scott.Classifiable E)
    (hi : ∃ j : InjectiveFirstJumpList → X, Measurable j ∧
      ∀ a b, injectiveFirstJumpSetoid.r a b ↔ E.r (j a) (j b)) :
    (PrintedCountableHostArrow E F ↔
      PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpLiteralPosetPinned F) ∧
    (OrderedHostArrow.{u,v,0,0} E F ↔
      PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpLiteralPosetPinned F) := by
  have below (a : PrintedCountableHostArrow E F) : PrintedInjectiveFirstJumpReduction F := by
    obtain ⟨M,mM,rM⟩ := cls
    obtain ⟨κ,hc,hw,hdl⟩ := Scott.layers E mE mM rM
    letI : Countable κ := hc
    letI : WellFoundedLT (WithTop κ) := hw
    exact printed_countable_arrow_of_layers (Scott.leLayer (I := WithTop κ) M) E F
      hdl (Scott.layer_trans M) (Scott.layer_borel mM) (Scott.layer_read mM) a
  have up (h : PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpLiteralPosetPinned F) :
      OrderedHostArrow.{u,v,0,0} E F :=
    (ar_host_ordered E F mE cls hi mF h.1).mpr
      (printedFirstJumpBareGroundPinned_iff_literalPoset.mpr h.2)
  have from_countable (a : PrintedCountableHostArrow E F) :
      PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpLiteralPosetPinned F := by
    have down := below a
    have arr : BorelHostArrow E F := by
      intro col mcol sym inv
      let c (p : PairApart E) : ℕ := if col p.val.1 p.val.2 then 1 else 0
      have mc : Measurable c := by
        have h : MeasurableSet {p : PairApart E | col p.val.1 p.val.2} :=
          mcol.preimage measurable_subtype_coe
        exact Measurable.ite h measurable_const measurable_const
      have cs (x y : X) (hxy : ¬E.r x y) : c ⟨(x,y),hxy⟩ =
          c ⟨(y,x),fun hyx => hxy (E.symm hyx)⟩ := by
        change (if col x y then (1 : ℕ) else 0) = (if col y x then 1 else 0)
        exact congrArg (fun p : Prop => if p then (1 : ℕ) else 0) (propext (sym x y))
      have ci (p q : PairApart E) (x : E.r p.val.1 q.val.1) (y : E.r p.val.2 q.val.2) :
          c p = c q := by
        exact congrArg (fun p : Prop => if p then (1 : ℕ) else 0)
          (propext (inv _ _ _ _ x y))
      obtain ⟨H,f,mH,mf,red,mono⟩ := a c mc cs ci
      refine ⟨H,mH,?_,Subtype.val ∘ f,measurable_subtype_coe.comp mf,
        fun x => (f x).property,red⟩
      by_cases hex : ∃ x ∈ H, ∃ y ∈ H, ¬E.r x y ∧ col x y
      · right
        obtain ⟨x,hx,y,hy,hne,hval⟩ := hex
        intro p hp q hq npq
        have eq := mono ⟨p,hp⟩ ⟨q,hq⟩ ⟨x,hx⟩ ⟨y,hy⟩ npq hne
        by_contra n
        simpa only [c, ite_eq_right n, ite_eq_left hval, Nat.zero_ne_one] using eq
      · left
        intro p hp q hq npq hcol
        exact hex ⟨p,hp,q,hq,npq,hcol⟩
    exact ⟨down, (ar_host_ordinary E F mE cls hi mF down).mp arr⟩
  exact ⟨⟨from_countable, fun h => ordered_to_countable E F (up h)⟩,
    ⟨fun h => from_countable (ordered_to_countable E F h), up⟩⟩

/-- The exact simultaneous two-coloring assertion, including the reverse
direction from just these binary tests (not a stronger host hypothesis). -/
theorem printed_first_two_jumps_simultaneous_4_5_7
    (cls : Scott.Classifiable E)
    (hi : ∃ j : InjectiveFirstJumpList → X, Measurable j ∧
      ∀ a b, injectiveFirstJumpSetoid.r a b ↔ E.r (j a) (j b)) :
    PrintedSimultaneousBinaryHostArrow E F ↔
      PrintedInjectiveFirstJumpReduction F ∧ PrintedFirstJumpLiteralPosetPinned F := by
  obtain ⟨count, ord⟩ := printed_first_two_jumps_countable_4_5_7 E F mE mF cls hi
  exact ⟨fun h => count.mp (simultaneousBinary_to_countable E F h),
    fun h => ordered_to_simultaneousBinary E F (ord.mpr h)⟩

end ActualEndpoints
end
end InvariantsUniversality.HomogeneousHost

#print axioms InvariantsUniversality.HomogeneousHost.printed_first_two_jumps_binary_4_5_7
#print axioms InvariantsUniversality.HomogeneousHost.printed_first_two_jumps_countable_4_5_7
#print axioms InvariantsUniversality.HomogeneousHost.printed_first_two_jumps_simultaneous_4_5_7

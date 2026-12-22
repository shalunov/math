module

public import CountableChart
public import Mathlib.MeasureTheory.Constructions.Polish.Basic

@[expose] public section

open Set Function MeasureTheory
open scoped Topology

namespace InvariantsUniversality.ChartTable

abbrev Prefix (X : ℕ → Type*) (n : ℕ) := ∀ i : Fin n, X i.val
abbrev Indices (n : ℕ) := Fin n → ℕ
abbrev Bits (n : ℕ) := ℕ → Indices n → Bool
abbrev Raw (X : ℕ → Type*) (n : ℕ) := Prefix X n × Bits n

def decode {X : ℕ → Type*} {n : ℕ} (e : ∀ i, ℕ → X i → X i)
    (a : Prefix X n) (t : Indices n) : Prefix X n :=
  fun i => e i.val (t i) (a i)

/-- Literal duplicate consistency, imposed on the entire table domain, not only
on those tables obtained from a particular classifier. -/
def coherent {X : ℕ → Type*} {n : ℕ} (e : ∀ i, ℕ → X i → X i) (a : Raw X n) : Prop :=
  ∀ k s t, decode e a.1 s = decode e a.1 t → a.2 k s = a.2 k t

abbrev Table {X : ℕ → Type*} {n : ℕ} (e : ∀ i, ℕ → X i → X i) :=
  {a : Raw X n // coherent e a}

def compare {X : ℕ → Type*} {n : ℕ} (F : ∀ i, X i → X i → Prop)
    (e : ∀ i, ℕ → X i → X i) (a b : Table (n := n) e) : Prop :=
  (∀ i : Fin n, F i.val (a.val.1 i) (b.val.1 i)) ∧
    ∀ k s t, decode e a.val.1 s = decode e b.val.1 t → a.val.2 k s = b.val.2 k t

section TableFacts

variable {X : ℕ → Type*}
variable {F : ∀ i, X i → X i → Prop} {e : ∀ i, ℕ → X i → X i}
variable (hF : ∀ i, Equivalence (F i))
variable (he : ∀ i x y, F i x y ↔ ∃ k, e i k x = y)

include hF he in
theorem exists_decode_eq {n : ℕ} {a b : Prefix X n} (hab : ∀ i : Fin n, F i.val (a i) (b i))
    (s : Indices n) : ∃ t, decode e a s = decode e b t := by
  classical
  have hr (i : Fin n) : ∃ j, e i.val j (b i) = e i.val (s i) (a i) :=
    (he _ _ _).mp <| (hF i.val).trans ((hF i.val).symm (hab i))
      ((he _ _ _).mpr ⟨_,rfl⟩)
  exact ⟨fun i => (hr i).choose,funext fun i => (hr i).choose_spec.symm⟩

include hF he in
theorem compare_equivalence (n : ℕ) : Equivalence (compare (n := n) F e) where
  refl a := ⟨fun i => (hF i.val).refl _,a.property⟩
  symm h := ⟨fun i => (hF i.val).symm (h.1 i),fun k s t hst => (h.2 k t s hst.symm).symm⟩
  trans hab hbc := by
    refine ⟨fun i => (hF i.val).trans (hab.1 i) (hbc.1 i), ?_⟩
    intro k s t hst
    obtain ⟨u,hu⟩ := exists_decode_eq hF he hab.1 s
    exact (hab.2 k s u hu).trans (hbc.2 k u t (hu.symm.trans hst))

include hF he in
theorem countable_compare_class {n : ℕ} (hcnt : ∀ i x, {y | F i x y}.Countable)
    (a : Table (n := n) e) : {b | compare F e a b}.Countable := by
  let S := {b | compare F e a b}
  let T : Set (Prefix X n) := Set.pi univ (fun i : Fin n => {y | F i.val (a.val.1 i) y})
  have ht : T.Countable := Set.countable_univ_pi (fun i : Fin n => hcnt i.val _)
  have hmaps : MapsTo (fun b : Table (n := n) e => b.val.1) S T := by
    intro b hb
    change compare F e a b at hb
    exact fun i _ => hb.1 i
  apply hmaps.countable_of_injOn _ ht
  intro b hb c hc hbc
  apply Subtype.ext
  refine Prod.ext hbc (funext fun k => funext fun t => ?_)
  have hcb : compare F e b c :=
    (compare_equivalence hF he n).trans ((compare_equivalence hF he n).symm hb) hc
  exact hcb.2 k t t (congrArg (fun u => decode e u t) hbc)

end TableFacts

section Measurability

variable {X : ℕ → Type*} [∀ i, MeasurableSpace (X i)] [∀ i, StandardBorelSpace (X i)]
variable {F : ∀ i, X i → X i → Prop} {e : ∀ i, ℕ → X i → X i}
variable (heB : ∀ i k, Measurable (e i k))

omit [∀ i, StandardBorelSpace (X i)] in
include heB in
theorem measurable_decode {n : ℕ} (t : Indices n) :
    Measurable (fun a : Prefix X n => decode e a t) :=
  measurable_pi_iff.mpr fun i => (heB i.val (t i)).comp (measurable_pi_apply i)

include heB in
theorem measurableSet_coherent (n : ℕ) :
    MeasurableSet {a : Raw X n | coherent e a} := by
  classical
  rw [show {a : Raw X n | coherent e a} = ⋂ k : ℕ, ⋂ s : Indices n, ⋂ t : Indices n,
      {a | decode e a.1 s = decode e a.1 t → a.2 k s = a.2 k t} by ext; simp [coherent]]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun s =>
    MeasurableSet.iInter fun t => ?_
  let eqP : Set (Raw X n) := {a | decode e a.1 s = decode e a.1 t}
  let eqB : Set (Raw X n) := {a | a.2 k s = a.2 k t}
  rw [show {a : Raw X n | decode e a.1 s = decode e a.1 t → a.2 k s = a.2 k t} =
      eqPᶜ ∪ eqB by ext a; simp [eqP,eqB,imp_iff_not_or]]
  apply MeasurableSet.union
  · exact (measurableSet_eq_fun ((measurable_decode heB s).comp measurable_fst)
      ((measurable_decode heB t).comp measurable_fst)).compl
  · exact measurableSet_eq_fun
      ((measurable_pi_apply s).comp ((measurable_pi_apply k).comp measurable_snd))
      ((measurable_pi_apply t).comp ((measurable_pi_apply k).comp measurable_snd))

include heB in
theorem measurableSet_compare (n : ℕ)
    (hB : ∀ i, MeasurableSet {p : X i × X i | F i p.1 p.2}) :
    MeasurableSet {a : Table (n := n) e × Table (n := n) e | compare F e a.1 a.2} := by
  classical
  rw [show {a : Table (n := n) e × Table (n := n) e | compare F e a.1 a.2} =
    (⋂ i : Fin n, {a | F i.val (a.1.val.1 i) (a.2.val.1 i)}) ∩
    (⋂ k : ℕ, ⋂ s : Indices n, ⋂ t : Indices n,
      {a | decode e a.1.val.1 s = decode e a.2.val.1 t → a.1.val.2 k s = a.2.val.2 k t}) by
        ext; simp [compare]]
  apply MeasurableSet.inter
  · apply MeasurableSet.iInter
    intro i
    have hp : Measurable (fun a : Table (n := n) e × Table (n := n) e =>
      (a.1.val.1 i,a.2.val.1 i)) :=
      ((((measurable_pi_apply i).comp measurable_fst).comp
        (measurable_subtype_coe.comp measurable_fst)).prodMk
       (((measurable_pi_apply i).comp measurable_fst).comp
        (measurable_subtype_coe.comp measurable_snd)))
    exact (hB i.val).preimage hp
  · refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun s =>
      MeasurableSet.iInter fun t => ?_
    let eqP : Set (Table (n := n) e × Table (n := n) e) :=
      {a | decode e a.1.val.1 s = decode e a.2.val.1 t}
    let eqB : Set (Table (n := n) e × Table (n := n) e) :=
      {a | a.1.val.2 k s = a.2.val.2 k t}
    rw [show {a : Table (n := n) e × Table (n := n) e |
        decode e a.1.val.1 s = decode e a.2.val.1 t → a.1.val.2 k s = a.2.val.2 k t} =
        eqPᶜ ∪ eqB by ext a; simp [eqP,eqB,imp_iff_not_or]]
    apply MeasurableSet.union
    · exact (measurableSet_eq_fun
        ((measurable_decode heB s).comp (measurable_fst.comp
          (measurable_subtype_coe.comp measurable_fst)))
        ((measurable_decode heB t).comp (measurable_fst.comp
          (measurable_subtype_coe.comp measurable_snd)))).compl
    · exact measurableSet_eq_fun
        ((measurable_pi_apply s).comp ((measurable_pi_apply k).comp (measurable_snd.comp
          (measurable_subtype_coe.comp measurable_fst))))
        ((measurable_pi_apply t).comp ((measurable_pi_apply k).comp (measurable_snd.comp
          (measurable_subtype_coe.comp measurable_snd))))

include heB in
theorem standardBorel_table (n : ℕ) : StandardBorelSpace (Table (n := n) e) :=
  (measurableSet_coherent heB n).standardBorel

end Measurability

end InvariantsUniversality.ChartTable

end


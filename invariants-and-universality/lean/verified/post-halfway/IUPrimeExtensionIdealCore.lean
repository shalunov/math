import JPCube

open Set Function Filter MeasureTheory
open scoped Topology Classical
namespace InvariantsUniversality.PrimeExtension

abbrev Bits (Ω : Type*) := Ω → Bool
abbrev Cantor := Bits ℕ

def bitsSupport {Ω : Type*} (x : Bits Ω) : Set Ω := {i | x i = true}

def bitsDiff {Ω : Type*} (x y : Bits Ω) : Set Ω := {i | x i ≠ y i}

structure BitIdeal (Ω : Type*) where
  sets : Set (Set Ω)
  empty_mem : ∅ ∈ sets
  mono_mem : ∀ {s t : Set Ω}, s ⊆ t → t ∈ sets → s ∈ sets
  union_mem : ∀ {s t : Set Ω}, s ∈ sets → t ∈ sets → s ∪ t ∈ sets

namespace BitIdeal

def Proper {Ω : Type*} (I : BitIdeal Ω) : Prop := univ ∉ I.sets
def ContainsFinite {Ω : Type*} (I : BitIdeal Ω) : Prop :=
  ∀ s : Set Ω, s.Finite → s ∈ I.sets
def codes {Ω : Type*} (I : BitIdeal Ω) : Set (Bits Ω) :=
  {x | bitsSupport x ∈ I.sets}
def Borel {Ω : Type*} [Countable Ω] (I : BitIdeal Ω) : Prop :=
  MeasurableSet I.codes

def Rel {Ω : Type*} (I : BitIdeal Ω) (x y : Bits Ω) : Prop :=
  bitsDiff x y ∈ I.sets

theorem rel_refl {Ω : Type*} (I : BitIdeal Ω) (x : Bits Ω) : I.Rel x x := by
  change bitsDiff x x ∈ I.sets
  simpa only [bitsDiff, ne_self_iff_false, ofPred_false] using I.empty_mem

theorem rel_symm {Ω : Type*} (I : BitIdeal Ω) {x y : Bits Ω} (h : I.Rel x y) :
    I.Rel y x := by simpa only [Rel,bitsDiff,ne_comm] using h

theorem rel_trans {Ω : Type*} (I : BitIdeal Ω) {x y z : Bits Ω} (h : I.Rel x y)
    (k : I.Rel y z) : I.Rel x z := by
  apply I.mono_mem _ (I.union_mem h k)
  intro i hi
  change x i ≠ z i at hi
  change x i ≠ y i ∨ y i ≠ z i
  by_cases e : x i = y i
  · exact Or.inr (fun f => hi (e.trans f))
  · exact Or.inl e

theorem diff_code_borel {Ω : Type*} [Countable Ω] (I : BitIdeal Ω) (h : I.Borel) :
    MeasurableSet {p : Bits Ω × Bits Ω | I.Rel p.1 p.2} := by
  let d : Bits Ω × Bits Ω → Bits Ω := fun p i => xor (p.1 i) (p.2 i)
  have hd : Measurable d := by
    apply Measurable.of_eval
    intro i
    change Measurable ((fun b : Bool × Bool => xor b.1 b.2) ∘
        fun p : Bits Ω × Bits Ω => (p.1 i,p.2 i))
    exact (continuous_of_discreteTopology :
      Continuous (fun b : Bool × Bool => xor b.1 b.2)).measurable.comp
        (((measurable_pi_apply i).comp measurable_fst).prodMk
         ((measurable_pi_apply i).comp measurable_snd))
  have e : {p : Bits Ω × Bits Ω | I.Rel p.1 p.2} = d ⁻¹' I.codes := by
    ext p
    change bitsDiff p.1 p.2 ∈ I.sets ↔ bitsSupport (d p) ∈ I.sets
    suffices bitsDiff p.1 p.2 = bitsSupport (d p) by rw [this]
    ext i
    change p.1 i ≠ p.2 i ↔ xor (p.1 i) (p.2 i) = true
    cases p.1 i <;> cases p.2 i <;> decide
  rw [e]
  exact hd h

end BitIdeal

def tripleIndex (n m k : ℕ) : ℕ := Nat.pair n (Nat.pair m k)
def jpRow (i : ℕ) : ℕ := i.unpair.1
def jpColumn (i : ℕ) : ℕ × ℕ := (i.unpair.1, i.unpair.2.unpair.1)
def jpSlot (i : ℕ) : ℕ := i.unpair.2.unpair.2

@[simp] theorem jpColumn_tripleIndex (n m k : ℕ) :
    jpColumn (tripleIndex n m k) = (n,m) := by simp [jpColumn,tripleIndex]

@[simp] theorem jpRow_tripleIndex (n m k : ℕ) :
    jpRow (tripleIndex n m k) = n := by simp [jpRow,tripleIndex]

@[simp] theorem jpSlot_tripleIndex (n m k : ℕ) :
    jpSlot (tripleIndex n m k) = k := by simp [jpSlot,tripleIndex]

theorem tripleIndex_recover (i : ℕ) :
    tripleIndex (jpColumn i).1 (jpColumn i).2 (jpSlot i) = i := by
  simp [tripleIndex,jpColumn,jpSlot,Nat.pair_unpair]

theorem jp_column_infinite : JPCube.ColumnInfinite jpColumn := by
  intro p
  apply (Set.infinite_range_of_injective (f := fun k => tripleIndex p.1 p.2 k)
      (fun a b eq => by simpa using congrArg jpSlot eq)).mono
  rintro _ ⟨k,rfl⟩
  simp

def rowTouches (s : Set ℕ) (n : ℕ) : Set ℕ :=
  {m | ∃ k, tripleIndex n m k ∈ s}

def nonSmallRows (J : BitIdeal ℕ) (s : Set ℕ) : Set ℕ :=
  {n | rowTouches s n ∉ J.sets}

theorem rowTouches_mono {s t : Set ℕ} (h : s ⊆ t) (n : ℕ) :
    rowTouches s n ⊆ rowTouches t n :=
  fun _ ⟨k,hk⟩ => ⟨k,h hk⟩

@[simp] theorem rowTouches_union (s t : Set ℕ) (n : ℕ) :
    rowTouches (s ∪ t) n = rowTouches s n ∪ rowTouches t n := by
  ext m
  exact exists_or

def primeCompose (I J : BitIdeal ℕ) : BitIdeal ℕ where
  sets := {s | nonSmallRows J s ∈ I.sets}
  empty_mem := by
    change nonSmallRows J ∅ ∈ I.sets
    convert I.empty_mem using 1
    ext n
    simp [nonSmallRows,rowTouches,J.empty_mem]
  mono_mem := by
    intro s t h ht
    apply I.mono_mem _ ht
    intro n hn hs
    exact hn (J.mono_mem (rowTouches_mono h n) hs)
  union_mem := by
    intro s t hs ht
    apply I.mono_mem _ (I.union_mem hs ht)
    intro n hn
    change rowTouches (s ∪ t) n ∉ J.sets at hn
    change rowTouches s n ∉ J.sets ∨ rowTouches t n ∉ J.sets
    rw [rowTouches_union] at hn
    by_contra! hc
    exact hn (J.union_mem hc.1 hc.2)

theorem primeCompose_proper {I J : BitIdeal ℕ} (hi : I.Proper) (hj : J.Proper) :
    (primeCompose I J).Proper := by
  change nonSmallRows J univ ∉ I.sets
  have e : nonSmallRows J univ = univ := by
    ext n
    change rowTouches univ n ∉ J.sets ↔ n ∈ univ
    have e : rowTouches univ n = univ := by ext m; simp [rowTouches]
    rw [e]
    exact iff_of_true hj (mem_univ n)
  rw [e]
  exact hi

def replicateInner (x : Cantor) : Cantor := fun i => x (jpColumn i).2

theorem continuous_replicateInner : Continuous replicateInner :=
  continuous_pi (fun _ => continuous_apply _)

theorem primeCompose_replicate_rel {I J : BitIdeal ℕ} (hi : I.Proper)
    (x y : Cantor) :
    (primeCompose I J).Rel (replicateInner x) (replicateInner y) ↔ J.Rel x y := by
  have e (n : ℕ) : rowTouches (bitsDiff (replicateInner x) (replicateInner y)) n =
      bitsDiff x y := by
    ext m
    simp [rowTouches,bitsDiff,replicateInner]
  change nonSmallRows J (bitsDiff (replicateInner x) (replicateInner y)) ∈ I.sets ↔ _
  by_cases h : J.Rel x y
  · have ea : nonSmallRows J (bitsDiff (replicateInner x) (replicateInner y)) = ∅ := by
      ext n
      change (rowTouches _ n ∉ J.sets) ↔ False
      rw [e]
      exact iff_false_intro (not_not_intro h)
    rw [ea]
    exact iff_of_true I.empty_mem h
  · have ea : nonSmallRows J (bitsDiff (replicateInner x) (replicateInner y)) = univ := by
      ext n
      change (rowTouches _ n ∉ J.sets) ↔ True
      rw [e]
      exact iff_true_intro h
    rw [ea]
    exact iff_of_false hi h

theorem primeCompose_rows_preserve {I J : BitIdeal ℕ} {x y : Cantor} {s : Set ℕ}
    (hs : s ∈ I.sets) (h : ∀ i, jpRow i ∉ s → x i = y i) :
    (primeCompose I J).Rel x y := by
  apply I.mono_mem _ hs
  intro n hn
  by_contra hns
  apply hn
  have e : rowTouches (bitsDiff x y) n = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro m ⟨k,hk⟩
    exact hk (h _ (by simpa))
  simpa [e] using J.empty_mem

theorem primeCompose_finite_per_row_preserves {I J : BitIdeal ℕ}
    (hj : J.ContainsFinite) {x y : Cantor}
    (h : ∀ n, (rowTouches (bitsDiff x y) n).Finite) :
    (primeCompose I J).Rel x y := by
  have e : nonSmallRows J (bitsDiff x y) = ∅ := by
    ext n
    change rowTouches (bitsDiff x y) n ∉ J.sets ↔ False
    simp only [iff_false,not_not]
    exact hj _ (h n)
  change nonSmallRows J (bitsDiff x y) ∈ I.sets
  exact e ▸ I.empty_mem

end InvariantsUniversality.PrimeExtension

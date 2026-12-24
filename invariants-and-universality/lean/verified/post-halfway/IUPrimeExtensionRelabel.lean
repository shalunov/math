import IUPrimeExtensionConcreteReader

open Set Function MeasureTheory MeasurableSpace
open scoped Classical
namespace InvariantsUniversality.PrimeExtension

def enumeratedTrace {Ω : Type*} (e : ℕ→Ω) (S : Set ℕ) : Set Ω :=
  {a | ∃ n, e n = a ∧ n+1 ∈ S}

def reservedRelabel {Ω : Type*} (e : ℕ→Ω) (J : BitIdeal Ω) : BitIdeal ℕ where
  sets := {S | 0∉S ∧ enumeratedTrace e S ∈ J.sets}
  empty_mem := by
    change (0 : ℕ) ∉ ∅ ∧ enumeratedTrace e ∅ ∈ J.sets
    have h : enumeratedTrace e ∅ = ∅ := by ext a; simp [enumeratedTrace]
    rw [h]
    exact ⟨mem_empty_iff_false _ |>.not.mpr not_false,J.empty_mem⟩
  mono_mem := by
    intro S T inc h
    refine ⟨fun z => h.1 (inc z),J.mono_mem ?_ h.2⟩
    rintro _ ⟨n,rfl,hm⟩
    exact ⟨n,rfl,inc hm⟩
  union_mem := by
    intro S T h k
    refine ⟨fun e => e.elim h.1 k.1,J.mono_mem ?_ (J.union_mem h.2 k.2)⟩
    rintro _ ⟨n,rfl,hn⟩
    exact hn.elim (fun z=>Or.inl ⟨n,rfl,z⟩) (fun z=>Or.inr ⟨n,rfl,z⟩)

theorem reservedRelabel_proper {Ω : Type*} (e : ℕ→Ω) (J : BitIdeal Ω) :
    (reservedRelabel e J).Proper := fun h => h.1 (mem_univ _)

theorem reservedRelabel_borel {Ω : Type*} [Countable Ω] {e : ℕ→Ω}
    {J : BitIdeal Ω} (mJ : J.Borel) : (reservedRelabel e J).Borel := by
  let g : Cantor→Bits Ω := fun x=>boolCode (enumeratedTrace e (bitsSupport x))
  have mg : Measurable g := by
    apply Measurable.of_eval
    intro a
    apply measurable_bit_code
    change MeasurableSet {x : Cantor | ∃ n,e n=a ∧ x (n+1)=true}
    exact (Measurable.exists fun n => (measurable_const (a:=e n=a)).and
      ((measurable_pi_apply (n+1) : Measurable (fun x : Cantor=>x (n+1))).eq_const true)).setOf
  have eq : (reservedRelabel e J).codes =
      {x : Cantor | x 0 ≠ true} ∩ g ⁻¹' J.codes := by
    ext x
    change x 0 ≠ true ∧ enumeratedTrace e (bitsSupport x) ∈ J.sets ↔
      x 0 ≠ true ∧ bitsSupport (g x) ∈ J.sets
    simp [g]
  rw [BitIdeal.Borel,eq]
  exact (((measurable_pi_apply 0 : Measurable (fun x : Cantor=>x 0)).eq_const true).not).setOf.inter (mg mJ)

def reservedTape {Ω : Type*} (e : ℕ→Ω) (x : Bits Ω) : Cantor
  | 0 => false
  | n+1 => x (e n)

theorem continuous_reservedTape {Ω : Type*} (e : ℕ→Ω) : Continuous (reservedTape e) := by
  apply continuous_pi
  intro n
  cases n with
  | zero => exact continuous_const
  | succ n => exact continuous_apply (e n)

theorem reservedRelabel_equiv {Ω : Type*} {e : ℕ→Ω} (he : Surjective e) (J : BitIdeal Ω)
    (x y : Bits Ω) : (reservedRelabel e J).Rel (reservedTape e x) (reservedTape e y) ↔ J.Rel x y := by
  have h : enumeratedTrace e (bitsDiff (reservedTape e x) (reservedTape e y)) = bitsDiff x y := by
    ext a
    change (∃ n,e n=a ∧ x (e n) ≠ y (e n)) ↔ x a ≠ y a
    constructor
    · rintro ⟨n,rfl,hn⟩
      exact hn
    · intro h
      obtain ⟨n,rfl⟩ := he a
      exact ⟨n,rfl,h⟩
  change (false ≠ false → False) ∧ _ ↔ _
  rw [h]
  exact and_iff_right (fun h=>h rfl)

def blockBits (S : Set ℕ) (n : ℕ) : Set ℕ := {k | Nat.pair n k ∈ S}
def infiniteBlocks (S : Set ℕ) : Set ℕ := {n | (blockBits S n).Infinite}

theorem blockBits_mono {S T : Set ℕ} (h : S ⊆ T) (n : ℕ) : blockBits S n ⊆ blockBits T n :=
  fun _ h0 => h h0

theorem blocks_finite_empty {S : Set ℕ} (h : S.Finite) : infiniteBlocks S = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro i hi
  have hj : Injective (Nat.pair i) := fun _ _ e => (Nat.pair_eq_pair.mp e).2
  exact hi (h.preimage hj.injOn)

def thickenIdeal (J : BitIdeal ℕ) : BitIdeal ℕ where
  sets := {S | infiniteBlocks S ∈ J.sets}
  empty_mem := by
    change infiniteBlocks ∅ ∈ J.sets
    rw [blocks_finite_empty finite_empty]
    exact J.empty_mem
  mono_mem := by
    intro S T h hT
    apply J.mono_mem (fun n hn=>hn.mono (blockBits_mono h n)) hT
  union_mem := by
    intro U V hu hv
    apply J.mono_mem _ (J.union_mem hu hv)
    intro n h
    change (blockBits U n ∪ blockBits V n).Infinite at h
    change (blockBits U n).Infinite ∨ (blockBits V n).Infinite
    by_contra! hn
    exact h (hn.1.union hn.2)

theorem thickenIdeal_proper {J : BitIdeal ℕ} (hJ : J.Proper) : (thickenIdeal J).Proper := by
  change infiniteBlocks univ ∉ J.sets
  have s : infiniteBlocks univ = univ := eq_univ_of_forall (fun n=>Set.infinite_univ)
  rw [s]
  exact hJ

theorem thickenIdeal_containsFinite (J : BitIdeal ℕ) : (thickenIdeal J).ContainsFinite := by
  intro s hs
  change infiniteBlocks s ∈ J.sets
  rw [blocks_finite_empty hs]
  exact J.empty_mem

theorem nat_infinite_iff (S : Set ℕ) : S.Infinite ↔ ∀ n,∃ k, n≤k ∧ k∈S := by
  constructor
  · intro h n
    by_contra! hp
    exact h ((Set.finite_lt_nat n).subset (fun k hk => Nat.lt_of_not_ge (fun hk0=>hp k hk0 hk)))
  · intro h hf
    obtain ⟨k,hk,hkf⟩ := h (hf.toFinset.sup id+1)
    have up : k ≤ hf.toFinset.sup id := Finset.le_sup (f:=id) (hf.mem_toFinset.mpr hkf)
    omega

theorem thickenIdeal_borel {J : BitIdeal ℕ} (mJ : J.Borel) : (thickenIdeal J).Borel := by
  let f : Cantor→Cantor := fun x=>boolCode (infiniteBlocks (bitsSupport x))
  have h : Measurable f := by
    apply Measurable.of_eval
    intro n
    apply measurable_bit_code
    have e : {x : Cantor | n∈infiniteBlocks (bitsSupport x)} =
        {x | ∀ r : ℕ,∃ k : ℕ,r ≤ k ∧ x (Nat.pair n k)=true} := by
      ext x
      exact nat_infinite_iff _
    rw [e]
    exact (Measurable.forall fun r=>Measurable.exists fun k=>
      (measurable_const (a:=r≤k)).and
        ((measurable_pi_apply (Nat.pair n k) :
          Measurable (fun x : Cantor => x (Nat.pair n k))).eq_const true)).setOf
  have e : (thickenIdeal J).codes = f ⁻¹' J.codes := by
    ext x
    change infiniteBlocks (bitsSupport x) ∈ J.sets ↔ bitsSupport (f x) ∈ J.sets
    simp [f]
  rw [BitIdeal.Borel,e]
  exact h mJ

def replicateBlock (x : Cantor) : Cantor := fun i => x i.unpair.1

theorem continuous_replicateBlock : Continuous replicateBlock :=
  continuous_pi (fun i=>continuous_apply i.unpair.1)

theorem thickenIdeal_replicate (J : BitIdeal ℕ) (x y : Cantor) :
    (thickenIdeal J).Rel (replicateBlock x) (replicateBlock y) ↔ J.Rel x y := by
  have eq : infiniteBlocks (bitsDiff (replicateBlock x) (replicateBlock y)) =
      bitsDiff x y := by
    ext n
    change (blockBits (bitsDiff (replicateBlock x) (replicateBlock y)) n).Infinite ↔ x n ≠ y n
    have e : blockBits (bitsDiff (replicateBlock x) (replicateBlock y)) n =
        {k : ℕ | x n ≠ y n} := by ext k; simp [blockBits,bitsDiff,replicateBlock]
    rw [e]
    by_cases h : x n ≠ y n
    · simpa [h] using (Set.infinite_univ : (univ : Set ℕ).Infinite)
    · simp [h,Set.Infinite]
  change infiniteBlocks (bitsDiff (replicateBlock x) (replicateBlock y))∈J.sets ↔ _
  rw [eq]
  rfl

end InvariantsUniversality.PrimeExtension

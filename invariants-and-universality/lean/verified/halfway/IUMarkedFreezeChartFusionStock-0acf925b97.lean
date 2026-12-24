module

public import CubeTrace

@[expose] public section

open Set Function
open scoped Topology

namespace InvariantsUniversality.MarkedFreeze
open JPCube (Cantor)

def appendBank {I S : Type*} (e : S ↪ I) (l : S → ℕ)
    (v : S → Cantor) (x : I → Cantor) (s : S) (n : ℕ) : Bool :=
  if n < l s then v s n else x (e s) (n - l s)

theorem continuous_appendBank {I S : Type*} (e : S ↪ I) (l : S → ℕ)
    (v : S → Cantor) : Continuous (appendBank e l v) := by
  apply continuous_pi
  intro s
  apply continuous_pi
  intro n
  by_cases h : n < l s
  · simpa only [appendBank, ite_eq_left h] using
      (continuous_const : Continuous (fun _ : I → Cantor => v s n))
  · simpa only [appendBank, ite_eq_right h, Function.comp_def] using
      (continuous_apply (n - l s)).comp
        (continuous_apply (e s) : Continuous (fun x : I → Cantor => x (e s)))

theorem isOpenMap_appendBank {I S : Type*} (e : S ↪ I) (l : S → ℕ)
    (v : S → Cantor) (hl : {s | l s ≠ 0}.Finite) :
    IsOpenMap (appendBank e l v) := by
  classical
  intro U hU
  apply isOpen_pi_iff.mpr
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨F, O, hO, hOU⟩ := isOpen_pi_iff.mp hU x hx
  have hn' : ∀ i, i ∈ F → ∃ n, PiNat.cylinder (x i) n ⊆ O i := by
    intro i hi
    obtain ⟨n, _, hn⟩ := JPCube.exists_prefix (hO i hi).1 (hO i hi).2 0
    exact ⟨n, hn⟩
  choose! n hn using hn'
  let K := {s | l s ≠ 0} ∪ e ⁻¹' (F : Set I)
  have hK : K.Finite := hl.union (F.finite_toSet.preimage_embedding e)
  let y := appendBank e l v x
  let C : S → Set Cantor := fun s =>
    PiNat.cylinder (y s) (l s + if e s ∈ F then n (e s) else 0)
  refine ⟨hK.toFinset, C, fun s _ => ⟨PiNat.isOpen_cylinder (fun _ => Bool) _ _, PiNat.self_mem_cylinder _ _⟩, ?_⟩
  intro z hz
  let x' : I → Cantor := Function.extend e (fun s j => z s (l s + j)) x
  have hx' : x' ∈ U := by
    apply hOU
    intro i hi
    change i ∈ F at hi
    apply hn i hi
    apply PiNat.mem_cylinder_iff.mpr
    intro j hj
    by_cases he : ∃ s, e s = i
    · obtain ⟨s, rfl⟩ := he
      have hs : s ∈ (hK.toFinset : Set S) := by simpa only [Finset.mem_coe, Finite.mem_toFinset] using
        (show s ∈ K from Or.inr hi)
      have h := PiNat.mem_cylinder_iff.mp (hz s hs) (l s + j)
        (by simpa only [C, ite_eq_left hi, Nat.add_lt_add_iff_left] using hj)
      simpa only [x', e.injective.extend_apply, y, appendBank, ite_eq_right (by omega :
        ¬l s + j < l s), Nat.add_sub_cancel_left] using h
    · rw [show x' i = x i from Function.extend_apply' _ _ _ he]
  refine ⟨x', hx', ?_⟩
  funext s j
  by_cases hj : j < l s
  · have hs : s ∈ (hK.toFinset : Set S) := by
      simpa only [Finset.mem_coe, Finite.mem_toFinset] using (show s ∈ K from Or.inl (by
        change l s ≠ 0
        omega))
    have h := PiNat.mem_cylinder_iff.mp (hz s hs) j (by omega)
    simpa only [y, appendBank, ite_eq_left hj] using h.symm
  · simp only [appendBank, ite_eq_right hj, x', e.injective.extend_apply]
    rw [Nat.add_sub_of_le (Nat.le_of_not_gt hj)]

theorem range_appendBank {I S : Type*} (e : S ↪ I) (l : S → ℕ) (v : S → Cantor) :
    range (appendBank e l v) = {z | ∀ s, z s ∈ PiNat.cylinder (v s) (l s)} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩ s
    exact PiNat.mem_cylinder_iff.mpr fun j hj => ite_eq_left hj
  · intro hz
    let x : I → Cantor := Function.extend e (fun s j => z s (l s + j)) fun _ _ => false
    refine ⟨x, ?_⟩
    funext s j
    by_cases hj : j < l s
    · simpa only [appendBank, ite_eq_left hj] using (PiNat.mem_cylinder_iff.mp (hz s) j hj).symm
    · simp only [appendBank, ite_eq_right hj, x, e.injective.extend_apply]
      rw [Nat.add_sub_of_le (Nat.le_of_not_gt hj)]

/-- One genuine pair-chart demand. Only the already prescribed *prefixes* have finite
support: the chart may have infinitely many slots and its open test is on the full chart. -/
structure BankTest (I : Type*) where
  Slot : Type
  key : Slot ↪ I
  len : Slot → ℕ
  oldDigits : Slot → Cantor
  finite_prefixes : {s | len s ≠ 0}.Finite
  test : Set (Slot → Cantor)
  isOpen_test : IsOpen test
  dense_test : Dense test

/-- Simultaneous finite-history refinement for the E₃ word bank. All rows outside
a finite active set keep empty words. Requested lengths on the already active bank
coordinates can be increased in the same refinement. -/
theorem exists_finite_bank_refinement {I A : Type*} [Finite A]
    (T : A → BankTest I) (active : Finset I) (req : I → ℕ) :
    ∃ (tail : I → Cantor) (newLen : I → ℕ),
      {i | newLen i ≠ 0}.Finite ∧
      (∀ i ∈ active, req i ≤ newLen i) ∧
      ∀ bank : I → Cantor, (∀ i, bank i ∈ PiNat.cylinder (tail i) (newLen i)) →
        ∀ a, appendBank (T a).key (T a).len (T a).oldDigits bank ∈ (T a).test := by
  classical
  let K : A → Set (I → Cantor) := fun a =>
    appendBank (T a).key (T a).len (T a).oldDigits ⁻¹' (T a).test
  have hKo : ∀ a, IsOpen (K a) := fun a => (T a).isOpen_test.preimage
    (continuous_appendBank (T a).key (T a).len (T a).oldDigits)
  have hKd : ∀ a, Dense (K a) := fun a => (T a).dense_test.preimage
    (isOpenMap_appendBank (T a).key (T a).len (T a).oldDigits (T a).finite_prefixes)
  have hOpen : IsOpen (⋂ a, K a) := isOpen_iInter_of_finite hKo
  have hDense : Dense (⋂ a, K a) := by
    rw [← sInter_range]
    exact (Set.toFinite (range K)).dense_sInter (forall_mem_range.mpr hKo)
      (forall_mem_range.mpr hKd)
  obtain ⟨x, hx⟩ := hDense.nonempty
  obtain ⟨F, O, hO, hFO⟩ := isOpen_pi_iff.mp hOpen x hx
  have hn' : ∀ i, i ∈ F → ∃ n, PiNat.cylinder (x i) n ⊆ O i := by
    intro i hi
    obtain ⟨n, _, hn⟩ := JPCube.exists_prefix (hO i hi).1 (hO i hi).2 0
    exact ⟨n, hn⟩
  choose! n hn using hn'
  let S := F ∪ active
  let L := fun i => if i ∈ S then max (n i) (req i) else 0
  have hS : {i | L i ≠ 0} ⊆ (S : Set I) := by
    intro i hi
    by_contra! h
    exact hi (ite_eq_right h)
  refine ⟨x, L, S.finite_toSet.subset hS, ?_, ?_⟩
  · intro i hi
    have h : i ∈ S := Finset.mem_union_right F hi
    simpa only [L, ite_eq_left h] using (le_max_right (n i) (req i))
  · intro bank hb a
    apply mem_iInter.mp (hFO ?_) a
    intro i hi
    apply hn i hi
    apply PiNat.cylinder_anti _ _ (hb i)
    have h : i ∈ S := Finset.mem_union_left active hi
    simpa only [L, ite_eq_left h] using (le_max_left (n i) (req i))

#print axioms continuous_appendBank
#print axioms isOpenMap_appendBank
#print axioms range_appendBank
#print axioms exists_finite_bank_refinement
end InvariantsUniversality.MarkedFreeze

namespace InvariantsUniversality.MarkedFreeze
open JPCube (Cantor)

abbrev Matrix := ℕ → Cantor
abbrev SharedSlots (k : ℕ) := {s : ℕ × Bool // s.2 = true → k ≤ s.1}
abbrev Symbol (n : ℕ) := Fin (n + 1) → Bool
abbrev Past (n : ℕ) := (i : Fin n) → Symbol i.val

def past (x : Matrix) (n : ℕ) : Past n := fun i j => x j i
def symbol (x : Matrix) (n : ℕ) : Symbol n := fun j => x j n
def rowSymbol {n : ℕ} (j : ℕ) (a : Symbol n) : Symbol n :=
  fun k => if k.val ≤ j then a k else false

def sharedRead (k : ℕ) (x y : Matrix) : SharedSlots k → Cantor :=
  fun s => if s.val.2 = true then y s.val.1 else x s.val.1

def sharedKey {n : ℕ} (k : Fin (n + 1)) (a b : Symbol n) (hab : a k ≠ b k) :
    SharedSlots k.val ↪ ℕ × Symbol n where
  toFun s := (s.val.1, rowSymbol s.val.1 (if s.val.2 = true then b else a))
  inj' := by
    intro s t h
    have hr : s.val.1 = t.val.1 := congrArg (Prod.fst : ℕ × Symbol n → ℕ) h
    apply Subtype.ext
    apply Prod.ext hr
    by_contra hne
    have hbit : rowSymbol s.val.1 (if s.val.2 = true then b else a) k =
        rowSymbol t.val.1 (if t.val.2 = true then b else a) k :=
      congrFun (congrArg (Prod.snd : ℕ × Symbol n → Symbol n) h) k
    cases hs : s.val.2 <;> cases ht : t.val.2
    · exact hne (hs.trans ht.symm)
    · have hk := t.property ht
      exact hab (by simpa only [rowSymbol, hr, ite_eq_left hk, hs, ht, Bool.false_eq_true,
        ite_false, ite_true] using hbit)
    · have hk := s.property hs
      exact hab (by simpa only [rowSymbol, ← hr, ite_eq_left hk, hs, ht, Bool.false_eq_true,
        ite_false, ite_true] using hbit.symm)
    · exact hne (hs.trans ht.symm)

theorem finite_shared_prefixes (k : ℕ) (l : ℕ → ℕ)
    (hl : {j | l j ≠ 0}.Finite) :
    {s : SharedSlots k | l s.val.1 ≠ 0}.Finite := by
  exact ((hl.prod (Set.finite_univ (α := Bool))).preimage_embedding
    (⟨Subtype.val, Subtype.val_injective⟩ : SharedSlots k ↪ ℕ × Bool)).subset (fun _ hs =>
      ⟨hs, mem_univ _⟩)

abbrev TestData (n : ℕ) := Fin (n+1) × Past n × Past n × Symbol n × Symbol n × Fin (n+1)
abbrev Demand (n : ℕ) := {t : TestData n // t.2.2.2.1 t.1 ≠ t.2.2.2.2.1 t.1}

structure ChartTests where
  run : (k : ℕ) → ℕ → Set (SharedSlots k → Cantor)
  isOpen_run : ∀ k i, IsOpen (run k i)
  dense_run : ∀ k i, Dense (run k i)

def stageDemand (U : ChartTests) {n : ℕ} (l : ℕ → ℕ)
    (hl : {j | l j ≠ 0}.Finite) (v : Past n → Matrix) (d : Demand n) :
    BankTest (ℕ × Symbol n) where
  Slot := SharedSlots d.val.1.val
  key := sharedKey d.val.1 d.val.2.2.2.1 d.val.2.2.2.2.1 d.property
  len s := l s.val.1
  oldDigits := sharedRead _ (v d.val.2.1) (v d.val.2.2.1)
  finite_prefixes := finite_shared_prefixes _ l hl
  test := U.run _ d.val.2.2.2.2.2.val
  isOpen_test := U.isOpen_run _ _
  dense_test := U.dense_run _ _

def extendStage {n : ℕ} (oldLen : ℕ → ℕ) (old : Past n → Matrix)
    (tail : (ℕ × Symbol n) → Cantor) (h : Past n) (a : Symbol n) : Matrix :=
  fun j i => if i < oldLen j then old h j i else tail (j, rowSymbol j a) (i - oldLen j)

theorem read_extendStage {n : ℕ} {k : Fin (n+1)} {a b : Symbol n} (hab : a k ≠ b k)
    (l : ℕ → ℕ) (v : Past n → Matrix) (tail : (ℕ × Symbol n) → Cantor)
    (h g : Past n) :
    sharedRead k.val (extendStage l v tail h a) (extendStage l v tail g b) =
      appendBank (sharedKey k a b hab) (fun s => l s.val.1)
        (sharedRead k.val (v h) (v g)) tail := by
  funext s i
  cases hs : s.val.2 <;> by_cases hi : i < l s.val.1 <;>
    simp [sharedRead, extendStage, appendBank, sharedKey, hs, hi]

/-- The actual full shared-head chart at a witnessed disagreeing input digit.
One padding length per output row is imposed for *all* current symbols. -/
theorem exists_stage_bank (U : ChartTests) (n : ℕ) (oldLen : ℕ → ℕ)
    (hf : {j | oldLen j ≠ 0}.Finite) (v : Past n → Matrix) :
    ∃ (tail : (ℕ × Symbol n) → Cantor) (len : ℕ → ℕ),
      {j | len j ≠ 0}.Finite ∧ (∀ j ≤ n, 1 ≤ len j) ∧
      ∀ (k i : Fin (n+1)) (h g : Past n) (a b : Symbol n), a k ≠ b k →
        ∀ x y : Matrix,
          (∀ j, x j ∈ PiNat.cylinder (extendStage oldLen v tail h a j) (oldLen j + len j)) →
          (∀ j, y j ∈ PiNat.cylinder (extendStage oldLen v tail g b j) (oldLen j + len j)) →
          sharedRead k.val x y ∈ U.run k.val i.val := by
  classical
  let active : Finset (ℕ × Symbol n) := (Finset.range (n+1)).product Finset.univ
  obtain ⟨tail, L, hL, hLa, hTest⟩ :=
    exists_finite_bank_refinement (stageDemand U oldLen hf v) active (fun _ => 1)
  let len : ℕ → ℕ := fun j => Finset.univ.sup (fun a : Symbol n => L (j,a))
  have hSup (j : ℕ) (a : Symbol n) : L (j,a) ≤ len j := Finset.le_sup (f := fun b : Symbol n => L (j,b)) (Finset.mem_univ a)
  have hLen : {j | len j ≠ 0}.Finite := by
    apply (hL.image Prod.fst).subset
    intro j hj
    change len j ≠ 0 at hj
    by_contra h
    apply hj
    apply (Nat.eq_zero_of_le_zero ?_)
    apply Finset.sup_le
    intro a _
    by_contra! hne
    apply h
    exact ⟨(j,a), by simpa only [mem_ofPred_eq, Nat.pos_iff_ne_zero] using hne, rfl⟩
  refine ⟨tail, len, hLen, ?_, ?_⟩
  · intro j hj
    let a : Symbol n := fun _ => false
    refine (hLa (j,a) ?_).trans (hSup j a)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hj), Finset.mem_univ _⟩
  · intro k i h g a b hab x y hx hy
    let d : Demand n := ⟨(k,h,g,a,b,i), hab⟩
    let e := sharedKey k a b hab
    let raw := sharedRead k.val x y
    let w : (ℕ × Symbol n) → Cantor := Function.extend e
      (fun s t => raw s (oldLen s.val.1 + t)) tail
    have hw : ∀ p, w p ∈ PiNat.cylinder (tail p) (L p) := by
      intro p
      apply PiNat.mem_cylinder_iff.mpr
      intro t ht
      by_cases he : ∃ s, e s = p
      · obtain ⟨s, rfl⟩ := he
        have hbnd : oldLen s.val.1 + t < oldLen s.val.1 + len s.val.1 :=
          Nat.add_lt_add_left (ht.trans_le (hSup s.val.1 _)) _
        have readX := PiNat.mem_cylinder_iff.mp (hx s.val.1) _ hbnd
        have readY := PiNat.mem_cylinder_iff.mp (hy s.val.1) _ hbnd
        have hnot : ¬oldLen s.val.1 + t < oldLen s.val.1 := by omega
        change (Function.extend e (fun s t => raw s (oldLen s.val.1 + t)) tail (e s)) t = _
        rw [e.injective.extend_apply]
        by_cases hs : s.val.2 = true
        · simpa only [raw, sharedRead, ite_eq_left hs, extendStage,
            ite_eq_right hnot, Nat.add_sub_cancel_left, e, sharedKey,
            Function.Embedding.coeFn_mk] using readY
        · simpa only [raw, sharedRead, ite_eq_right hs, extendStage,
            ite_eq_right hnot, Nat.add_sub_cancel_left, e, sharedKey,
            Function.Embedding.coeFn_mk] using readX
      · exact congrFun (Function.extend_apply' _ _ _ he) t
    have hFound := hTest w hw d
    have H : appendBank e (fun s => oldLen s.val.1)
        (sharedRead k.val (v h) (v g)) w = raw := by
      funext s t
      by_cases ht : t < oldLen s.val.1
      · have h' : t < oldLen s.val.1 + len s.val.1 := by omega
        have readX := PiNat.mem_cylinder_iff.mp (hx s.val.1) t h'
        have readY := PiNat.mem_cylinder_iff.mp (hy s.val.1) t h'
        by_cases hs : s.val.2 = true
        · simpa only [appendBank, ite_eq_left ht, raw, sharedRead, ite_eq_left hs, extendStage]
            using readY.symm
        · simpa only [appendBank, ite_eq_left ht, raw, sharedRead, ite_eq_right hs, extendStage]
            using readX.symm
      · simp only [appendBank, ite_eq_right ht, w, e.injective.extend_apply]
        rw [Nat.add_sub_of_le (Nat.le_of_not_gt ht)]
    change raw ∈ U.run k.val i.val
    rw [← H]
    exact hFound

#print axioms sharedKey
#print axioms exists_stage_bank
end InvariantsUniversality.MarkedFreeze

namespace InvariantsUniversality.MarkedFreeze

open JPCube (Cantor)

structure Stage (n : ℕ) where
  len : ℕ → ℕ
  finite_len : {j | len j ≠ 0}.Finite
  read : Past n → Matrix

noncomputable def Stage.next {n : ℕ} (D : ChartTests) (s : Stage n) : Stage (n + 1) := by
  let w := exists_stage_bank D n s.len s.finite_len s.read
  let bank := Classical.choose w
  let props := Classical.choose_spec w
  let inc := Classical.choose props
  have hInc := (Classical.choose_spec props).1
  exact ⟨fun j => s.len j + inc j,
    (s.finite_len.union hInc).subset (fun j hj => by
      change s.len j + inc j ≠ 0 at hj
      change (s.len j ≠ 0) ∨ (inc j ≠ 0)
      omega),
    fun h => extendStage s.len s.read bank (fun i => h i.castSucc)
      (h ⟨n, Nat.lt_succ_self n⟩)⟩

noncomputable def chartStage (D : ChartTests) : (n : ℕ) → Stage n
  | 0 => ⟨fun _ => 0, by simp, fun _ _ _ => false⟩
  | n + 1 => (chartStage D n).next D

noncomputable def rawAt (D : ChartTests) (n : ℕ) (x : Matrix) : Matrix :=
  (chartStage D n).read (past x n)

theorem chartStage_len_succ (D : ChartTests) (n j : ℕ) :
    (chartStage D n).len j ≤ (chartStage D (n+1)).len j := by
  simp only [chartStage, Stage.next]
  omega

theorem chartStage_len_growth (D : ChartTests) (n j : ℕ) (hj : j ≤ n) :
    (chartStage D n).len j + 1 ≤ (chartStage D (n+1)).len j := by
  have h := (Classical.choose_spec (Classical.choose_spec
    (exists_stage_bank D n (chartStage D n).len (chartStage D n).finite_len
      (chartStage D n).read))).2.1 j hj
  simpa only [chartStage, Stage.next, Nat.add_le_add_iff_left] using
    (show (chartStage D n).len j + 1 ≤ (chartStage D (n+1)).len j from
      Nat.add_le_add_left h _)

theorem chartStage_len_lt (D : ChartTests) (j i : ℕ) :
    i < (chartStage D (j+i+1)).len j := by
  induction i with
  | zero =>
      have h := chartStage_len_growth D j j le_rfl
      simpa only [Nat.add_zero] using (show 0 < (chartStage D (j+1)).len j by omega)
  | succ i hi =>
      have h := chartStage_len_growth D (j+i+1) j (by omega)
      exact lt_of_lt_of_le (Nat.succ_lt_succ hi) h

theorem rawAt_agree_succ (D : ChartTests) (n : ℕ) (x : Matrix) (j i : ℕ)
    (hi : i < (chartStage D n).len j) :
    rawAt D (n+1) x j i = rawAt D n x j i := by
  simp only [rawAt, chartStage, Stage.next, extendStage, ite_eq_left hi]
  rfl

theorem rawAt_agree (D : ChartTests) {m n : ℕ} (hmn : m ≤ n) (x : Matrix) (j i : ℕ)
    (hi : i < (chartStage D m).len j) : rawAt D n x j i = rawAt D m x j i := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
      have H : Monotone (fun t => (chartStage D t).len j) :=
        monotone_nat_of_le_succ fun t => chartStage_len_succ D t j
      exact (rawAt_agree_succ D n x j i (hi.trans_le (H hn))).trans ih

noncomputable def fused (D : ChartTests) (x : Matrix) (j i : ℕ) : Bool :=
  rawAt D (j+i+1) x j i

theorem fused_agrees (D : ChartTests) (n : ℕ) (x : Matrix) (j i : ℕ)
    (hi : i < (chartStage D n).len j) : fused D x j i = rawAt D n x j i := by
  rcases le_total n (j+i+1) with h | h
  · exact rawAt_agree D h x j i hi
  · exact (rawAt_agree D h x j i (chartStage_len_lt D j i)).symm

theorem continuous_fused (D : ChartTests) : Continuous (fused D) := by
  apply continuous_pi
  intro j
  apply continuous_pi
  intro i
  have hp : Continuous (fun x : Matrix => past x (j+i+1)) := by
    apply continuous_pi
    intro s
    apply continuous_pi
    intro t
    exact (continuous_apply s.val).comp
      (continuous_apply t.val : Continuous (fun x : Matrix => x t.val))
  let h : Past (j+i+1) → Bool := fun p => (chartStage D (j+i+1)).read p j i
  exact (continuous_of_discreteTopology (f := h)).comp hp

theorem rawAt_equal_of_tail_symbols (D : ChartTests) (x y : Matrix) (j N : ℕ)
    (hxy : ∀ n ≥ N, rowSymbol j (symbol x n) = rowSymbol j (symbol y n))
    (i : ℕ) (hi : (chartStage D N).len j ≤ i) {n : ℕ} (hn : N ≤ n)
    (hin : i < (chartStage D n).len j) :
    rawAt D n x j i = rawAt D n y j i := by
  induction n, hn using Nat.le_induction with
  | base => exact False.elim ((not_lt_of_ge hi) hin)
  | succ n hn ih =>
      by_cases hlt : i < (chartStage D n).len j
      · exact (rawAt_agree_succ D n x j i hlt).trans
          ((ih hlt).trans (rawAt_agree_succ D n y j i hlt).symm)
      · simp only [rawAt, chartStage, Stage.next, extendStage, ite_eq_right hlt]
        rw [show ((past x (n+1)) ⟨n, Nat.lt_succ_self n⟩) = symbol x n from rfl,
          show ((past y (n+1)) ⟨n, Nat.lt_succ_self n⟩) = symbol y n from rfl,
          hxy n hn]

theorem fused_equal_of_tail_symbols (D : ChartTests) (x y : Matrix) (j N : ℕ)
    (hxy : ∀ n ≥ N, rowSymbol j (symbol x n) = rowSymbol j (symbol y n))
    (i : ℕ) (hi : (chartStage D N).len j ≤ i) :
    fused D x j i = fused D y j i := by
  let n := max N (j+i+1)
  have H : Monotone (fun t => (chartStage D t).len j) :=
    monotone_nat_of_le_succ fun t => chartStage_len_succ D t j
  have hin := (chartStage_len_lt D j i).trans_le (H (Nat.le_max_right N (j+i+1)))
  rw [fused_agrees D n x j i hin, fused_agrees D n y j i hin]
  exact rawAt_equal_of_tail_symbols D x y j N hxy i hi (Nat.le_max_left _ _) hin

theorem rowSymbol_congr {n : ℕ} {j : ℕ} {x y : Matrix}
    (hxy : ∀ k ≤ j, x k n = y k n) :
    rowSymbol j (symbol x n) = rowSymbol j (symbol y n) := by
  funext k
  by_cases hk : k.val ≤ j
  · simpa only [rowSymbol, ite_eq_left hk, symbol] using hxy k.val hk
  · simp only [rowSymbol, ite_eq_right hk]

theorem fused_row_congr (D : ChartTests) {x y : Matrix} {j : ℕ}
    (hxy : ∀ k ≤ j, x k = y k) : fused D x j = fused D y j := by
  funext i
  exact fused_equal_of_tail_symbols D x y j 0 (fun n _ => rowSymbol_congr
    (fun k hk => congrFun (hxy k hk) n)) i (Nat.zero_le _)

theorem fused_eThree_hom (D : ChartTests) {x y : Matrix} (hxy : CubeTrace.E3 x y) :
    CubeTrace.E3 (fused D x) (fused D y) := by
  classical
  intro j
  choose N hN using fun k => (CubeTrace.e0_iff_eventual _ _).mp (hxy k)
  let bound : ℕ := (Finset.range (j+1)).sup N
  apply (CubeTrace.e0_iff_eventual _ _).mpr
  refine ⟨(chartStage D bound).len j, fun i hi =>
    fused_equal_of_tail_symbols D x y j bound ?_ i hi⟩
  intro n hn
  apply rowSymbol_congr
  intro k hk
  exact hN k n ((Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))).trans hn)

theorem fused_chart_at_digit (D : ChartTests) (x y : Matrix) (n : ℕ)
    (k i : Fin (n+1)) (hab : x k.val n ≠ y k.val n) :
    sharedRead k.val (fused D x) (fused D y) ∈ D.run k.val i.val := by
  have w := (Classical.choose_spec (Classical.choose_spec
    (exists_stage_bank D n (chartStage D n).len (chartStage D n).finite_len
      (chartStage D n).read))).2.2
  apply w k i (past x n) (past y n) (symbol x n) (symbol y n) hab
  · intro j
    exact PiNat.mem_cylinder_iff.mpr fun t ht => fused_agrees D (n+1) x j t ht
  · intro j
    exact PiNat.mem_cylinder_iff.mpr fun t ht => fused_agrees D (n+1) y j t ht

/-- The actual Shani pair-chart fusion conclusion. This is not the dichotomy:
the latter additionally extracts a finite-prefix factor if a chart is generically positive. -/
theorem fused_chart_of_not_eZero (D : ChartTests) (x y : Matrix) {k : ℕ}
    (hk : ¬ CubeTrace.E0 (x k) (y k)) :
    sharedRead k (fused D x) (fused D y) ∈ ⋂ i, D.run k i := by
  apply mem_iInter.mpr
  intro i
  have hex : ∃ n, max k i ≤ n ∧ x k n ≠ y k n := by
    by_contra! h
    exact hk ((CubeTrace.e0_iff_eventual _ _).mpr ⟨_, h⟩)
  obtain ⟨n, hn, hne⟩ := hex
  exact fused_chart_at_digit D x y n ⟨k, Nat.lt_succ_of_le ((Nat.le_max_left _ _).trans hn)⟩
    ⟨i, Nat.lt_succ_of_le ((Nat.le_max_right _ _).trans hn)⟩ hne

#print axioms continuous_fused
#print axioms fused_row_congr
#print axioms fused_eThree_hom
#print axioms fused_chart_of_not_eZero
end InvariantsUniversality.MarkedFreeze

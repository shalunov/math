module
public import CycleTails

@[expose] public section
namespace InvariantsUniversality.BorelCycles
open scoped Classical Coordinates LevelDivision.Code LevelDivision SuccessiveRoots BorelTensors
open Function Set MeasureTheory Coordinates LevelDivision LevelDivision.Code BorelTensors KunenBorel
noncomputable section
set_option synthInstance.maxSize 512

/-! §16.2.6, adic records. The finite-order and infinite-order letters use
disjoint tags in one alphabet. The order 0 denotes an infinite cyclic group.
A word at level k represents the input modulo k! on both components. -/

abbrev MixedTag := Option (PrimeNat × PositiveNat)
scoped instance mixedTagSpace : MeasurableSpace MixedTag := ⊤
scoped instance mixedTagDiscrete : DiscreteMeasurableSpace MixedTag :=
  inferInstanceAs (@DiscreteMeasurableSpace _ ⊤)

def mixedOrder : MixedTag → ℕ
  | none => 0
  | some (p,a) => p.val ^ a.val

theorem mixedTag_measurable : Measurable mixedOrder := measurable_of_countable _

abbrev MixedLabel := MixedTag × Cantor
abbrev labelOrder (x : MixedLabel) := mixedOrder x.1
abbrev W := CyclicSum labelOrder

def bLabel (i : BIndex CantorLex) : MixedLabel :=
  (some (i.1, i.2.1), ofLex i.2.2)

def freeLabel (x : CantorLex) : MixedLabel := (none, ofLex x)

theorem bLabel_measurable : Measurable bLabel := by
  have h : Measurable (fun x : BIndex CantorLex => (some (x.1,x.2.1) : MixedTag)) :=
    (measurable_of_countable (some : PrimeNat × PositiveNat → MixedTag)).comp
      (measurable_fst.prodMk measurable_snd.fst)
  exact h.prodMk ((comap_measurable (ofLex : CantorLex → Cantor)).comp measurable_snd.snd)

theorem freeLabel_measurable : Measurable freeLabel :=
  measurable_const.prodMk (comap_measurable (ofLex : CantorLex → Cantor))

def inB : B CantorLex →+ W :=
  cyclicAssemble (fun i => cyclicGenerator labelOrder (bLabel i)) (fun i => by
    change labelOrder (bLabel i) • cyclicGenerator labelOrder (bLabel i) = 0
    unfold cyclicGenerator
    rw [← map_nsmul, cyclicCoeff_killed, map_zero])

def inFree : (CantorLex →₀ ℤ) →+ W :=
  assemble (fun x => cyclicGenerator labelOrder (freeLabel x))

theorem inB_generator (i : BIndex CantorLex) :
    inB (cyclicGenerator BOrder i) = cyclicGenerator labelOrder (bLabel i) :=
  cyclicAssemble_generator _ _ _

theorem inFree_single (x : CantorLex) :
    inFree (Finsupp.single x 1) = cyclicGenerator labelOrder (freeLabel x) := by
  rw [inFree, assemble_single, one_smul]

def renameWord {X : Type} (f : X → MixedLabel) (p : Raw X ℤ) : Raw MixedLabel ℤ :=
  (p.1, fun i => (f (p.2 i).1, (p.2 i).2))

theorem renameWord_measurable {X : Type} [MeasurableSpace X]
    {f : X → MixedLabel} (hf : Measurable f) : Measurable (renameWord f) :=
  measurable_fst.prodMk (Measurable.of_eval fun i =>
    (hf.comp (rawEntry_measurable i).fst).prodMk (rawEntry_measurable i).snd)

theorem renameWord_pack {X : Type} (f : X → MixedLabel) (p : Raw X ℤ) :
    cyclicPack labelOrder (pack (renameWord f p)) =
      assemble (fun i => cyclicGenerator labelOrder (f i)) (pack p) := by
  simp only [renameWord, cyclicPack, pack, map_sum, assemble_single]
  rfl

def approxRaw (k : ℕ) (x : Adic) : Raw MixedLabel ℤ :=
  rawAppend (renameWord bLabel (canonicalCode (cyclicIntegerWord BOrder BOrder_pos
    (clippedCyclicTruncation BOrder BOrder_pos k.factorial (Nat.factorial_pos k) x.1))).val)
    (renameWord freeLabel (canonicalCode (freeTruncation k.factorial (Nat.factorial_pos k) x.2)).val)

theorem approxRaw_measurable (k : ℕ) : Measurable (approxRaw k) := by
  have hb := (clippedCyclicTruncation_digits_measurable bIndex_measurable_lt BOrder
    BOrder_pos BOrder_measurable k.factorial (Nat.factorial_pos k)).subtype_coe
  have hB := (finsupp_mapRange_measurable bIndex_measurable_lt (fun a : ℕ => (a : ℤ)) rfl
    (measurable_of_countable _)).comp hb
  have hF := freeTruncation_measurable cantorLex_measurable_lt k.factorial (Nat.factorial_pos k)
  have h₁ := (renameWord_measurable bLabel_measurable).comp
    (measurable_subtype_coe.comp (canonicalCode_measurable.comp hB))
  have h₂ := (renameWord_measurable freeLabel_measurable).comp
    (measurable_subtype_coe.comp (canonicalCode_measurable.comp hF))
  exact rawAppend_measurable.comp ((h₁.comp measurable_fst).prodMk (h₂.comp measurable_snd))

abbrev approx (k : ℕ) (x : Adic) : W := cyclicPack labelOrder (pack (approxRaw k x))

theorem approx_split (k : ℕ) (x : Adic) :
    approx k x =
      inB (clippedCyclicTruncation BOrder BOrder_pos k.factorial (Nat.factorial_pos k) x.1) +
      inFree (freeTruncation k.factorial (Nat.factorial_pos k) x.2) := by
  rw [approx, approxRaw, rawAppend_pack, map_add, renameWord_pack, renameWord_pack,
    pack_canonicalCode, pack_canonicalCode]
  congr 1
  exact (cyclicAssemble_pack _ _ _).symm.trans (congrArg inB (cyclicPack_integerWord _ _ _))

theorem approx_refines (x : Adic) {k l : ℕ} (h : k ≤ l) :
    ∃ d : W, approx l x - approx k x = k.factorial • d := by
  have hkl := Nat.factorial_dvd_factorial h
  obtain ⟨b,hb⟩ := clippedCyclicTruncation_refines BOrder BOrder_pos
    (Nat.factorial_pos k) (Nat.factorial_pos l) hkl x.1
  obtain ⟨f,hf⟩ := freeTruncation_refines (Nat.factorial_pos k) (Nat.factorial_pos l) hkl x.2
  refine ⟨-(inB b + inFree f), ?_⟩
  rw [← neg_sub, approx_split, approx_split, add_sub_add_comm, ← map_sub, ← map_sub,
    hb, hf, map_nsmul, map_nsmul, smul_neg, nsmul_add]

theorem approx_add (x y : Adic) (k : ℕ) :
    ∃ d : W, approx k (x+y) - (approx k x + approx k y) = k.factorial • d := by
  obtain ⟨b,hb⟩ := clippedCyclicTruncation_add BOrder BOrder_pos
    k.factorial (Nat.factorial_pos k) x.1 y.1
  obtain ⟨f,hf⟩ := freeTruncation_add k.factorial (Nat.factorial_pos k) x.2 y.2
  refine ⟨inB b + inFree f, ?_⟩
  rw [approx_split, approx_split, approx_split, Prod.fst_add, Prod.snd_add,
    add_add_add_comm (inB _) (inFree _) (inB _), add_sub_add_comm, ← map_add, ← map_add,
    ← map_sub, ← map_sub, hb, hf, map_nsmul, map_nsmul, nsmul_add]

#print axioms mixedTag_measurable
#print axioms bLabel_measurable
#print axioms freeLabel_measurable
#print axioms inB_generator
#print axioms inFree_single
#print axioms renameWord_measurable
#print axioms renameWord_pack
#print axioms approxRaw_measurable
#print axioms approx_split
#print axioms approx_refines
#print axioms approx_add

end
end InvariantsUniversality.BorelCycles

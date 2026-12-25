import IU232Ranks
import IU743RelativeTupleCodes

open Set Filter Function MeasureTheory MeasureTheory.Measure Ordinal
open scoped Classical
namespace InvariantsUniversality.PrimeExtension.SingleRows
noncomputable section

theorem published : Published (@backForth) :=
  ⟨structureIso_equivalence, @tupleTypesIncluded.trans, @backForth_iso,
    @backForth_borel, relative_tuple_list⟩

inductive Reading where
  | probability
  | category

def law : Reading → Law
  | .probability => haar JPCube.fairHaar JPCube.fairHaar_translate
  | .category => category

def rowLaw : Reading → Filter (Rows × Rows)
  | .probability =>
    let ν := infinitePi (fun _ : ℕ => JPCube.fairHaar)
    ae (ν.prod ν)
  | .category => residual (Rows × Rows)

theorem reshape (r : Reading) : Filter.map (Prod.map rankUnpack rankUnpack) (law r).two =
    rowLaw r := by
  cases r
  · exact rows_haar JPCube.fairHaar JPCube.fairHaar_translate
  · exact rows_category

theorem raw_mix (s : Set ℕ) (y x : Cantor) :
    rawRowSplice (boolCode s) y x = mix s y x := by
  funext i
  simp only [rawRowSplice,boolCode,jpRow,mix]
  exact if_congr decide_eq_true_iff rfl rfl

def Agree (a : CountableRank) (M N : StructureTape) :=
  ∀ b : Ordinal.{0}, b ≤ a.val → tupleTypesIncluded b M N ∧ tupleTypesIncluded b N M

variable {σ : Action} {r : Reading} {F : Cantor → StructureTape}

theorem bounded (ls : LeastSupport (law r) σ) (m : Measurable F)
    (sym : ∀ x y, Moves σ x y → structureIso (F x) (F y))
    (single : ∀ n, ∀ᶠ p in (law r).two,
      structureIso (F p.1) (F (rawRowSplice (boolCode {n}) p.2 p.1)))
    (a : CountableRank) :
    (∃ z, ∀ᶠ x in (law r).one, Agree a (F x) (F z)) ∧
    (∀ᶠ p in (law r).two, Agree a (F p.1) (F p.2)) ∧
    StructureRankZeroPair F a ∈ (law r).two := by
  simp only [raw_mix] at single
  have h := independent published ls m sym single a
  exact ⟨bank published ls m sym single a,h,h.mono fun _ hp => at_empty hp⟩

theorem arrays (ls : LeastSupport (law r) σ) {f : Rows → StructureTape} (m : Measurable f)
    (sym : ∀ X Y, RowAction σ X Y → structureIso (f X) (f Y))
    (single : ∀ n, ∀ᶠ p in rowLaw r, structureIso (f p.1) (f (replace {n} p.1 p.2)))
    (a : CountableRank) :
    (∃ Z, ∀ᶠ x in (law r).one, Agree a (f (rankUnpack x)) (f Z)) ∧
    (∀ᶠ p in rowLaw r, Agree a (f p.1) (f p.2)) ∧
    StructureRankZeroPair (f ∘ rankUnpack) a ∈ (law r).two := by
  rw [← reshape r] at single ⊢
  obtain ⟨⟨z,hz⟩,hp,h⟩ := bounded ls (m.comp rows.measurable) (row_symmetry sym)
    (by simp only [raw_mix]; exact fun n => row_single (L := law r) (single n)) a
  exact ⟨⟨rankUnpack z,hz⟩,eventually_map.mpr hp,h⟩

theorem infinite_rows (ls : LeastSupport (law r) σ) {f : Rows → StructureTape}
    (m : Measurable f) (sym : ∀ X Y, RowAction σ X Y → structureIso (f X) (f Y))
    {s : Set ℕ} (hs : s.Infinite)
    (single : ∀ n ∈ s, ∀ᶠ p in rowLaw r, structureIso (f p.1) (f (replace {n} p.1 p.2)))
    (a : CountableRank) :
    (∀ᶠ p in rowLaw r, Agree a (f p.1) (f (replace s p.1 p.2))) ∧
    (∀ᶠ p in (law r).two, (p.1,rawRowSplice (boolCode s) p.2 p.1) ∈
      StructureRankZeroPair (f ∘ rankUnpack) a) := by
  have cf : CanFreeze (law r) := by
    cases r
    · exact haar_canFreeze JPCube.fairHaar JPCube.fairHaar_translate
    · exact category_canFreeze
  rw [← reshape r] at single ⊢
  have h := on_rows published cf ls (m.comp rows.measurable) (row_symmetry sym) hs
    (fun n hn => row_single (single n hn)) a
  refine ⟨eventually_map.mpr (h.mono fun p hp => ?_),h.mono fun p hp => ?_⟩
  · change Agree a (f (rows p.1)) (f (replace s (rows p.1) (rows p.2)))
    rw [← rows_mix]
    exact hp
  · rw [raw_mix]
    exact at_empty hp

end
#print axioms published
#print axioms reshape
#print axioms raw_mix
#print axioms bounded
#print axioms arrays
#print axioms infinite_rows
end InvariantsUniversality.PrimeExtension.SingleRows

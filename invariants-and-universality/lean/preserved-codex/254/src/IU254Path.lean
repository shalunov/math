import IU254FreshBox
import IU254MarkedRefinement

open Set Filter Function TopologicalSpace
open scoped Topology

namespace InvariantsUniversality.LeastSupports.IdealField

/-- One finite level of the paired columns. The same target and
reference base serve all current columns, each with its own prefix. -/
structure Level {L Y : Type} [MetricSpace Y] (I : CellBase L → Set (Set Y))
    (W : Set ((CellBase L × Y) × Witness)) where
  ι : Type
  fin : Fintype ι
  cols : Parameters L → ι → CellBase L
  idx : CellBase L → ι
  word : ι → Word
  base : Set (Parameters L)
  target : Set Y
  used : Finset (SlotIndex L)
  cap : ℕ
  clopen : IsClopen base
  ne : base.Nonempty
  opened : IsOpen target
  cont : ∀ i, Continuous (fun d => cols d i)
  ignore : ∀ d e : Parameters L, d.1 = e.1 →
    (∀ s ∈ used, d.2 s = e.2 s) → cols d = cols e
  translate : ∀ s d a i k, cols (slotTranslate s d) a i k =
    Bool.xor (cols d a i k) (slotShift s d.2 i k)
  pos : ∀ a : Ordinal.{0}, (Iio a).Countable → ∀ᶠ d in residual (Parameters L),
    d ∈ base → {y | y ∈ target ∧ ∀ i, (cols d i,y) ∈ stage W a (word i)} ∉ I d.1

variable {L Y : Type} [MetricSpace Y] {I : CellBase L → Set (Set Y)}
    {W : Set ((CellBase L × Y) × Witness)}

theorem initial_level (hI : SigmaIdealField I) {R : Set (CellBase L × Y)}
    (hW : projectionAt W emptyWord = R) (hR : ∀ x, {y | (x,y) ∈ R} ∉ I x) :
    ∃ l : Level I W, (∀ x, l.word (l.idx x) = emptyWord) ∧
      ∀ d x, l.cols d (l.idx x) = d.1 := by
  have hp (a : Ordinal.{0}) (d : Parameters L) :
      {y | y ∈ (univ : Set Y) ∧ ∀ _i : Unit, (d.1,y) ∈ stage W a emptyWord} ∉ I d.1 := by
    have h := initial_patch_positive hI hR hW (Prod.fst : Parameters L → CellBase L) a
    have hd := Set.eq_univ_iff_forall.1 h d ()
    simpa only [patch,Finset.mem_singleton,true_implies] using hd
  refine ⟨⟨Unit,inferInstance,fun d _ => d.1,fun _ => (),fun _ => emptyWord,univ,univ,
    ∅,0,isClopen_univ,univ_nonempty,isOpen_univ,fun _ => continuous_fst,
    fun _ _ h _ => funext fun _ => h,fun _ _ _ _ _ => rfl,
    fun a _ => Eventually.of_forall fun d _ => hp a d⟩,fun _ => rfl,fun _ _ => rfl⟩

theorem advance_level (l : Level I W) (e : ℕ ≃ (L × ℕ) × ℕ) (n : ℕ)
    (s : SlotIndex L) (_hs : s.1 = (e n).1) (_ht : max n l.cap ≤ s.2.1)
    (_hfresh : s ∉ l.used) (C : Set (Parameters L)) (hC : IsClopen C) (hne : C.Nonempty)
    (_hsub : C ⊆ l.base) (k : ℕ) (_hk : s.2.1 ≤ k)
    (_hmark : ∀ d ∈ C, slotShift s d.2 s.1 k = true)
    (T : Set Y) (hT : IsOpen T) (_hcl : closure T ⊆ l.target)
    (_hdiam : ∀ y ∈ T, ∀ z ∈ T, dist y z < 1 / ((n : ℝ) + 1))
    (f : l.ι × Bool → ℕ)
    (hpos : ∀ a : Ordinal.{0}, (Iio a).Countable → ∀ᶠ d in residual (Parameters L),
      d ∈ C → {y | y ∈ T ∧ ∀ i : l.ι × Bool, (doubleColumns s l.cols d i,y) ∈
        stage W a (child (l.word i.1) (f i))} ∉ I d.1) :
    ∃ l' : Level I W, l'.base = C ∧ l'.target = T ∧ l'.cap = k+1 ∧
      (∀ x, ∃ i, l'.word (l'.idx x) = child (l.word (l.idx x)) i) ∧
      ∀ d x i j, l'.cols d (l'.idx x) i j = Bool.xor (l.cols d (l.idx x) i j)
        (if x (e n).1 (e n).2 then slotShift s d.2 i j else false) := by
  classical
  let _ := l.fin
  have hi (d q : Parameters L) (h : d.1 = q.1)
      (hh : ∀ u ∈ insert s l.used, d.2 u = q.2 u) :
      doubleColumns s l.cols d = doubleColumns s l.cols q := by
    have hold (u) (hu : u ∈ l.used) := hh u (Finset.mem_insert_of_mem hu)
    have hshift : slotShift s d.2 = slotShift s q.2 := by
      funext i j
      simp only [slotShift,hh s (Finset.mem_insert_self _ _)]
    have he : (slotTranslate s d).1 = (slotTranslate s q).1 := by
      simp only [slotTranslate,h,hshift]
    funext a
    rcases a with ⟨b,c⟩
    cases c
    · exact congrFun (l.ignore d q h hold) b
    · exact congrFun (l.ignore _ _ he hold) b
  have ht (t : SlotIndex L) (d : Parameters L) (a : l.ι × Bool) (i : L × ℕ) (j : ℕ) :
      doubleColumns s l.cols (slotTranslate t d) a i j =
        Bool.xor (doubleColumns s l.cols d a i j) (slotShift t d.2 i j) := by
    rcases a with ⟨b,c⟩
    cases c
    · exact l.translate t d b i j
    · change l.cols (slotTranslate s (slotTranslate t d)) b i j =
        Bool.xor (l.cols (slotTranslate s d) b i j) (slotShift t d.2 i j)
      rw [l.translate,l.translate,l.translate]
      change Bool.xor (Bool.xor (l.cols d b i j) (slotShift t d.2 i j)) (slotShift s d.2 i j) = _
      rw [Bool.xor_assoc,Bool.xor_assoc,Bool.xor_comm (slotShift t d.2 i j)]
  let pick (x : CellBase L) := (l.idx x,x (e n).1 (e n).2)
  refine ⟨⟨l.ι × Bool,inferInstance,doubleColumns s l.cols,pick,
    fun i => child (l.word i.1) (f i),C,T,insert s l.used,k+1,hC,hne,hT,
    continuous_doubleColumns s l.cont,hi,ht,hpos⟩,rfl,rfl,rfl,
    fun x => ⟨f (pick x),rfl⟩,?_⟩
  intro d x i j
  change doubleColumns s l.cols d (l.idx x,x (e n).1 (e n).2) i j = _
  cases x (e n).1 (e n).2
  · exact (Bool.xor_false _).symm
  · exact l.translate s d (l.idx x) i j

#print axioms initial_level
#print axioms advance_level

end InvariantsUniversality.LeastSupports.IdealField

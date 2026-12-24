import IUHyperfiniteTailGeometryStock
import IUHyperfiniteFiniteClassRowsStock

namespace InvariantsUniversality.HyperfiniteFlips
open Set Filter Function MeasureTheory
open scoped ENNReal Topology
open JPCube (Cantor fairHaar)
open Chapter4.Eggleston (fillCantorPrefix fillCantorPrefix_continuous)

universe u

abbrev Word := List Bool
scoped instance wordMeasurable : MeasurableSpace Word := ⊤
scoped instance wordSingleton : MeasurableSingletonClass Word := ⟨fun _ => trivial⟩

def Word.read (w : Word) (i : ℕ) : Bool := w[i]?.getD false

def Word.fill (w : Word) (t : Cantor) : Cantor :=
  fillCantorPrefix w.length w.read t

def Word.ofBits (n : ℕ) (a : Cantor) : Word :=
  List.ofFn fun i : Fin n => a i

theorem Word.ofBits_length (n : ℕ) (a : Cantor) : (Word.ofBits n a).length = n := by
  simp [Word.ofBits]

theorem Word.read_ofBits {n : ℕ} (a : Cantor) {i : ℕ} (hi : i < n) :
    (Word.ofBits n a).read i = a i := by
  rw [Word.read,Word.ofBits,List.getElem?_eq_getElem (by simp [hi]),
    Option.getD_some,List.getElem_ofFn]

theorem Word.fill_ofBits (n : ℕ) (a t : Cantor) :
    (Word.ofBits n a).fill t = fillCantorPrefix n a t := by
  funext i
  by_cases hi : i < n
  · simp [Word.fill,Word.ofBits_length,fillCantorPrefix,hi,Word.read_ofBits a hi]
  · simp [Word.fill,Word.ofBits_length,fillCantorPrefix,hi]

theorem Word.read_append_left (a b : Word) {i : ℕ} (hi : i < a.length) :
    (a ++ b).read i = a.read i := by simp [Word.read,List.getElem?_append_left,hi]

theorem Word.read_append_right (a b : Word) {i : ℕ} (hi : a.length ≤ i) :
    (a ++ b).read i = b.read (i-a.length) := by
  simp [Word.read,List.getElem?_append_right,hi]

theorem Word.fill_append (a b : Word) (t : Cantor) :
    (a ++ b).fill t = a.fill (b.fill t) := by
  funext i
  simp only [Word.fill,fillCantorPrefix,List.length_append]
  by_cases h₁ : i < a.length
  · rw [ite_eq_left (by omega),ite_eq_left h₁,Word.read_append_left a b h₁]
  rw [ite_eq_right h₁]
  by_cases h₂ : i < a.length + b.length
  · have h₃ : i-a.length < b.length := by omega
    rw [ite_eq_left h₂,ite_eq_left h₃,Word.read_append_right a b (by omega)]
  · have h₃ : ¬i-a.length < b.length := by omega
    simp only [ite_eq_right h₂,ite_eq_right h₃,Nat.sub_sub]

theorem Word.fill_continuous (w : Word) : Continuous w.fill :=
  fillCantorPrefix_continuous _ _

theorem Word.fill_measurable : Measurable (fun p : Word × Cantor => p.1.fill p.2) :=
  measurable_choice_at (c := Prod.fst) measurable_fst
    (b := fun (w : Word) (p : Word × Cantor) => w.fill p.2)
    (fun w => w.fill_continuous.measurable.comp measurable_snd)

section
variable {X : Type u} [MeasurableSpace X]
variable {F G : Setoid X}

def residual (F : Setoid X) (K : Set (X × Cantor)) (w : X → Word)
    (x : X) : Set Cantor := {z | ∀ y, F x y → (y,(w y).fill z) ∈ K}

omit [MeasurableSpace X] in
theorem residual_same (K : Set (X × Cantor)) (w : X → Word) {x y : X} (h : F x y) :
    residual F K w x = residual F K w y := by
  ext z
  exact ⟨fun h₁ a ha => h₁ a (F.trans h ha),fun h₂ a ha => h₂ a (F.trans (F.symm h) ha)⟩

theorem residual_measurable (d : DJK.PresentedRows F) {K : Set (X × Cantor)} (hK : MeasurableSet K)
    {w : X → Word} (hw : Measurable w) :
    MeasurableSet {p : X × Cantor | p.2 ∈ residual F K w p.1} := by
  have he : {p : X × Cantor | p.2 ∈ residual F K w p.1} =
      ⋂ i : ℕ, {p | i < (d.row p.1).length}ᶜ ∪
        {p | (rowRead d i p.1,(w (rowRead d i p.1)).fill p.2) ∈ K} := by
    ext p
    simp only [residual,mem_ofPred_eq,mem_iInter,mem_union,mem_compl_iff]
    constructor
    · intro h i
      by_cases hi : i < (d.row p.1).length
      · exact Or.inr (h _ ((rowRelation_iff d _ _).mpr ⟨i,hi,rfl⟩))
      · exact Or.inl hi
    · intro h y hy
      obtain ⟨i,hi,rfl⟩ := (rowRelation_iff d _ _).mp hy
      exact (h i).resolve_left (not_not_intro hi)
  rw [he]
  apply MeasurableSet.iInter
  intro i
  have hlen : Measurable (fun p : X × Cantor => (d.row p.1).length) :=
    (rowLength_measurable d).comp measurable_fst
  have hm : Measurable (fun p : X × Cantor => rowRead d i p.1) :=
    (rowRead_measurable d i).comp measurable_fst
  exact (measurableSet_lt measurable_const hlen).compl.union
    ((hm.prodMk (Word.fill_measurable.comp ((hw.comp hm).prodMk measurable_snd))) hK)

structure Stage (F : Setoid X) (K : Set (X × Cantor)) where
  word : X → Word
  measurable_word : Measurable word
  length_same : ∀ {x y}, F x y → (word x).length = (word y).length
  residual_pos : ∀ x, 0 < fairHaar (residual F K word x)

structure StageStep (K : Set (X × Cantor)) (s : Stage F K) (t : Stage G K) : Prop where
  grows : ∀ x, (s.word x).length < (t.word x).length
  appended : ∀ x, ∃ q, t.word x = s.word x ++ q
  same_suffix : ∀ {x y}, F x y → ∃ q, t.word x = s.word x ++ q ∧ t.word y = s.word y ++ q

end

#print axioms Word.fill_append
#print axioms residual_measurable
end InvariantsUniversality.HyperfiniteFlips

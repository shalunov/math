import JumpData

open Set Filter Function TopologicalSpace MeasureTheory
open scoped Topology
open InvariantsUniversality.LeastSupports.IdealField

namespace InvariantsUniversality.LeastSupports.IdealJumpPortable

/-- Each patch j is assigned one cylinder on the source, and one
clopen summand on the target. Finitely many have started by time n. -/
structure Plan {L : Type} [Countable L] (e : ℕ ≃ (L × ℕ) × ℕ)
    (Y P : Type) [MetricSpace Y] [MeasurableSpace Y] where
  I : CellBase L → Set (Set Y)
  ideal : SigmaIdealField I
  inv : ∀ x y, sameP x y → I x = I y
  ccc : ∀ x, BorelCCC I x
  test : BorelPositivity.{0} I
  W : Set ((CellBase L × Y) × Witness)
  closed : IsClosed W
  start : P → ℕ
  finite : ∀ n, Finite {j // start j ≤ n}
  tag : P → Set Y
  clopen : ∀ j, IsClopen (tag j)
  positive : ∀ j x, {y | y ∈ tag j ∧ (x,y) ∈ projectionAt W emptyWord} ∉ I x
  route : P → CellBase L → CellBase L
  fixed : ∀ j x y i, i < start j →
    route j x (e i).1 (e i).2 = route j y (e i).1 (e i).2

/-- Columns are finite. The roster of j is the image of its source
cylinder in the current column index. Positivity is stored only after
activation, so the next batch still has its original witness words. -/
structure Frame {L Y P : Type} [Countable L] [MetricSpace Y] [MeasurableSpace Y]
    {e : ℕ ≃ (L × ℕ) × ℕ} (a : Plan e Y P) (n : ℕ) where
  ι : Type
  fin : Fintype ι
  idx : CellBase L → ι
  cols : Parameters L → ι → CellBase L
  base : Set (Parameters L)
  used : Finset (SlotIndex L)
  cap : ℕ
  clopen : IsClopen base
  ne : base.Nonempty
  cont : ∀ i, Continuous (fun d => cols d i)
  ignore : ∀ d b : Parameters L, d.1 = b.1 →
    (∀ s ∈ used, d.2 s = b.2 s) → cols d = cols b
  translate : ∀ s d b i k, cols (slotTranslate s d) b i k =
    Bool.xor (cols d b i k) (slotShift s d.2 i k)
  atBase : ∀ d i, a.I (cols d i) = a.I d.1
  agree : ∀ x y, (∀ i < n, x (e i).1 (e i).2 = y (e i).1 (e i).2) → idx x = idx y
  U : P → Set Y
  p : P → ι → Word
  opened : ∀ j, IsOpen (U j)
  init : ∀ j, n ≤ a.start j → U j = a.tag j ∧ ∀ i, p j i = emptyWord
  pos : ∀ j, a.start j < n → ∀ α : Ordinal.{0}, (Iio α).Countable →
    ∀ᶠ d in residual (Parameters L), d ∈ base →
      {y | y ∈ U j ∧ ∀ x, (cols d (idx (a.route j x)), y) ∈
        stage a.W α (p j (idx (a.route j x)))} ∉ a.I d.1

variable {L Y P : Type} [Countable L] [MetricSpace Y] [MeasurableSpace Y]
  {e : ℕ ≃ (L × ℕ) × ℕ} {a : Plan e Y P} {n : ℕ}

def startFrame (a : Plan e Y P) : Frame a 0 where
  ι := Unit
  fin := inferInstance
  idx := fun _ => ()
  cols := fun d _ => d.1
  base := univ
  used := ∅
  cap := 0
  clopen := isClopen_univ
  ne := univ_nonempty
  cont := fun _ => continuous_fst
  ignore := fun _ _ h _ => funext fun _ => h
  translate := fun _ _ _ _ _ => rfl
  atBase := fun _ _ => rfl
  agree := fun _ _ _ => rfl
  U := a.tag
  p := fun _ _ => emptyWord
  opened := fun j => (a.clopen j).isOpen
  init := fun _ _ => ⟨rfl,fun _ => rfl⟩
  pos := fun _ h => (Nat.not_lt_zero _ h).elim

namespace Frame
variable (l : Frame a n)

noncomputable def roster (j : P) : Finset l.ι := by
  classical
  let _ := l.fin
  exact Finset.univ.filter (fun i => ∃ x, l.idx (a.route j x) = i)

theorem roster_iff (j : P) (i : l.ι) :
    i ∈ l.roster j ↔ ∃ x, l.idx (a.route j x) = i := by
  classical
  let _ := l.fin
  simp only [roster,Finset.mem_filter,Finset.mem_univ,true_and]

/-- Newly activated patches refer to one column, even though other
patches may already have branched many times. -/
theorem current (j : P) (hj : a.start j ≤ n) (α : Ordinal.{0}) (hα : (Iio α).Countable) :
    ∀ᶠ d in residual (Parameters L), d ∈ l.base →
      patch a.W l.cols l.roster l.U l.p α j d ∉ a.I d.1 := by
  rcases hj.eq_or_lt with he | h
  · apply Eventually.of_forall
    intro d _ hsmall
    let z : CellBase L := fun _ _ => false
    let i := l.idx (a.route j z)
    apply a.positive j (l.cols d i)
    rw [l.atBase]
    refine a.ideal.down _ ?_ hsmall
    intro y hy
    obtain ⟨hu,hp⟩ := l.init j he.ge
    refine ⟨hu.symm ▸ hy.1,?_⟩
    intro b hb
    obtain ⟨x,rfl⟩ := (l.roster_iff j b).1 hb
    have hx : l.idx (a.route j x) = i :=
      l.agree _ _ (fun k hk => a.fixed j x z k (hk.trans_eq he.symm))
    rw [hp,hx]
    exact projectionAt_subset_stage _ _ _ hy.2
  · filter_upwards [l.pos j h α hα] with d hd
    intro hbase hs
    refine hd hbase (a.ideal.down _ ?_ hs)
    intro y hy
    refine ⟨hy.1,?_⟩
    intro b hb
    obtain ⟨x,rfl⟩ := (l.roster_iff j b).1 hb
    exact hy.2 x

end Frame

end InvariantsUniversality.LeastSupports.IdealJumpPortable

import L821Decoder

noncomputable section
namespace IU821Internal
open IUActualGroundForcing IUActualGroundForcing.Membership IU1082 ZFSet
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.LocalSelection
open InvariantsUniversality.JPCube (Cantor fairHaar)
open Context
variable {M : Z} {z : ZFModel M}

variable {X Y W : Type} [GameData M X] [GameData M Y] [GameData M W]
open InvariantsUniversality.Chapter8.ClassHitTests
open scoped ENNReal

/-- Inside the model the open-set tests quantify over its actual
natural numbers and finite binary words. Their agreement with the
external topology and fair measure follows from denseCode_iff and
budgetCode_iff, without requiring that every external tape be internal. -/
theorem IFun.denseTest {B : X → Marked M Word} (a : IFun z B) :
    IPred z (fun i => DenseCode (B i).val) := by
  let w := ((IFun.snd z X Word).up Word).up Word
  let t := (IFun.snd z (X × Word) Word).up Word
  let p := IFun.snd z ((X × Word) × Word) Word
  let b := ((a.up Word).up Word).up Word
  exact ((w.prefixOf t).and ((p.prefixOf t).and (b.mark p))).ex.ex.all

theorem IFun.budgetTest {B : X → Marked M Word} {n : X → ℕ}
    (a : IFun z B) (b : IFun z n) : IPred z (fun i => BudgetCode (B i).val (n i)) := by
  let j := IFun.snd z X ℕ
  let w := IFun.snd z (X × ℕ) Word
  have d := IFun.stageCount (B:=fun t : X × ℕ => (B t.1).val)
    (((a.up ℕ).up Word).mark w) j
  exact ((d.mul (b.pow2.up ℕ)).le j.pow2).all

theorem openSequence.internal (z : ZFModel M) {U : ℕ → Set Tape} (h : openSequence M U) :
    ∃ A : ℕ → Marked M Word, IFun z A ∧
      opensCode (fun n => (A n).val) ∈ M ∧ ∀ n, U n = basicOpen (A n).val := by
  obtain ⟨B,c,r⟩ := h
  have p : IPred z (fun t : ℕ × Word => B t.1 t.2) := ⟨c⟩
  exact ⟨p.fiber,p.collect,c,r⟩

theorem intersection_internal (z : ZFModel M) {U : ℕ → Set Tape} (h : openSequence M U) :
    IPred z (fun x : IC M => x.val ∈ ⋂ n, U n) := by
  obtain ⟨A,a,_,r⟩ := h.internal z
  have p := (a.comp (IFun.snd z (IC M) ℕ)).openSet (IFun.fst z (IC M) ℕ)
  refine p.all.congr fun x => ?_
  simp only [Set.mem_iInter,r]

theorem conull_certificate (z : ZFModel M) {E : ℕ → Set Tape} (h : openSequence M E)
    (small : ∀ n, fairHaar (E n) ≤ (2⁻¹ : ℝ≥0∞)^n) :
    pool M (fun x : IC M => x.val ∉ ⋂ n, E n) ∈ M ∧
    ∃ B : ℕ → Basis, opensCode B ∈ M ∧ (∀ n, E n = basicOpen (B n)) ∧
      IPred z (fun n => BudgetCode (B n) n) ∧ ∀ n, BudgetCode (B n) n := by
  obtain ⟨A,a,c,r⟩ := h.internal z
  refine ⟨(intersection_internal z h).not.mem,fun n => (A n).val,c,r,
    a.budgetTest (IFun.id z ℕ),fun n => (budgetCode_iff _ _).mpr ?_⟩
  rw [← r]
  exact small n

theorem comeager_certificate (z : ZFModel M) {D : ℕ → Set Tape} (h : openSequence M D)
    (dense : ∀ n, Dense (D n)) :
    pool M (fun x : IC M => x.val ∈ ⋂ n, D n) ∈ M ∧
    ∃ B : ℕ → Basis, opensCode B ∈ M ∧ (∀ n, D n = basicOpen (B n)) ∧
      IPred z (fun n => DenseCode (B n)) ∧ ∀ n, DenseCode (B n) := by
  obtain ⟨A,a,c,r⟩ := h.internal z
  refine ⟨(intersection_internal z h).mem,fun n => (A n).val,c,r,a.denseTest,
    fun n => (denseCode_iff _).mpr ?_⟩
  rw [← r]
  exact dense n

end IU821Internal


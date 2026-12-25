import Mathlib.Data.Fintype.Card
import IUGregoryActualDeltaBindPairStock
import IUGregoryActualDeltaRelabelSlotsStock
import Mathlib.Tactic.FinCases

open Set Function
open scoped Classical
universe u

namespace InvariantsUniversality.GregoryFragment
namespace DeltaFormula

def rawRunRowOver {n : ℕ} (dom i : Fin n) : DeltaFormula n :=
  bindActualPair i (fun up x _ => .mem x (up dom))

theorem realize_rawRunRowOver {D : Type u} (R : D → D → Prop)
    {n : ℕ} (dom i : Fin n) (t : Fin n → D) :
    (rawRunRowOver dom i).realize R t ↔ ∃ x y, R x (t dom) ∧ ModelsSetPair R (t i) x y := by
  unfold rawRunRowOver
  refine (realize_bindActualPair_of_exactRead R _ _ _ (fun x _ => R x (t dom)) ?_).trans ?_
  · intro s x r y
    simp [DeltaFormula.realize]
  · aesop

def rawRunHasArgument {n : ℕ} (g x : Fin n) : DeltaFormula n :=
  bExists g (fun up i => bindActualPair i (fun up' j _ => .equal j ((up' ∘ up) x)))

theorem realize_rawRunHasArgument {D : Type u} (R : D → D → Prop)
    {n : ℕ} (g x : Fin n) (t : Fin n → D) :
    (rawRunHasArgument g x).realize R t ↔ ∃ y, RawRunValue R (t g) (t x) y := by
  rw [rawRunHasArgument,realize_bExists]
  unfold RawRunValue
  have e (i : D) :
      (bindActualPair (Fin.last n) (fun up' j _ =>
        DeltaFormula.equal j ((up' ∘ Fin.castSucc) x))).realize R (Fin.snoc t i) ↔
        ∃ a b, ModelsSetPair R i a b ∧ a=t x := by
    refine (realize_bindActualPair_of_exactRead R _ _ _ (fun a _ => a=t x) ?_).trans ?_
    · intro s j r y
      simp [DeltaFormula.realize,Function.comp_apply]
    · simp
  simp only [e]
  aesop

def rawRunGraphOn {n : ℕ} (dom g : Fin n) : DeltaFormula n :=
  (bAll g (fun up i => rawRunRowOver (up dom) i)).and
    (bAll dom (fun up x => rawRunHasArgument (up g) x))

theorem realize_rawRunGraphOn {D : Type u} (R : D → D → Prop)
    {n : ℕ} (dom g : Fin n) (t : Fin n → D) :
    (rawRunGraphOn dom g).realize R t ↔ RawRunGraphOn R (t dom) (t g) := by
  simp [rawRunGraphOn,RawRunGraphOn,DeltaFormula.realize,realize_bAll,realize_rawRunRowOver,
    realize_rawRunHasArgument]

def rawRunGraphSub {n : ℕ} (g h : Fin n) : DeltaFormula n :=
  bAll g (fun up i => .mem i (up h))

theorem realize_rawRunGraphSub {D : Type u} (R : D → D → Prop)
    {n : ℕ} (g h : Fin n) (t : Fin n → D) :
    (rawRunGraphSub g h).realize R t ↔ ∀ i, R i (t g) → R i (t h) := by
  simp [rawRunGraphSub,DeltaFormula.realize,realize_bAll]

def runInstruction {m : ℕ} (q : DeltaFormula 6) (par x c g y w : Fin m) : DeltaFormula m :=
  q.relabelSlots ![par,x,c,g,y,w]

def rawRunCertified {m : ℕ} (q : DeltaFormula 6) (par bank rows x y : Fin m) : DeltaFormula m :=
  bExists bank (fun a c => bExists (a bank) (fun b g =>
    bExists ((b ∘ a) bank) (fun d w =>
      ((rawRunGraphOn ((d ∘ b) c) (d g)).and (rawRunGraphSub (d g) ((d ∘ b ∘ a) rows))).and
      (runInstruction q ((d ∘ b ∘ a) par) ((d ∘ b ∘ a) x)
        ((d ∘ b) c) (d g) ((d ∘ b ∘ a) y) w))))

def rawRunChart {m : ℕ} (q : DeltaFormula 6) (par bank rows : Fin m) : DeltaFormula m :=
  bAll rows (fun a i => bindActualPair i (fun b x y =>
    rawRunCertified q ((b ∘ a) par) ((b ∘ a) bank) ((b ∘ a) rows) x y))

end DeltaFormula

def RawRunCertified {D : Type u} (R : D → D → Prop) (q : DeltaFormula 6)
    (par bank rows x y : D) : Prop :=
  ∃ c, R c bank ∧ ∃ g, R g bank ∧ ∃ w, R w bank ∧
    (RawRunGraphOn R c g ∧ ∀ i, R i g → R i rows) ∧ q.realize R ![par,x,c,g,y,w]

def RawRunChart {D : Type u} (R : D → D → Prop) (q : DeltaFormula 6)
    (par bank rows : D) : Prop :=
  ∀ i, R i rows → ∃ x y, ModelsSetPair R i x y ∧ RawRunCertified R q par bank rows x y

theorem RawRunCertified.mono {D : Type u} {R : D → D → Prop} {q : DeltaFormula 6}
    {par bank rows bank' rows' x y : D}
    (hb : ∀ j, R j bank → R j bank') (hr : ∀ j, R j rows → R j rows') :
    RawRunCertified R q par bank rows x y → RawRunCertified R q par bank' rows' x y := by
  rintro ⟨c,hc,g,hg,w,hw,⟨hG,hS⟩,hQ⟩
  exact ⟨c,hb _ hc,g,hb _ hg,w,hb _ hw,⟨hG,fun i hi=> hr i (hS i hi)⟩,hQ⟩

theorem RawRunChart.step {D : Type u} {R : D → D → Prop} {q : DeltaFormula 6}
    {par bank rows x y : D} (h : RawRunChart R q par bank rows) (hv : RawRunValue R rows x y) :
    RawRunCertified R q par bank rows x y := by
  obtain ⟨i,hi,hp⟩ := hv
  obtain ⟨a,b,hp',hS⟩ := h i hi
  obtain ⟨e,f⟩ := hp.components_unique hp'
  exact e.symm ▸ f.symm ▸ hS

namespace DeltaFormula

theorem realize_runInstruction {D : Type u} (R : D→D→Prop)
    {m : ℕ} (q : DeltaFormula 6) (par x c g y w : Fin m) (t : Fin m→D) :
    (runInstruction q par x c g y w).realize R t ↔
      q.realize R ![t par,t x,t c,t g,t y,t w] := by
  unfold runInstruction
  rw [realize_relabelSlots]
  have e : t ∘ (![par,x,c,g,y,w] : Fin 6→Fin m) = ![t par,t x,t c,t g,t y,t w] := by
    funext i
    fin_cases i <;> simp [Function.comp_apply]
  rw [e]

theorem realize_rawRunCertified {D : Type u} (R : D→D→Prop)
    {m : ℕ} (q : DeltaFormula 6) (par bank rows x y : Fin m) (t : Fin m→D) :
    (rawRunCertified q par bank rows x y).realize R t ↔
      RawRunCertified R q (t par) (t bank) (t rows) (t x) (t y) := by
  simp only [rawRunCertified,RawRunCertified,realize_bExists,realize_rawRunGraphOn,
    realize_rawRunGraphSub,realize_runInstruction,DeltaFormula.realize,
    Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last]

theorem realize_rawRunChart {D : Type u} (R : D→D→Prop)
    {m : ℕ} (q : DeltaFormula 6) (par bank rows : Fin m) (t : Fin m→D) :
    (rawRunChart q par bank rows).realize R t ↔ RawRunChart R q (t par) (t bank) (t rows) := by
  rw [rawRunChart,realize_bAll]
  unfold RawRunChart
  have rowRead (i : D) :
      (bindActualPair (Fin.last m) (fun b x y =>
        rawRunCertified q ((b ∘ Fin.castSucc) par)
          ((b ∘ Fin.castSucc) bank) ((b ∘ Fin.castSucc) rows) x y)).realize
          R (Fin.snoc t i) ↔
        ∃ x y, ModelsSetPair R i x y ∧ RawRunCertified R q (t par) (t bank) (t rows) x y := by
    have hRead := realize_bindActualPair_of_exactRead R (Fin.last m)
      (fun b x y => rawRunCertified q ((b ∘ Fin.castSucc) par)
        ((b ∘ Fin.castSucc) bank) ((b ∘ Fin.castSucc) rows) x y)
      (Fin.snoc t i) (fun x y => RawRunCertified R q (t par) (t bank) (t rows) x y)
      (by intro sg x sr y
          simp only [realize_rawRunCertified,Function.comp_apply,Fin.snoc_castSucc,Fin.snoc_last])
    simpa only [Fin.snoc_last] using hRead
  simp only [rowRead]

/-- An actual pair of the physical proof bank and the physical row
chart is the entire bounded evidence for an input/output comparison.
It is not a witness defined by an evaluation outside the raw model. -/
def rawRunResultF (q : DeltaFormula 6) : DeltaFormula 4 :=
  bindActualPair 3 (fun up b g =>
    (rawRunChart q (up 0) b g).and (rawRunValue g (up 1) (up 2)))

theorem realize_rawRunResultF {D : Type u} (R : D→D→Prop)
    (q : DeltaFormula 6) (par x y packet : D) :
    (rawRunResultF q).realize R ![par,x,y,packet] ↔
      ∃ bank rows, ModelsSetPair R packet bank rows ∧
        RawRunChart R q par bank rows ∧ RawRunValue R rows x y := by
  unfold rawRunResultF
  refine realize_bindActualPair_of_exactRead R _ _ _ (fun b g => RawRunChart R q par b g ∧ RawRunValue R g x y) ?_
  · intro sg b sr g
    simp [DeltaFormula.realize,realize_rawRunChart,realize_rawRunValue]
end DeltaFormula
end InvariantsUniversality.GregoryFragment

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawRunChart
#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_rawRunResultF

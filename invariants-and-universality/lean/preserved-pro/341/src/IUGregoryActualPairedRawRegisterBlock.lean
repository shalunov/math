import IUGregoryActualDeltaRelabelSlotsStock
import IUGregoryActualBoundedRegisterBlock

namespace InvariantsUniversality.GregoryFragment.DeltaFormula

/-- Use an exact list of old slots followed by the contiguous registers.
The old list may omit or repeat ambient slots, without changing the order
or meaning of the newly bound physical registers. -/
def pairedRawRegisterSlots {n p k : ℕ} (old : Fin p→Fin n) :
    Fin (p+k)→Fin (n+k) := Fin.append (Fin.castAdd k ∘ old) (Fin.natAdd n)

private theorem pairedRawRegisterSlots_read {n p k : ℕ} (old : Fin p→Fin n)
    (t : Fin n→ℕ) (r : Fin k→ℕ) :
    Fin.append t r ∘ pairedRawRegisterSlots old = Fin.append (t ∘ old) r := by
  funext i
  refine Fin.addCases (fun j : Fin p => ?_) (fun j : Fin k => ?_) i
  · simp only [Function.comp_apply, pairedRawRegisterSlots, Fin.append_left]
  · simp only [Function.comp_apply, pairedRawRegisterSlots, Fin.append_right]

/-- An actual physical pair contains the graph and finite or infinite
roster of selectable values. Each numbered register has its own internal
bounded read, then the supplied bounded matrix executes on just its old
parameters and the actual values read. This supplies a formula, not an
unbounded semantic callback or an assumed matrix conclusion. -/
def bindPairedRawRegisterBlockF {n p : ℕ}
    (startAddr count : ℕ) (om certificate : Fin n) (old : Fin p→Fin n)
    (matrix : DeltaFormula (p+count)) : DeltaFormula n :=
  bindActualPair certificate fun up graph values =>
    bindRawRegisterBlockF startAddr (up om) graph values count
      (matrix.relabelSlots (pairedRawRegisterSlots (up ∘ old)))

theorem realize_bindPairedRawRegisterBlockF
    {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b, (∀ x, rawMem E x a ↔ rawMem E x b) → a=b)
    {n p : ℕ} (startAddr count : ℕ) (om certificate : Fin n) (old : Fin p→Fin n)
    (matrix : DeltaFormula (p+count)) (t : Fin n→ℕ) (hOm : t om=omega) :
    (bindPairedRawRegisterBlockF startAddr count om certificate old matrix).realize (rawMem E) t ↔
      ∃ (graph values : ℕ) (r : Fin count→ℕ), ModelsSetPair (rawMem E) (t certificate) graph values ∧
        (∀ i, rawMem E (r i) values ∧ RawRunValue (rawMem E) graph (nums (startAddr+i.val)) (r i)) ∧
        matrix.realize (rawMem E) (Fin.append (t ∘ old) r) := by
  let R := rawMem E
  let read : (Fin n→Fin (n+4))→Fin (n+4)→Fin (n+4)→DeltaFormula (n+4) :=
    fun up graph values =>
      bindRawRegisterBlockF startAddr (up om) graph values count
        (matrix.relabelSlots (pairedRawRegisterSlots (up ∘ old)))
  change (bindActualPair certificate read).realize R t ↔ _
  refine (realize_bindActualPair_of_exactRead R certificate read t (fun graph values =>
    ∃ r : Fin count→ℕ,
      (∀ i, R (r i) values ∧ RawRunValue R graph (nums (startAddr+i.val)) (r i)) ∧
      matrix.realize R (Fin.append (t ∘ old) r)) ?_).trans ?_
  · intro shell graph junk values
    let tt : Fin (n+4)→ℕ := Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc t shell) graph) junk) values
    let up : Fin n→Fin (n+4) := fun i => i.castSucc.castSucc.castSucc.castSucc
    let g := (Fin.last (n+1)).castSucc.castSucc
    let v := Fin.last (n+3)
    have atOmega : tt (up om) = omega := by
      simpa only [tt, up, Fin.snoc_castSucc] using hOm
    have takeGraph : tt g=graph := by simp only [tt, g, Fin.snoc_castSucc, Fin.snoc_last]
    have takeValues : tt v=values := by simp only [tt, v, Fin.snoc_last]
    have takeOld : tt ∘ (up ∘ old) = t ∘ old := by
      funext i
      simp only [Function.comp_apply, tt, up, Fin.snoc_castSucc]
    change (bindRawRegisterBlockF startAddr (up om) g v count
      (matrix.relabelSlots (pairedRawRegisterSlots (up ∘ old)))).realize (rawMem E) tt ↔ _
    rw [realize_bindRawRegisterBlockF H ext startAddr (up om) g v tt atOmega count]
    simp only [R, takeGraph, takeValues, realize_relabelSlots, pairedRawRegisterSlots_read, takeOld]
  · constructor
    · rintro ⟨g,s,p,r,fields,run⟩
      exact ⟨g,s,r,p,fields,run⟩
    · rintro ⟨g,s,r,p,fields,run⟩
      exact ⟨g,s,p,r,fields,run⟩

end InvariantsUniversality.GregoryFragment.DeltaFormula

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_bindPairedRawRegisterBlockF

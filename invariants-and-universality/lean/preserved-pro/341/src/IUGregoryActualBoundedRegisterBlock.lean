import IUGregoryActualRawRegisterBindStock
import Mathlib.Data.Fin.Tuple.Basic

namespace InvariantsUniversality.GregoryFragment.DeltaFormula

/-- Read consecutive actual registers from a common physical value set and
run graph. The last binder is installed first, so the resulting bounded
formula checks the registers in ascending address order and extends the
original assignment by exactly the tuple read from those registers. -/
def bindRawRegisterBlockF {n : ℕ} (startAddr : ℕ) (om graph values : Fin n) :
    (count : ℕ) → DeltaFormula (n+count) → DeltaFormula n
  | 0, body => body
  | count+1, body =>
    bindRawRegisterBlockF startAddr om graph values count
      (bindRawRegisterF (startAddr+count) (Fin.castAdd count om)
        (Fin.castAdd count graph) (Fin.castAdd count values) (fun _ _ => body))

/-- An accepted row in the common physical graph is checked at its actual
numeral address and is a member of the fixed physical witness set. No
functionality, totality, or absence of unrelated rows is imposed here:
the complete consumer may impose stronger requirements separately. -/
theorem realize_bindRawRegisterBlockF {E : ℕ→ℕ→Bool} {nums : ℕ→ℕ} {omega : ℕ}
    (H : OmegaStandard E nums omega)
    (ext : ∀ a b, (∀ x, rawMem E x a ↔ rawMem E x b) → a=b)
    (startAddr : ℕ) {n : ℕ} (om graph values : Fin n) (t : Fin n→ℕ) (hOm : t om=omega)
    (count : ℕ) (body : DeltaFormula (n+count)) :
    (bindRawRegisterBlockF startAddr om graph values count body).realize (rawMem E) t ↔
      ∃ r : Fin count→ℕ,
        (∀ i, rawMem E (r i) (t values) ∧ RawRunValue (rawMem E) (t graph) (nums (startAddr+i.val)) (r i)) ∧
        body.realize (rawMem E) (Fin.append t r) := by
  let R := rawMem E
  induction count with
  | zero =>
    change body.realize R t ↔ _
    have same (r : Fin 0→ℕ) : Fin.append t r = t := by
      funext i
      have hi : Fin.castAdd 0 i = i := Fin.ext rfl
      simpa only [hi] using Fin.append_left t r i
    constructor
    · intro h
      refine ⟨Fin.elim0, fun i => i.elim0, ?_⟩
      rwa [same]
    · rintro ⟨r, _, h⟩
      rwa [same] at h
  | succ count ih =>
    let step := bindRawRegisterF (startAddr+count) (Fin.castAdd count om)
      (Fin.castAdd count graph) (Fin.castAdd count values) (fun _ _ => body)
    change (bindRawRegisterBlockF startAddr om graph values count step).realize R t ↔ _
    refine (ih step).trans ?_
    have next (r : Fin count→ℕ) : step.realize R (Fin.append t r) ↔
        ∃ x, R x (t values) ∧ RawRunValue R (t graph) (nums (startAddr+count)) x ∧
          body.realize R (Fin.snoc (Fin.append t r) x) := by
      simpa only [step, Fin.append_left] using
        realize_bindRawRegisterF H ext (startAddr+count) (Fin.castAdd count om)
          (Fin.castAdd count graph) (Fin.castAdd count values) (fun _ _ => body)
          (Fin.append t r) ((Fin.append_left t r om).trans hOm)
    constructor
    · rintro ⟨r, reads, hs⟩
      obtain ⟨x, hx, row, hbody⟩ := (next r).mp hs
      refine ⟨Fin.snoc r x, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa only [R, Fin.snoc_last, Fin.val_last] using And.intro hx row
        · simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using reads j
      · simpa only [Fin.append_snoc] using hbody
    · rintro ⟨r, reads, hbody⟩
      let old : Fin count→ℕ := Fin.init r
      let x := r (Fin.last count)
      have joined : Fin.snoc old x = r := Fin.snoc_init_self r
      have last := reads (Fin.last count)
      refine ⟨old, fun i => reads i.castSucc, (next old).mpr ⟨x, last.1, last.2, ?_⟩⟩
      rwa [←Fin.append_snoc, joined]

end InvariantsUniversality.GregoryFragment.DeltaFormula

#print axioms InvariantsUniversality.GregoryFragment.DeltaFormula.realize_bindRawRegisterBlockF

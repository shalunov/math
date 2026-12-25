import IUGregoryActualRawBankDepends
import IUGregoryCanonicalRawTarskiTables

open Set Function
open scoped Classical
universe u v w

namespace InvariantsUniversality.GregoryFragment

/-- In the genuine well-founded case, read the actual external formula
at each dependent code address. Candidate verification remains local. -/
def RawBank.formulaStep (D : RawBank) (b : ℕ×ℕ)
    (below : ∀ a, D.Depends a b → Formula a.1) : Formula b.1 := by
  rcases b with ⟨n,i⟩
  exact match he : D.inst n i with
    | .equal j k => .equal j k
    | .relation _ l e => .relation l e
    | .neg j => .neg (below (n,j) (by simp [RawBank.Depends,he]))
    | .conjunction => .conjunction (fun j=>below (n,D.conjunct n i j)
        (by exact (show D.Depends (n,D.conjunct n i j) (n,i) by
          simpa only [RawBank.Depends,he] using
            (show ∃ k, (n,D.conjunct n i j)=(n,D.conjunct n i k) from ⟨j,rfl⟩))))
    | .existsOne j => .existsOne (below (n+1,j) (by simp [RawBank.Depends,he]))

noncomputable def RawBank.formulaOfWF (D : RawBank) (wf : WellFounded D.Depends)
    (n i : ℕ) : Formula n :=
  wf.fix (C:=fun b : ℕ×ℕ => Formula b.1) D.formulaStep (n,i)

theorem RawBank.formulaOfWF_codes (D : RawBank) (wf : WellFounded D.Depends) (n i : ℕ) :
    D.Codes i (D.formulaOfWF wf n i) := by
  suffices ∀ b : ℕ×ℕ, D.Codes b.2 (D.formulaOfWF wf b.1 b.2) from this (n,i)
  intro b
  induction b using wf.induction with
  | h b ih =>
    obtain ⟨n,i⟩ := b
    unfold RawBank.formulaOfWF
    rw [WellFounded.fix_eq]
    simp only [RawBank.formulaStep]
    split
    · exact .equal (by assumption)
    · exact .relation (by assumption)
    · rename_i j he
      exact .neg he (ih (n,j) (by simp [RawBank.Depends,he]))
    · rename_i he
      refine .conjunction he (fun j=>ih (n,D.conjunct n i j) ?_)
      simp only [RawBank.Depends,he]
      exact ⟨j,rfl⟩
    · rename_i j he
      exact .existsOne he (ih (n+1,j) (by simp [RawBank.Depends,he]))

theorem RawBank.Codes.read_unique {D : RawBank} {n i : ℕ} {p : Formula n}
    (h : D.Codes i p) {q : Formula n} (hq : D.Codes i q) : p=q := by
  induction h with
  | equal he =>
    cases hq <;> simp_all
  | relation he =>
    cases hq <;> simp_all
    exact HEq.symm he.2.2
  | neg he _ ih =>
    cases hq <;> simp_all
    exact ih (by assumption)
  | conjunction he _ ih =>
    cases hq with
    | conjunction _ hh =>
      congr 1
      funext j
      exact ih j (hh j)
    | _ => simp_all
  | existsOne he _ ih =>
    cases hq <;> simp_all
    exact ih (by assumption)

end InvariantsUniversality.GregoryFragment

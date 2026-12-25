import IUGregoryActualRawBankDepends
import IUGregoryActualDirectParserPhysicalSchema
import Mathlib.Logic.Relation
import Lean.Elab.Tactic.Omega

open Set Function
open scoped Classical
universe u v

namespace InvariantsUniversality.GregoryFragment

namespace RawBank
theorem support_depends_support {D : RawBank} (hD : D.HasTrueSupport)
    {n i m j : ℕ} (hi : i<4) (h : D.Depends (m,j) (n,i)) :
    j<4 := by
  have eq : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
  rcases eq with rfl|rfl|rfl|rfl
  · have he : D.inst n 0 = .neg 1 := hD n (0 : Fin 4)
    simp only [RawBank.Depends,he,Prod.mk.injEq] at h
    omega
  · have he : D.inst n 1 = .existsOne 2 := hD n (1 : Fin 4)
    simp only [RawBank.Depends,he,Prod.mk.injEq] at h
    omega
  · have he : D.inst n 2 = .neg 3 := hD n (2 : Fin 4)
    simp only [RawBank.Depends,he,Prod.mk.injEq] at h
    omega
  · cases n with
    | zero =>
      have he : D.inst 0 3 = .neg 1 := hD 0 (3 : Fin 4)
      simp only [RawBank.Depends,he,Prod.mk.injEq] at h
      omega
    | succ n =>
      have he : D.inst (n+1) 3 = .equal 0 0 := hD (n+1) (3 : Fin 4)
      simp [RawBank.Depends,he] at h


def UsesOnlySymbols (D : RawBank) (allowed : ℕ→ℕ→Prop) (n i : ℕ) : Prop :=
  ∀ m j, Relation.ReflTransGen D.Depends (m,j) (n,i) →
    ∀ k l (args : Fin k→Fin m), D.inst m j = .relation k l args → allowed k l

theorem UsesOnlySymbols.below {D : RawBank} {allowed : ℕ→ℕ→Prop} {n i m j : ℕ}
    (h : D.UsesOnlySymbols allowed n i) (hj : D.Depends (m,j) (n,i)) :
    D.UsesOnlySymbols allowed m j :=
  fun a b s=>h a b (s.tail hj)

theorem UsesOnlySymbols.root {D : RawBank} {allowed : ℕ→ℕ→Prop} {n i k l : ℕ}
    {args : Fin k→Fin n} (h : D.UsesOnlySymbols allowed n i)
    (hi : D.inst n i = .relation k l args) : allowed k l :=
  h n i .refl k l args hi

/-- The support rows are pure equality even at width zero, so they
pass every numerical signature discipline. -/
theorem support_usesOnlySymbols {D : RawBank} {allowed : ℕ→ℕ→Prop}
    (hD : D.HasTrueSupport) {n i : ℕ} (hi : i<4) :
    D.UsesOnlySymbols allowed n i := by
  intro m j reach k l e hj
  have small : ∀ a b : ℕ×ℕ, Relation.ReflTransGen D.Depends a b → b.2<4 → a.2<4 := by
    intro a b h
    induction h with
    | refl => exact id
    | @tail b c _ edge ih =>
      intro hc
      rcases a with ⟨m,i⟩
      rcases b with ⟨r,j⟩
      rcases c with ⟨s,k⟩
      exact ih (support_depends_support hD hc edge)
  have hj4 : j<4 := small (m,j) (n,i) reach hi
  have eq : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases eq with rfl|rfl|rfl|rfl
  · have he : D.inst m 0 = .neg 1 := hD m (0 : Fin 4)
    rw [he] at hj
    cases hj
  · have he : D.inst m 1 = .existsOne 2 := hD m (1 : Fin 4)
    rw [he] at hj
    cases hj
  · have he : D.inst m 2 = .neg 3 := hD m (2 : Fin 4)
    rw [he] at hj
    cases hj
  · cases m with
    | zero =>
      have he : D.inst 0 3 = .neg 1 := hD 0 (3 : Fin 4)
      rw [he] at hj
      cases hj
    | succ m =>
      have he : D.inst (m+1) 3 = .equal 0 0 := hD (m+1) (3 : Fin 4)
      rw [he] at hj
      cases hj


/-- The intended ω-coded language. Actual labels at positive numerals
stand for old relations; zero is reserved for real equality alone. -/
def OriginalNumeralSymbol (ns : ℕ→ℕ) (k l : ℕ) : Prop :=
  (∃ j,ns (j+1)=l) ∨ (l=ns 0 ∧ k=2)


end RawBank

theorem RawBank.UsesOnlySymbols.of_local {D : RawBank} {allowed : ℕ→ℕ→Prop} {n i : ℕ}
    (head : ∀ k l (e : Fin k→Fin n),D.inst n i=.relation k l e → allowed k l)
    (next : ∀ m j,D.Depends (m,j) (n,i) → D.UsesOnlySymbols allowed m j) :
    D.UsesOnlySymbols allowed n i := by
  intro m j path k l e he
  cases path with
  | refl => exact head k l e he
  | @tail b _ hTail hStep =>
    obtain ⟨bN,bI⟩ := b
    exact next bN bI hStep m j hTail k l e he

end InvariantsUniversality.GregoryFragment

import SharpInternalFoundation
set_option autoImplicit false
set_option warningAsError true
open IU16410
namespace IU13B2.Dyadic.InternalTree.Loom
private def nf (p : Formula) := Formula.imp p Formula.bot
private def cf (p q : Formula) := nf (.imp p (nf q))
private def ef (p : Formula) := nf (.all (nf p))
private def df (p q : Formula) : Formula := .imp (nf p) q
private def iffF (p q : Formula) := cf (.imp p q) (.imp q p)

private theorem cf_ok {M : Sets.{0}} {s : Nat → M.obj} (p q : Formula) :
    (cf p q).holds M.mem s ↔ p.holds M.mem s ∧ q.holds M.mem s := by
  classical
  simp [cf, nf, Formula.holds]
private theorem ef_ok {M : Sets.{0}} {s : Nat → M.obj} (p : Formula) :
    (ef p).holds M.mem s ↔ ∃ x, p.holds M.mem (push x s) := by
  classical
  simp [ef, nf, Formula.holds]
private theorem iffF_ok {M : Sets.{0}} {s : Nat → M.obj} (p q : Formula) :
    (iffF p q).holds M.mem s ↔ (p.holds M.mem s ↔ q.holds M.mem s) := by
  rw [iffF, cf_ok]
  exact ⟨fun h => ⟨h.1,h.2⟩, fun h => ⟨h.mp,h.mpr⟩⟩
private theorem df_ok {M : Sets.{0}} {s : Nat → M.obj} (p q : Formula) :
    (df p q).holds M.mem s ↔ p.holds M.mem s ∨ q.holds M.mem s := by
  classical
  change (¬ p.holds M.mem s → q.holds M.mem s) ↔ _
  constructor
  · intro h
    by_cases hp : p.holds M.mem s
    · exact Or.inl hp
    · exact Or.inr (h hp)
  · intro h hp
    exact h.elim (fun j => False.elim (hp j)) id

private def pairF (w x y : Nat) : Formula :=
  .all (iffF (.mem 0 (w+1)) (df (.eq 0 (x+1)) (.eq 0 (y+1))))
private theorem pairF_ok {M : Sets.{0}} {s : Nat → M.obj} (h : M.ZFC) (w x y : Nat) :
    (pairF w x y).holds M.mem s ↔ s w = M.pair (s x) (s y) := by
  simp only [pairF, Formula.holds, iffF_ok, df_ok, push]
  constructor
  · intro a
    apply h.ext
    intro z
    rw [h.pair_spec]
    exact a z
  · intro eq z
    exact eq.symm ▸ h.pair_spec (s x) (s y) z

private def atF (r x y : Nat) : Formula :=
  ef (ef (ef (cf (pairF 2 (x+3) (x+3))
    (cf (pairF 1 (x+3) (y+3)) (cf (pairF 0 2 1) (.mem 0 (r+3)))))))
private theorem atF_ok {M : Sets.{0}} {s : Nat → M.obj} (h : M.ZFC) (r x y : Nat) :
    (atF r x y).holds M.mem s ↔ M.atPair (s r) (s x) (s y) := by
  simp only [atF, cf_ok, ef_ok, pairF_ok h, Formula.holds, push]
  constructor
  · rintro ⟨a,b,t,rfl,rfl,rfl,k⟩
    exact k
  · intro k
    exact ⟨_,_,_,rfl,rfl,rfl,k⟩

/-- Exact pure membership-language formula: each nonempty internal
subset of variable D has a minimal element for variable R. -/
def internalMinimalFormula (D R : Nat) : Formula :=
  .all (.imp (.all (.imp (.mem 0 1) (.mem 0 (D+2))))
    (.imp (ef (.mem 0 1))
      (ef (cf (.mem 0 1) (.all (.imp (.mem 0 2) (nf (atF (R+3) 0 1))))))))

theorem internal_minimal_semantics {V : ZFCModel.{0}} (D R : Nat) (s : Nat → V.obj) :
    (internalMinimalFormula D R).holds V.mem s ↔
      ∀ A, V.sub A (s D) → (∃ i, V.mem i A) →
        ∃ i, V.mem i A ∧ ∀ j, V.mem j A → ¬ V.atPair (s R) j i := by
  simp only [internalMinimalFormula, Formula.holds, ef_ok, cf_ok, nf, atF_ok V.laws, push]
  rfl

theorem internal_minimal_verified {V : ZFCModel.{0}} (D R : Nat) (s : Nat → V.obj)
    (realize : ∀ A, V.sub A (s D) →
      ∃ f U, (∀ i, V.mem i A → ∃ x, V.mem x U ∧ V.atPair f i x) ∧
        ∀ i x j y, V.mem i A → V.mem x U → V.atPair f i x →
          V.mem j A → V.mem y U → V.atPair f j y →
          V.atPair (s R) j i → V.mem y x) :
    (internalMinimalFormula D R).holds V.mem s :=
  (internal_minimal_semantics D R s).mpr (sharp_internal_foundation realize)

end IU13B2.Dyadic.InternalTree.Loom

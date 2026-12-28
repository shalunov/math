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

/-- Internal Separation on P(U) builds the exact definable successor
from its internal truth table. I contains codes for formulas with
parameters; T records their satisfying elements of U. -/
def sharpDefinableFormula : Formula :=
  ef (cf (.mem 0 3)
    (.all (iffF (.mem 0 2) (cf (.mem 0 3) (atF 5 1 0)))))

private theorem definable_formula {V : ZFCModel.{0}} (U I T A : V.obj) :
    sharpDefinableFormula.holds V.mem (push A (push U (push I (fun _ => T)))) ↔
      ∃ i, V.mem i I ∧ ∀ x, V.mem x A ↔ V.mem x U ∧ V.atPair T i x := by
  unfold sharpDefinableFormula
  simp only [ef_ok, cf_ok, Formula.holds, iffF_ok, atF_ok V.laws, push]

/-- Produce a real set object, not an external powerset, holding
exactly the definable rows of the supplied internal truth table. -/
theorem sharp_definable_successor {V : ZFCModel.{0}} (U I T : V.obj) :
    ∃ W, (∀ A, V.mem A W ↔
      ∃ i, V.mem i I ∧ ∀ x, V.mem x A ↔ V.mem x U ∧ V.atPair T i x) ∧
      (∀ i, V.mem i I →
        ∃ A, V.mem A W ∧
          (∀ x, V.mem x A ↔ V.mem x U ∧ V.atPair T i x) ∧
          ∀ B, (∀ x, V.mem x B ↔ V.mem x U ∧ V.atPair T i x) → B = A) := by
  obtain ⟨W,hW⟩ := V.laws.separation sharpDefinableFormula
    (push U (push I (fun _ => T))) (V.power U)
  have exact_W (A : V.obj) : V.mem A W ↔
      ∃ i, V.mem i I ∧ ∀ x, V.mem x A ↔ V.mem x U ∧ V.atPair T i x := by
    rw [hW A, definable_formula U I T A]
    constructor
    · exact And.right
    · rintro ⟨i,hi,r⟩
      exact ⟨(V.laws.power_spec U A).mpr (fun x h => ((r x).mp h).1),i,hi,r⟩
  refine ⟨W,exact_W,?_⟩
  intro i hi
  obtain ⟨A,hA⟩ := V.laws.separation (atF 2 1 0) (push i (fun _ => T)) U
  have H (x : V.obj) : V.mem x A ↔ V.mem x U ∧ V.atPair T i x :=
    (hA x).trans (and_congr Iff.rfl (atF_ok V.laws 2 1 0))
  exact ⟨A,(exact_W A).mpr ⟨i,hi,H⟩,H,fun B h =>
    V.laws.ext B A (fun x => (h x).trans (H x).symm)⟩

end IU13B2.Dyadic.InternalTree.Loom

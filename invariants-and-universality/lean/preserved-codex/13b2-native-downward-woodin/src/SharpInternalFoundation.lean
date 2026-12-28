import CohenModel
set_option autoImplicit false
set_option warningAsError true
open IU16410
namespace IU13B2.Dyadic.InternalTree.Loom

private def neg (p : Formula) := Formula.imp p Formula.bot
private def both (p q : Formula) := neg (.imp p (neg q))
private def either (p q : Formula) : Formula := .imp (neg p) q
private def iffForm (p q : Formula) := both (.imp p q) (.imp q p)
private def some (p : Formula) := neg (.all (neg p))
private def pairForm (w x y : Nat) : Formula :=
  .all (iffForm (.mem 0 (w+1)) (either (.eq 0 (x+1)) (.eq 0 (y+1))))
private def imageForm : Formula :=
  some (both (.mem 0 2) (some (some (some
    (both (pairForm 2 3 3) (both (pairForm 1 3 4)
      (both (pairForm 0 2 1) (.mem 0 6))))))))

private theorem pair_form {M : Sets.{0}} {s : Nat → M.obj} (h : M.ZFC)
    (w x y : Nat) : (pairForm w x y).holds M.mem s ↔ s w = M.pair (s x) (s y) := by
  classical
  unfold pairForm
  have logic (p q r : Prop) : (¬ ((p → (¬ q → r)) → ¬ ((¬ q → r) → p))) ↔
      (p ↔ q ∨ r) := by
    constructor
    · intro h
      have h' : (p → ¬ q → r) ∧ ((¬ q → r) → p) := by
        apply Classical.byContradiction
        intro bad
        apply h
        intro e f
        exact bad ⟨e,f⟩
      constructor
      · intro hp
        by_cases hq : q
        · exact Or.inl hq
        · exact Or.inr (h'.1 hp hq)
      · intro hqr
        apply h'.2
        intro nq
        exact hqr.elim (fun hq => False.elim (nq hq)) id
    · intro h bad
      apply bad
      · intro hp nq
        exact (h.mp hp).elim (fun hq => False.elim (nq hq)) id
      · intro g
        apply h.mpr
        by_cases q0 : q
        · exact Or.inl q0
        · exact Or.inr (g q0)
  simp only [iffForm, both, neg, either, Formula.holds, push]
  constructor
  · intro a
    apply h.ext
    intro z
    rw [h.pair_spec]
    exact (logic _ _ _).mp (a z)
  · intro eq z
    exact (logic _ _ _).mpr (eq.symm ▸ h.pair_spec (s x) (s y) z)

private theorem some_correct {M : Sets.{0}} {s : Nat → M.obj} {f : Formula} :
    (some f).holds M.mem s ↔ ∃ x, f.holds M.mem (push x s) := by
  classical
  simp [some, neg, Formula.holds]
private theorem both_correct {M : Sets.{0}} {s : Nat → M.obj} {f g : Formula} :
    (both f g).holds M.mem s ↔ f.holds M.mem s ∧ g.holds M.mem s := by
  classical
  simp [both, neg, Formula.holds]

private theorem image_form {M : Sets.{0}} (h : M.ZFC) (s : Nat → M.obj) :
    imageForm.holds M.mem s ↔ ∃ i, M.mem i (s 1) ∧ M.atPair (s 2) i (s 0) := by
  unfold imageForm
  simp only [some_correct, both_correct, pair_form h, Formula.holds, push]
  constructor
  · rintro ⟨i,hi,a,b,t,rfl,rfl,rfl,hm⟩
    exact ⟨i,hi,hm⟩
  · rintro ⟨i,hi,hm⟩
    exact ⟨i,hi,_,_,_,rfl,rfl,rfl,hm⟩

/-- Set-foundation validator for term realization in a possibly externally
ill-founded model. Each internal counterexample candidate is allowed its own
internal realization graph; no external well-foundedness is assumed. -/
theorem sharp_internal_foundation {V : ZFCModel.{0}} {D R : V.obj}
    (realize : ∀ A, V.sub A D →
      ∃ f U, (∀ i, V.mem i A → ∃ x, V.mem x U ∧ V.atPair f i x) ∧
        ∀ i x j y, V.mem i A → V.mem x U → V.atPair f i x →
          V.mem j A → V.mem y U → V.atPair f j y →
          V.atPair R j i → V.mem y x) :
    ∀ A, V.sub A D → (∃ i, V.mem i A) →
      ∃ i, V.mem i A ∧ ∀ j, V.mem j A → ¬ V.atPair R j i := by
  intro A hA exA
  obtain ⟨f,U,hw,step⟩ := realize A hA
  obtain ⟨B,Bspec⟩ := V.laws.separation imageForm (push A (fun _ => f)) U
  have hB (x : V.obj) : V.mem x B ↔
      V.mem x U ∧ (∃ i, V.mem i A ∧ V.atPair f i x) :=
    (Bspec x).trans (and_congr Iff.rfl (image_form V.laws (push x (push A (fun _ => f)))) )
  obtain ⟨i,hi⟩ := exA
  obtain ⟨x,hx,fx⟩ := hw i hi
  have nonempty := (hB x).mpr ⟨hx,i,hi,fx⟩
  obtain ⟨z,hz,min⟩ := V.laws.foundation B
    (fun eq => V.laws.empty_spec _ (eq ▸ nonempty))
  obtain ⟨hzU,k,hk,fk⟩ := (hB z).mp hz
  refine ⟨k,hk,?_⟩
  intro j hj r
  obtain ⟨y,hy,fy⟩ := hw j hj
  exact min y (step k z j y hk hzU fk hj hy fy r) ((hB y).mpr ⟨hy,j,hj,fy⟩)

end IU13B2.Dyadic.InternalTree.Loom

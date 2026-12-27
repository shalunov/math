import IU862BridgeBase

/-! Interpret the membership-language ZF schemes on the original native carrier. -/
open FirstOrder FirstOrder.Language IU822Internal IU822Internal.SyntaxZF
open IU823FO
noncomputable section
namespace IU862.Native.Bridge
universe u

private theorem readTerm {α : Type} (t : L.Term α) (i : α → ℕ) (X : Type u) [L.Structure X] :
    ∃ k, ∀ s : ℕ → X, s k = t.realize (s ∘ i) := by
  cases t with
  | var a => exact ⟨i a, fun _ => rfl⟩
  | func f _ => exact (show Empty from f).elim

private theorem readBounded {α : Type} {n : ℕ} (p : L.BoundedFormula α n)
    (i : α → ℕ) (j : Fin n → ℕ) (X : Type u) [L.Structure X] :
    ∃ q : IU16410.Formula, ∀ s : ℕ → X,
      q.holds mem s ↔ p.Realize (s ∘ i) (s ∘ j) := by
  induction p generalizing i with
  | falsum => exact ⟨.bot, fun _ => Iff.rfl⟩
  | equal t r =>
    obtain ⟨a, ha⟩ := readTerm t (Sum.elim i j) X
    obtain ⟨b, hb⟩ := readTerm r (Sum.elim i j) X
    refine ⟨.eq a b, fun s => ?_⟩
    have h : Sum.elim (s ∘ i) (s ∘ j) = s ∘ Sum.elim i j := by
      funext x; cases x <;> rfl
    rw [IU16410.Formula.holds, BoundedFormula.Realize, h, ha s, hb s]
  | @rel n l R t =>
    obtain ⟨rfl : l = 2⟩ := R
    obtain ⟨a, ha⟩ := readTerm (t 0) (Sum.elim i j) X
    obtain ⟨b, hb⟩ := readTerm (t 1) (Sum.elim i j) X
    refine ⟨.mem a b, fun s => ?_⟩
    have h : Sum.elim (s ∘ i) (s ∘ j) = s ∘ Sum.elim i j := by
      funext x; cases x <;> rfl
    rw [IU16410.Formula.holds, BoundedFormula.Realize, h, ha s, hb s]
    unfold mem
    rw [iff_eq_eq]
    congr 1
    funext k
    refine Fin.cases ?_ (fun z => ?_) k
    · rfl
    · obtain rfl : z = 0 := Subsingleton.elim _ _
      rfl
  | imp p q hp hq =>
    obtain ⟨a, ha⟩ := hp i j
    obtain ⟨b, hb⟩ := hq i j
    exact ⟨.imp a b, fun s => by
      rw [IU16410.Formula.holds, BoundedFormula.Realize, ha, hb]⟩
  | @all n p hp =>
    let k : Fin (n + 1) → ℕ := Fin.snoc (α := fun _ => ℕ) (Nat.succ ∘ j) 0
    obtain ⟨q, hq⟩ := hp (Nat.succ ∘ i) k
    refine ⟨.all q, fun s => ?_⟩
    rw [IU16410.Formula.holds, BoundedFormula.Realize]
    apply forall_congr'
    intro x
    have h : IU16410.push x s ∘ k = Fin.snoc (α := fun _ => X) (s ∘ j) x := by
      funext z
      refine Fin.lastCases ?_ (fun y => ?_) z
      · simp only [Function.comp_apply, k, Fin.snoc_last]; rfl
      · simp only [Function.comp_apply, k, Fin.snoc_castSucc]; rfl
    rw [hq, h]
    rfl

private theorem readFormula {α : Type} (p : L.Formula α) (i : α → ℕ)
    (X : Type u) [L.Structure X] :
    ∃ q : IU16410.Formula, ∀ s : ℕ → X,
      q.holds mem s ↔ p.Realize (s ∘ i) := by
  obtain ⟨q, hq⟩ := readBounded p i Fin.elim0 X
  refine ⟨q, fun s => ?_⟩
  rw [hq, Formula.Realize, show s ∘ Fin.elim0 = (default : Fin 0 → X) from Subsingleton.elim _ _]

private def params {X : Type u} {n : ℕ} (v : Fin n → X) (d : X) (k : ℕ) :=
  if h : k < n then v ⟨k,h⟩ else d

private theorem readSep (M : Model.{u}) {n : ℕ}
    (p : L.Formula (Fin n ⊕ Fin 1)) (v : Fin n → M.obj) (a : M.obj) :
    ∃ b : M.obj, ∀ x, mem x b ↔ mem x a ∧ p.Realize (Sum.elim v (fun _ => x)) := by
  let i : Fin n ⊕ Fin 1 → ℕ := Sum.elim (fun k => k.val + 1) (fun _ => 0)
  let s := params v M.empty
  obtain ⟨q,hq⟩ := readFormula p i M.obj
  obtain ⟨b,hb⟩ := M.separation q s a
  refine ⟨b, fun x => (hb x).trans (and_congr Iff.rfl ?_)⟩
  have hs : IU16410.push x s ∘ i = Sum.elim v (fun _ => x) := by
    funext z
    cases z with
    | inl k => simp [i, IU16410.push, s, params, k.isLt]
    | inr _ => rfl
  exact (hq (IU16410.push x s)).trans (by rw [hs])

private theorem readRep (M : Model.{u}) {n : ℕ}
    (p : L.Formula (Fin n ⊕ Fin 2)) (v : Fin n → M.obj) (a : M.obj)
    (hf : ∀ x, mem x a → ∃! y, p.Realize (Sum.elim v ![x,y])) :
    ∃ b : M.obj, ∀ y, mem y b ↔ ∃ x, mem x a ∧ p.Realize (Sum.elim v ![x,y]) := by
  let i : Fin n ⊕ Fin 2 → ℕ := Sum.elim (fun k => k.val + 2) ![1,0]
  let s := params v M.empty
  obtain ⟨q,hq⟩ := readFormula p i M.obj
  have hxy (x y : M.obj) :
      q.holds M.mem (IU16410.push y (IU16410.push x s)) ↔
        p.Realize (Sum.elim v ![x,y]) := by
    have hs : IU16410.push y (IU16410.push x s) ∘ i = Sum.elim v ![x,y] := by
      funext z
      cases z with
      | inl k => simp [i, IU16410.push, s, params, k.isLt]
      | inr k =>
        refine Fin.cases ?_ (fun z => ?_) k
        · rfl
        · obtain rfl : z = 0 := Subsingleton.elim _ _
          rfl
    exact (hq (IU16410.push y (IU16410.push x s))).trans (by rw [hs])
  obtain ⟨b,hb⟩ := M.replacement q s a (fun x hx => by
    obtain ⟨y,hy,u⟩ := hf x hx
    exact ⟨y,(hxy x y).mpr hy,fun z hz => u z ((hxy x z).mp hz)⟩)
  exact ⟨b,fun y => (hb y).trans (exists_congr fun x => and_congr Iff.rfl (hxy x y))⟩

/-- Every native model satisfies the exact membership-language theory used by
the diagonal, including all of its finite-parameter scheme instances. -/
theorem native_zf (M : Model.{u}) : M.obj ⊨ zf := by
  refine ⟨?_⟩
  intro σ hσ
  change IsAxiom σ at hσ
  cases hσ with
  | extensionality =>
    simp only [extensionalityAx, Sentence.Realize, every_iff, Formula.realize_imp,
      Formula.realize_iff, atom_iff, same_iff, v2, v1, v0, Sum.elim_inl, Sum.elim_inr]
    exact M.ext
  | empty =>
    simp only [emptyAx, Sentence.Realize, every_iff, someOne_iff, Formula.realize_not,
      atom_iff, v1, v0, Sum.elim_inl, Sum.elim_inr]
    exact ⟨M.empty,M.empty_spec⟩
  | pairing =>
    simp only [pairingAx, Sentence.Realize, every_iff, someOne_iff, Formula.realize_iff,
      Formula.realize_sup, atom_iff, same_iff, v3, v2, v1, v0, Sum.elim_inl, Sum.elim_inr]
    exact fun x y => ⟨_,M.pair_spec x y⟩
  | union =>
    simp only [unionAx, Sentence.Realize, every_iff, someOne_iff, Formula.realize_iff,
      Formula.realize_inf, atom_iff, v3, v1, v0, Sum.elim_inl, Sum.elim_inr]
    exact fun x => ⟨_,M.union_spec x⟩
  | power =>
    simp only [powerAx, Sentence.Realize, every_iff, someOne_iff, Formula.realize_iff,
      Formula.realize_imp, atom_iff, v3, v1, v0, Sum.elim_inl, Sum.elim_inr]
    exact fun x => ⟨_,M.power_spec x⟩
  | infinity =>
    simp only [infinityAx, Sentence.Realize, every_iff, someOne_iff, Formula.realize_iff,
      Formula.realize_imp, Formula.realize_inf, Formula.realize_sup, Formula.realize_not,
      same_iff, atom_iff, v2, v1, v0, Sum.elim_inl, Sum.elim_inr]
    exact ⟨M.omega,⟨M.empty,M.infinity.1.1,M.empty_spec⟩,fun x hx =>
      ⟨M.succ x,M.infinity.1.2 x hx,succ_iff.mpr rfl⟩⟩
  | foundation =>
    simp only [foundationAx, Sentence.Realize, every_iff, someOne_iff, Formula.realize_imp,
      Formula.realize_inf, Formula.realize_not, atom_iff, v2, v1, v0, Sum.elim_inl, Sum.elim_inr]
    rintro a ⟨x,hx⟩
    exact M.foundation a (fun e => M.empty_spec x (e ▸ hx))
  | separation p =>
    rw [separationAx, close_iff]
    intro v
    apply (every_iff _ _).mpr
    intro a
    obtain ⟨b,hb⟩ := readSep M p v a
    refine (someOne_iff _ _).mpr ⟨b,(every_iff _ _).mpr (fun x => ?_)⟩
    rw [Formula.realize_iff, Formula.realize_inf, atom_iff, atom_iff, Formula.realize_relabel]
    refine (hb x).trans (and_congr Iff.rfl ?_)
    rw [iff_eq_eq]
    apply congrArg (fun w => p.Realize w)
    funext i
    cases i <;> rfl
  | replacement p =>
    rw [replacementAx, close_iff]
    intro v
    apply (every_iff _ _).mpr
    intro a
    simp only [Formula.realize_imp, every_iff, uniqueOne_iff, Formula.realize_relabel,
      atom_iff, someOne_iff, Formula.realize_iff, Formula.realize_inf]
    intro hi
    have h : ∀ x, mem x a → ∃! y, p.Realize (Sum.elim v ![x,y]) := by
      intro x hx
      have he : ∀ y : M.obj, (Sum.elim (Sum.elim (Sum.elim v (fun _ : Unit => a))
          (fun _ : Unit => x)) (fun _ : Unit => y)) ∘
          Sum.elim (fun i => .inl (.inl (.inl i))) ![v1, v0] = Sum.elim v ![x, y] := by
        intro y
        funext i
        cases i with
        | inl _ => rfl
        | inr j =>
          refine Fin.cases ?_ (fun k => ?_) j
          · rfl
          · obtain rfl : k = 0 := Subsingleton.elim _ _
            rfl
      simpa only [he] using hi x hx
    obtain ⟨b,hb⟩ := readRep M p v a h
    refine ⟨b,fun y => (hb y).trans (exists_congr fun x => and_congr Iff.rfl ?_)⟩
    rw [iff_eq_eq]
    apply congrArg (fun w => p.Realize w)
    funext i
    cases i with
    | inl _ => rfl
    | inr j =>
      refine Fin.cases ?_ (fun k => ?_) j
      · rfl
      · obtain rfl : k = 0 := Subsingleton.elim _ _
        rfl

end IU862.Native.Bridge
end

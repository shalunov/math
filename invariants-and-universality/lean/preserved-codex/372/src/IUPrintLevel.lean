import IULevel

/-! Restricting a level also requires printing every descendant level. -/
open Set Function
namespace InvariantsUniversality.ShaniFilter

section
variable {T : Type} [MeasurableSpace T]

private lemma readAt {A : Type} [MeasurableSpace A] {f : T → ℕ → A} {i : T → ℕ}
    (hf : Measurable f) (hi : Measurable i) : Measurable (fun t => f t (i t)) := by
  intro U hU
  have e : (fun t => f t (i t)) ⁻¹' U = ⋃ k, (i ⁻¹' {k}) ∩ (fun t => f t k) ⁻¹' U := by
    ext t
    simp
  rw [e]
  exact MeasurableSet.iUnion fun k => (hi (measurableSet_singleton k)).inter (hf.eval hU)

/-- Enumerate by fixing every retained position and sending the remaining positions
to the least retained one. Repetition is allowed in Shani's presentation. -/
lemma enumerateKept {keep : T → ℕ → Prop} (hm : ∀ j, Measurable (fun t => keep t j))
    (hne : ∀ t, ∃ j, keep t j) :
    ∃ r : T → ℕ → ℕ, Measurable r ∧ (∀ t j, keep t (r t j)) ∧
      ∀ t j, keep t j → r t j = j := by
  classical
  let first (t : T) := Nat.find (hne t)
  have m : Measurable first := by
    refine measurable_to_countable' fun j => ?_
    change MeasurableSet {t | Nat.find (hne t) = j}
    simp_rw [Nat.find_eq_iff]
    exact ((hm j).and (.forall fun k => measurable_const.imp (hm k).not)).setOf
  refine ⟨fun t j => if keep t j then j else first t,
    .of_eval fun j => Measurable.ite (hm j).setOf measurable_const m, ?_, ?_⟩
  · intro t j
    dsimp only
    split
    · assumption
    · exact Nat.find_spec (hne t)
  · intro t j hj
    exact ite_eq_left hj

lemma snocMeas {n : ℕ} {p : T → P n} {a : T → Mat} (hp : Measurable p) (ha : Measurable a) :
    Measurable fun t => Fin.snoc (α := fun _ => Mat) (p t) (a t) := by
  refine .of_eval fun i => ?_
  cases i using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact ha
  | cast j => simp only [Fin.snoc_castSucc]; exact hp.eval

/-- Borel printing with prescribed row order. A child survives exactly when
it belongs to a selected row. The new columns enumerate just those children. -/
theorem printRows {n : ℕ} {p : T → P n} {a : T → Mat} {r : T → ℕ → ℕ}
    (hp : Measurable p) (ha : Measurable a) (hv : ∀ t, Valid n (p t) (a t))
    (hr : Measurable r) :
    ∃ (q : T → P n) (b : T → Mat), Measurable q ∧ Measurable b ∧
      (∀ t, Valid n (q t) (b t)) ∧ ∀ t i, lower n (q t) (b t) i = lower n (p t) (a t) (r t i) := by
  induction n generalizing a r with
  | zero =>
    exact ⟨p,fun t => a t ∘ r t,hp,.of_eval fun i => readAt (f := a) (i := fun t => r t i) ha hr.eval,
      fun _ => trivial,fun _ _ => rfl⟩
  | succ n ih =>
    let u (t : T) : P n := fun j => p t j.castSucc
    let v (t : T) : Mat := p t (Fin.last n)
    have vu (t) : Valid n (u t) (v t) := (hv t).1
    have va (t) : Legal (v t) (a t) := (hv t).2
    let used (t : T) (j : ℕ) := ∃ i, a t (r t i) j = true
    have hm (j) : Measurable (fun t => used t j) :=
      .exists fun i => ((readAt ha (hr.eval (a := i))).eval).eq_const true
    have hn (t) : ∃ j, used t j := by
      obtain ⟨j,hj⟩ := (va t).1 (r t 0)
      exact ⟨j,0,hj⟩
    obtain ⟨s,hs,hsu,hsf⟩ := enumerateKept hm hn
    obtain ⟨q,b,hq,hb,vq,eq⟩ := ih (p := u) (.of_eval fun _ => hp.eval) hp.eval vu hs
    let c (t : T) : Mat := fun i j => a t (r t i) (s t j)
    have hc : Measurable c := .of_eval fun i => .of_eval fun j =>
      readAt (f := fun t => a t (r t i)) (i := fun t => s t j) (readAt ha hr.eval) hs.eval
    refine ⟨fun t => Fin.snoc (α := fun _ => Mat) (q t) (b t), c,
      snocMeas hq hb, hc, ?_, ?_⟩
    · intro t
      simp only [Valid, Fin.snoc_castSucc, Fin.snoc_last]
      refine ⟨vq t, ?_, hsu t, ?_⟩
      · intro i
        obtain ⟨j,hj⟩ := (va t).1 (r t i)
        exact ⟨j, by unfold c; rw [hsf t j ⟨i,hj⟩]; exact hj⟩
      · intro j k he i
        have e := (raw_eq (vq t) j k).mpr he
        rw [eq, eq] at e
        exact (va t).2.2 _ _ ((raw_eq (vu t) _ _).mp e) (r t i)
    · intro t i
      simp only [lower, Fin.snoc_castSucc, Fin.snoc_last]
      ext z
      constructor
      · rintro ⟨j,hj,rfl⟩
        exact ⟨s t j,hj,(eq t j).symm⟩
      · rintro ⟨j,hj,rfl⟩
        have h := hsf t j ⟨i,hj⟩
        refine ⟨j,by change a t (r t i) (s t j) = true; rw [h]; exact hj,?_⟩
        rw [eq, h]
end

end InvariantsUniversality.ShaniFilter

import IU321Base

/-! Borel facts for the padded presentations used in §3.2.1. A single
slot is a measurable retract of a flag and a Cantor point. This lets
Lusin–Novikov enumerate the graph on a standard Borel parameter space
without choosing representatives for equality of ranges. -/

open Set Function InvariantsUniversality.RowPermutation

namespace IU321

theorem measurable_some : Measurable (some : C → Option C) :=
  measurable_comap_iff.mpr measurable_inl

private def flag : Option C → Bool × C :=
  Sum.elim (fun r => (true, r)) (fun _ => (false, default)) ∘
    Equiv.optionEquivSumPUnit.{0} C

private def unflag (p : Bool × C) : Option C :=
  if p.1 = true then some p.2 else none

private theorem flag_measurable : Measurable flag :=
  (Measurable.sumElim (measurable_const.prodMk measurable_id) measurable_const).comp
    (comap_measurable _)

private theorem unflag_measurable : Measurable unflag :=
  Measurable.ite (measurable_fst.eq_const true).setOf
    (measurable_some.comp measurable_snd) measurable_const

private theorem unflag_flag (x : Option C) : unflag (flag x) = x := by
  cases x <;> rfl

theorem measurable_slot_eq {A : Type*} [MeasurableSpace A] {u v : A → Option C}
    (hu : Measurable u) (hv : Measurable v) :
    Measurable (fun a => u a = v a) := by
  have h := (flag_measurable.comp hu).eq (flag_measurable.comp hv)
  simpa only [comp_apply, (show LeftInverse unflag flag from unflag_flag).injective.eq_iff]
    using h

theorem borelLift_of_graph (e : Xh ↪ X)
    (hg : MeasurableSet {q : ENum × C | q.2 ∈ (e (denote q.1)).1}) : BorelLift e := by
  let A := ℕ → Bool × C
  let d : A → ENum := fun a i => unflag (a i)
  let c : ENum → A := fun a i => flag (a i)
  have hd : Measurable d := .of_eval fun i => unflag_measurable.comp (measurable_pi_apply i)
  have hc : Measurable c := .of_eval fun i => flag_measurable.comp (measurable_pi_apply i)
  have hdc (a : ENum) : d (c a) = a := funext fun i => unflag_flag (a i)
  have hp : MeasurableSet {q : A × C | q.2 ∈ (e (denote (d q.1))).1} :=
    hg.preimage ((hd.comp measurable_fst).prodMk measurable_snd)
  obtain ⟨f, hf, hfun⟩ := LusinNovikov.exists_total_borel_enumerator hp
    (fun a => (e (denote (d a))).2.1) (fun a => (e (denote (d a))).2.2.nonempty)
  refine ⟨fun a i => some (f i (c a)),
    .of_eval (fun i => measurable_some.comp ((hf i).comp hc)), ?_⟩
  intro a
  ext r
  change (∃ i, some (f i (c a)) = some r) ↔ r ∈ (e (denote a)).1
  simpa only [mem_ofPred_eq, hdc, Option.some.injEq] using (hfun (c a) r).symm

theorem graph_of_borelLift (e : Xh ↪ X) (h : BorelLift e) :
    MeasurableSet {q : ENum × C | q.2 ∈ (e (denote q.1)).1} := by
  obtain ⟨L, hL, exactL⟩ := h
  simp_rw [← exactL]
  apply Measurable.setOf
  change Measurable (fun q : ENum × C => ∃ i, L q.1 i = some q.2)
  exact .exists fun i => measurable_slot_eq
    ((measurable_pi_apply i).comp (hL.comp measurable_fst))
    (measurable_some.comp measurable_snd)

theorem borelLift_iff_graph (e : Xh ↪ X) :
    BorelLift e ↔ MeasurableSet {q : ENum × C | q.2 ∈ (e (denote q.1)).1} :=
  ⟨graph_of_borelLift e, borelLift_of_graph e⟩

/-- Range inclusion is a countable test on slots. Blanks are ignored. -/
theorem denote_subset_iff (a b : ENum) :
    (denote a).1 ⊆ (denote b).1 ↔ ∀ i, a i = none ∨ ∃ j, b j = a i := by
  constructor
  · intro h i
    cases ha : a i with
    | none => exact Or.inl rfl
    | some r => exact Or.inr (h (show r ∈ (denote a).1 from ⟨i, ha⟩))
  · rintro h r ⟨i, hi⟩
    rcases h i with hn | ⟨j, hj⟩
    · simp [hn] at hi
    · exact ⟨j, hj.trans hi⟩

theorem measurable_denote_subset {A : Type*} [MeasurableSpace A] {a b : A → ENum}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => (denote (a x)).1 ⊆ (denote (b x)).1 := by
  simp_rw [denote_subset_iff]
  apply Measurable.forall
  intro i
  have hai := (measurable_pi_apply i).comp ha
  exact (measurable_slot_eq hai measurable_const).or
    (.exists fun j => measurable_slot_eq ((measurable_pi_apply j).comp hb) hai)

theorem measurable_denote_eq {A : Type*} [MeasurableSpace A] {a b : A → ENum}
    (ha : Measurable a) (hb : Measurable b) :
    Measurable fun x => (denote (a x)).1 = (denote (b x)).1 := by
  simp_rw [Set.Subset.antisymm_iff]
  exact (measurable_denote_subset ha hb).and (measurable_denote_subset hb ha)

/-- A finite list of slot indices covers every nonblank entry exactly when
the denoted set is finite, even if each entry occurs infinitely often. -/
theorem denote_finite_iff (a : ENum) :
    (denote a).1.Finite ↔
      ∃ t : Finset ℕ, ∀ i, a i = none ∨ ∃ j, j ∈ t ∧ a j = a i := by
  constructor
  · intro ha
    have hsub : some '' (denote a).1 ⊆ a '' univ := by
      rintro _ ⟨r, ⟨i, hi⟩, rfl⟩
      exact ⟨i, mem_univ _, hi⟩
    obtain ⟨u, _, hu, heq⟩ := (ha.image some).exists_subset_finite_image_eq hsub
    obtain ⟨t, rfl⟩ := hu.exists_finset_coe
    refine ⟨t, fun i => ?_⟩
    cases hi : a i with
    | none => exact Or.inl rfl
    | some r =>
      right
      change some r ∈ a '' (t : Set ℕ)
      rw [heq]
      exact ⟨r, ⟨i, hi⟩, rfl⟩
  · rintro ⟨t, ht⟩
    refine ((t.finite_toSet.image a).preimage (f := some)
      (fun _ _ _ _ h => Option.some.inj h)).subset ?_
    rintro r ⟨i, hi⟩
    rcases ht i with hn | ⟨j, hj, heq⟩
    · simp [hn] at hi
    · exact ⟨j, hj, heq.trans hi⟩

theorem measurable_denote_infinite : Measurable fun a : ENum => (denote a).1.Infinite := by
  apply Measurable.not
  simp_rw [denote_finite_iff]
  refine .exists (fun t => .forall fun i => ?_)
  exact (measurable_slot_eq (measurable_pi_apply i) measurable_const).or
    (.exists fun j => measurable_const.and
      (measurable_slot_eq (measurable_pi_apply j) (measurable_pi_apply i)))

theorem valid_iff {m : ℕ} (a : Fin m → ENum) :
    a ∈ Valid m ↔ (∀ i, (denote (a i)).1.Infinite) ∧
      ∀ i j, (denote (a i)).1 = (denote (a j)).1 → i = j := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨fun i => ?_, fun i j hij => s.injective (Subtype.ext ?_)⟩
    · rw [hs i]
      exact (s i).2.2
    · exact (hs i).symm.trans (hij.trans (hs j))
  · rintro ⟨hi, hd⟩
    let s : Fin m → X := fun i => ⟨(denote (a i)).1, (denote (a i)).2, hi i⟩
    exact ⟨⟨s, fun i j h => hd i j (congrArg (fun t : X => t.val) h)⟩, fun _ => rfl⟩

theorem measurableSet_valid (m : ℕ) : MeasurableSet (Valid m) := by
  apply measurable_mem.mp
  simp_rw [valid_iff]
  refine .and (.forall fun i => measurable_denote_infinite.comp (measurable_pi_apply i)) ?_
  exact .forall fun i => .forall fun j =>
    (measurable_denote_eq (measurable_pi_apply i) (measurable_pi_apply j)).imp measurable_const

end IU321

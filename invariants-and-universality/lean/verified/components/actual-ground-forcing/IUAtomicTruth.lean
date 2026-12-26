import IUActualGroundForcing

/-!
# Truth of atomic formulas for the given filter

The only uses of genericity are intersections with the two decision sets below.
We state the intermediate lemmas with explicit coding hypotheses so their dependencies
on ground-model Separation can be checked independently.
-/

set_option autoImplicit false

universe u

namespace IUActualGroundForcing

variable {M : ZFSet.{u}}

section DecisionSets

variable (P : InternalForcing M)

/-- A condition directly certifying a membership through a particular entry. -/
def entryWitness (p : P.Conditions) (σ τ : ZFSet.{u}) : Prop :=
  ∃ (x : ZFSet) (r : P.Conditions),
    ZFSet.pair x r.val ∈ τ ∧ P.le p r ∧ AtomicForcesEq P p σ x

/-- A counterexample to one of the two inclusions that define forced equality. -/
def sideFailure (p : P.Conditions) (σ τ : ZFSet.{u}) : Prop :=
  ∃ (x : ZFSet) (r : P.Conditions),
    ZFSet.pair x r.val ∈ σ ∧ P.le p r ∧ ∀ q : P.Conditions, P.le q p → ¬ entryWitness P q x τ

def witnessDecision (σ τ : ZFSet.{u}) (p : P.Conditions) : Prop :=
  entryWitness P p σ τ ∨ ∀ q : P.Conditions, P.le q p → ¬ entryWitness P q σ τ

def eqDecision (σ τ : ZFSet.{u}) (p : P.Conditions) : Prop :=
  AtomicForcesEq P p σ τ ∨ sideFailure P p σ τ ∨ sideFailure P p τ σ

/-- A ground set coding precisely the indicated set of conditions. -/
def CodedSet (f : P.Conditions → Prop) : Prop :=
  ∃ D : ZFSet, D ∈ M ∧ D ⊆ P.carrier ∧ ∀ p : P.Conditions, p.val ∈ D ↔ f p

end DecisionSets

variable {P : InternalForcing M} {G : Set P.Conditions}
variable {σ τ : ZFSet.{u}} {p q : P.Conditions}

theorem atomicForcesEq_mono (hqp : P.le q p) (h : AtomicForcesEq P p σ τ) :
    AtomicForcesEq P q σ τ := by
  obtain ⟨h₁, h₂⟩ := (atomicForcesEq_iff P p σ τ).mp h
  exact (atomicForcesEq_iff P q σ τ).mpr
    ⟨fun x r hx s hs => h₁ x r hx s (P.trans hs hqp),
      fun x r hx s hs => h₂ x r hx s (P.trans hs hqp)⟩

theorem atomicForcesMem_mono (hqp : P.le q p) (h : AtomicForcesMem P p σ τ) :
    AtomicForcesMem P q σ τ := by
  exact (atomicForcesMem_iff P q σ τ).mpr fun s hs =>
    (atomicForcesMem_iff P p σ τ).mp h s (P.trans hs hqp)

private theorem entryWitness_mono (hqp : P.le q p) (h : entryWitness P p σ τ) :
    entryWitness P q σ τ := by
  obtain ⟨x, r, hx, hr, he⟩ := h
  exact ⟨x, r, hx, P.trans hqp hr, atomicForcesEq_mono hqp he⟩

private theorem mem_iff_dense_witness :
    AtomicForcesMem P p σ τ ↔
      ∀ q : P.Conditions, P.le q p → ∃ s, P.le s q ∧ entryWitness P s σ τ := by
  rw [atomicForcesMem_iff]
  constructor
  · intro h q hq
    obtain ⟨s, x, r, hs, hx, hr, he⟩ := h q hq
    exact ⟨s, hs, x, r, hx, hr, he⟩
  · intro h q hq
    obtain ⟨s, hs, x, r, hx, hr, he⟩ := h q hq
    exact ⟨s, x, r, hs, hx, hr, he⟩

private def forcesSubset (P : InternalForcing M) (p : P.Conditions) (σ τ : ZFSet.{u}) :=
  ∀ (x : ZFSet) (r : P.Conditions), ZFSet.pair x r.val ∈ σ →
    ∀ q : P.Conditions, P.le q p → P.le q r → AtomicForcesMem P q x τ

private theorem subset_or_failure (P : InternalForcing M) (σ τ : ZFSet.{u}) (p : P.Conditions) :
    forcesSubset P p σ τ ∨ ∃ q, P.le q p ∧ sideFailure P q σ τ := by
  apply or_iff_not_imp_right.mpr
  intro hn x r hx q hqp hqr
  refine mem_iff_dense_witness.mpr ?_
  intro t ht
  by_contra h
  exact hn ⟨t, P.trans ht hqp, x, r, hx, P.trans ht hqr,
    fun s hs he => h ⟨s, hs, he⟩⟩

theorem eqDecision_dense (P : InternalForcing M) (σ τ : ZFSet.{u}) (p : P.Conditions) :
    ∃ q, P.le q p ∧ eqDecision P σ τ q := by
  rcases subset_or_failure P σ τ p with ha | ⟨q, hq, h⟩
  · rcases subset_or_failure P τ σ p with hb | ⟨q, hq, h⟩
    · exact ⟨p, P.refl p, Or.inl ((atomicForcesEq_iff P p σ τ).mpr ⟨ha, hb⟩)⟩
    · exact ⟨q, hq, Or.inr (Or.inr h)⟩
  · exact ⟨q, hq, Or.inr (Or.inl h)⟩

theorem witnessDecision_dense (P : InternalForcing M) (σ τ : ZFSet.{u}) (p : P.Conditions) :
    ∃ q, P.le q p ∧ witnessDecision P σ τ q := by
  by_cases h : ∃ q, P.le q p ∧ entryWitness P q σ τ
  · obtain ⟨q, hq, he⟩ := h
    exact ⟨q, hq, Or.inl he⟩
  · exact ⟨p, P.refl p, Or.inr (fun q hq he => h ⟨q, hq, he⟩)⟩

private theorem meets_coded (hG : Generic P G) {f : P.Conditions → Prop}
    (hc : CodedSet P f) (hd : ∀ p, ∃ q, P.le q p ∧ f q) : ∃ p ∈ G, f p := by
  obtain ⟨D, hD, hsub, hiff⟩ := hc
  obtain ⟨p, hp, h⟩ := hG.meets hD hsub fun p => by
    obtain ⟨q, hq, hf⟩ := hd p
    exact ⟨q, hq, (hiff q).mpr hf⟩
  exact ⟨p, hp, (hiff p).mp h⟩

private theorem generic_witness (hG : Generic P G)
    (hw : CodedSet P (witnessDecision P σ τ)) :
    (∃ p ∈ G, entryWitness P p σ τ) ↔ ∃ p ∈ G, AtomicForcesMem P p σ τ := by
  constructor
  · rintro ⟨p, hp, h⟩
    exact ⟨p, hp, mem_iff_dense_witness.mpr
      (fun q hq => ⟨q, P.refl q, entryWitness_mono hq h⟩)⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨q, hq, hdec⟩ := meets_coded hG hw (witnessDecision_dense P σ τ)
    rcases hdec with he | hn
    · exact ⟨q, hq, he⟩
    · obtain ⟨r, _, hrp, hrq⟩ := hG.directed hp hq
      obtain ⟨s, hs, he⟩ := mem_iff_dense_witness.mp h r hrp
      exact (hn s (P.trans hs hrq) he).elim

private def EqTruth (P : InternalForcing M) (G : Set P.Conditions) (σ τ : ZFSet.{u}) : Prop :=
  val P G σ = val P G τ ↔ ∃ p ∈ G, AtomicForcesEq P p σ τ

/-- Once equality is known at all entries of the second argument, reading those
entries is exactly the valuation clause. -/
private theorem read_entry (hG : Generic P G)
    (ih : ∀ (x : ZFSet) (r : P.Conditions), ZFSet.pair x r.val ∈ τ → EqTruth P G σ x) :
    val P G σ ∈ val P G τ ↔ ∃ p ∈ G, entryWitness P p σ τ := by
  constructor
  · intro h
    obtain ⟨x, r, hx, hr, he⟩ := (mem_val P G τ _).mp h
    obtain ⟨p, hp, hforce⟩ := (ih x r hx).mp he
    obtain ⟨q, hq, hqp, hqr⟩ := hG.directed hp hr
    exact ⟨q, hq, x, r, hx, hqr, atomicForcesEq_mono hqp hforce⟩
  · rintro ⟨p, hp, x, r, hx, hpr, h⟩
    exact (mem_val P G τ _).mpr ⟨x, r, hx, hG.upward hp hpr, (ih x r hx).mpr ⟨p, hp, h⟩⟩

private def ChildTruth (P : InternalForcing M) (G : Set P.Conditions) (σ τ : ZFSet.{u}) : Prop :=
  ∀ (x : ZFSet) (r : P.Conditions), ZFSet.pair x r.val ∈ σ →
    ∀ (y : ZFSet) (s : P.Conditions), ZFSet.pair y s.val ∈ τ → EqTruth P G x y

private theorem val_subset (hG : Generic P G)
    (hw : ∀ ⦃σ τ⦄, σ ∈ M → τ ∈ M → CodedSet P (witnessDecision P σ τ))
    (hσ : σ ∈ M) (hτ : τ ∈ M) (ih : ChildTruth P G σ τ)
    (hp : p ∈ G) (h : forcesSubset P p σ τ) : val P G σ ⊆ val P G τ := by
  intro z hz
  obtain ⟨x, r, hx, hr, rfl⟩ := (mem_val P G σ z).mp hz
  obtain ⟨q, hq, hqp, hqr⟩ := hG.directed hp hr
  exact (read_entry hG (ih x r hx)).mpr
    ((generic_witness hG (hw (P.child_mem hσ hx) hτ)).mpr ⟨q, hq, h x r hx q hqp hqr⟩)

private theorem no_failure (hG : Generic P G) (ih : ChildTruth P G σ τ)
    (h : val P G σ = val P G τ) (hp : p ∈ G) : ¬ sideFailure P p σ τ := by
  rintro ⟨x, r, hx, hpr, hn⟩
  have hxτ : val P G x ∈ val P G τ := by
    rw [← h]
    exact (mem_val P G σ _).mpr ⟨x, r, hx, hG.upward hp hpr, rfl⟩
  obtain ⟨q, hq, he⟩ := (read_entry hG (ih x r hx)).mp hxτ
  obtain ⟨s, _, hsp, hsq⟩ := hG.directed hp hq
  exact hn s hsp (entryWitness_mono hsq he)

private theorem eq_step (hG : Generic P G)
    (hw : ∀ ⦃σ τ⦄, σ ∈ M → τ ∈ M → CodedSet P (witnessDecision P σ τ))
    (he : CodedSet P (eqDecision P σ τ))
    (hσ : σ ∈ M) (hτ : τ ∈ M)
    (iha : ChildTruth P G σ τ) (ihb : ChildTruth P G τ σ) : EqTruth P G σ τ := by
  constructor
  · intro h
    obtain ⟨p, hp, hdec⟩ := meets_coded hG he (eqDecision_dense P σ τ)
    rcases hdec with hf | ha | hb
    · exact ⟨p, hp, hf⟩
    · exact (no_failure hG iha h hp ha).elim
    · exact (no_failure hG ihb h.symm hp hb).elim
  · rintro ⟨p, hp, hf⟩
    obtain ⟨ha, hb⟩ := (atomicForcesEq_iff P p σ τ).mp hf
    exact ZFSet.ext fun z => ⟨fun hz => val_subset hG hw hσ hτ iha hp ha hz,
      fun hz => val_subset hG hw hτ hσ ihb hp hb hz⟩

/-- Generic equality under the two explicit coding requirements. Passing to an
entry on each side strictly reduces the maximum rank, even in the reverse inclusion. -/
theorem atomic_eq_of_codes (hG : Generic P G)
    (hw : ∀ ⦃σ τ⦄, σ ∈ M → τ ∈ M → CodedSet P (witnessDecision P σ τ))
    (he : ∀ ⦃σ τ⦄, σ ∈ M → τ ∈ M → CodedSet P (eqDecision P σ τ))
    {σ τ : ZFSet.{u}} (hσ : σ ∈ M) (hτ : τ ∈ M) :
    val P G σ = val P G τ ↔ ∃ p ∈ G, AtomicForcesEq P p σ τ := by
  let height : ZFSet.{u} × ZFSet.{u} → Ordinal.{u} := fun a => max a.1.rank a.2.rank
  have wf := InvImage.wf height wellFounded_lt
  refine wf.induction (C := fun a => a.1 ∈ M → a.2 ∈ M → EqTruth P G a.1 a.2)
    (σ, τ) ?_ hσ hτ
  rintro ⟨a, b⟩ ih ha hb
  refine eq_step hG hw (he ha hb) ha hb ?_ ?_
  · intro x r hx y s hy
    exact ih (x, y) (max_lt (lt_of_lt_of_le (child_rank hx) (le_max_left a.rank b.rank))
      (lt_of_lt_of_le (child_rank hy) (le_max_right a.rank b.rank)))
      (P.child_mem ha hx) (P.child_mem hb hy)
  · intro x r hx y s hy
    exact ih (x, y) (max_lt (lt_of_lt_of_le (child_rank hx) (le_max_right a.rank b.rank))
      (lt_of_lt_of_le (child_rank hy) (le_max_left a.rank b.rank)))
      (P.child_mem hb hx) (P.child_mem ha hy)

/-- Generic membership, on the very same names and poset. -/
theorem atomic_mem_of_codes (hG : Generic P G)
    (hw : ∀ ⦃σ τ⦄, σ ∈ M → τ ∈ M → CodedSet P (witnessDecision P σ τ))
    (he : ∀ ⦃σ τ⦄, σ ∈ M → τ ∈ M → CodedSet P (eqDecision P σ τ))
    {σ τ : ZFSet.{u}} (hσ : σ ∈ M) (hτ : τ ∈ M) :
    val P G σ ∈ val P G τ ↔ ∃ p ∈ G, AtomicForcesMem P p σ τ := by
  refine Iff.trans (read_entry hG ?_) (generic_witness hG (hw hσ hτ))
  intro x r hx
  exact atomic_eq_of_codes hG hw he hσ (P.child_mem hτ hx)

end IUActualGroundForcing

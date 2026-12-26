import IU13BOneStep
import IU13BPredensity

/-! Borel genericity and valuation of arbitrary ground names for subsets
of omega on the very same countable candidate. No lift to a larger universe
is presumed. -/
noncomputable section
namespace IU13B.Internal
open IUActualGroundForcing IU13B.First.Ground ZFSet
open scoped Classical

variable {M : Z} (P : InternalForcing M)

def accept (b : P.Conditions → Code) (w : C) :=
  {p | Reads (b p) (streamEquiv.symm w)}

theorem accept_bit (b : P.Conditions → Code) (p : P.Conditions) :
    Measurable (fun w => p ∈ accept P b w) := by
  apply measurableSet_setOfPred.mp
  exact Reads_measurable.preimage (measurable_const.prodMk streamEquiv.symm.measurable)

def digitRead (b : P.Conditions → Code) (τ : Z) (w : C) (n : ℕ) : Bool :=
  decide (∃ p ∈ accept P b w, AtomicForcesMem P p (checkName P (digit n)) τ)

theorem digitRead_measurable [Countable ↥M] (b : P.Conditions → Code) (τ : Z) :
    Measurable (digitRead P b τ) := by
  let := countable_conditions P
  refine Measurable.of_eval fun n => measurable_to_bool ?_
  change MeasurableSet {w | digitRead P b τ w n = true}
  simp only [digitRead,decide_eq_true_eq]
  exact (Measurable.exists fun p => (accept_bit P b p).and measurable_const).setOf

theorem digitRead_correct (B : ModelsGround M) (ωM : omegaSet ∈ M)
    {b : P.Conditions → Code} {τ : Z} (ht : τ ∈ M) {w : C}
    (hg : Generic P (accept P b w)) (n : ℕ) :
    digitRead P b τ w n = true ↔ digit n ∈ val P (accept P b w) τ := by
  have eq := ground_atomic_mem P B hg
    (checkName_mem P (B.checkFragment P) (P.down ωM (mem_omegaSet n))) ht
  rw [val_checkName P _ hg.nonempty] at eq
  simp only [digitRead,decide_eq_true_eq,eq]

/-- Each filter axiom and every dense set belonging to M is tested. -/
theorem generic_borel [Countable ↥M] (b : P.Conditions → Code) (u : P.Conditions) :
    MeasurableSet {w | Generic P (accept P b w) ∧ u ∈ accept P b w} := by
  let := countable_conditions P
  let Dense (D : ↥M) := D.val ⊆ P.carrier ∧
    ∀ p : P.Conditions, ∃ q : P.Conditions, P.le q p ∧ q.val ∈ D.val
  let good (w : C) :=
    u ∈ accept P b w ∧
    (∀ p q, p ∈ accept P b w → q ∈ accept P b w →
      ∃ t ∈ accept P b w, P.le t p ∧ P.le t q) ∧
    (∀ p q, p ∈ accept P b w → P.le p q → q ∈ accept P b w) ∧
    ∀ d : ↥M, Dense d → ∃ p ∈ accept P b w, p.val ∈ d.val
  have meas : Measurable good := by
    have hm := accept_bit P b
    exact (hm u).and (Measurable.and
      (Measurable.forall fun p => Measurable.forall fun q =>
        Measurable.imp (hm p) (Measurable.imp (hm q)
          (Measurable.exists fun t => (hm t).and measurable_const)))
      (Measurable.and (Measurable.forall fun p => Measurable.forall fun q =>
        Measurable.imp (hm p) (Measurable.imp measurable_const (hm q)))
        (Measurable.forall fun _ => Measurable.imp measurable_const
          (Measurable.exists fun p => (hm p).and measurable_const))))
  refine meas.setOf.congr (Set.ext fun w => ?_)
  constructor
  · rintro ⟨hu,hd,hup,hD⟩
    exact ⟨⟨⟨u,hu⟩,fun p q => hd p q,fun p q => hup p q,fun {D} h s k =>
      hD ⟨D,h⟩ ⟨s,k⟩⟩,hu⟩
  · rintro ⟨hg,hu⟩
    exact ⟨hu,fun _ _ a b' => hg.directed a b',fun _ _ a b' => hg.upward a b',
      fun d h => hg.meets d.property h.1 h.2⟩

variable {P} {S : Stock} {e : Stem ↪ ℕ} {hc : carrier e S ∈ M} {ho : order e S ∈ M}

/-- Choose the condition codes once, before the stream and all names. -/
theorem fixed_reader (hc : carrier e S ∈ M) (ho : order e S ∈ M)
    (B : ModelsGround M) (H : ModelsCuts M) (ωM : omegaSet ∈ M) :
    ∃ b : (poset e P hc ho).Conditions → Code, ∀ G, ∀ hg : Generic (poset e P hc ho) G,
       accept (poset e P hc ho) b (streamEquiv (generic_meets B H ωM hg).stream) = G := by
  let Q := poset e P hc ho
  have chooseCode (p : Q.Conditions) :
      ∃ c : Code, ∃ u ∈ S.pool, code e u = p.val ∧ u.Codes c := by
    obtain ⟨u,h⟩ := mem_range.mp p.property
    obtain ⟨c,k⟩ := u.val.exists_code
    exact ⟨c,u.val,u.property,h,k⟩
  choose b hb using chooseCode
  refine ⟨b,fun G hg => Set.ext fun p => ?_⟩
  obtain ⟨u,hu,h,k⟩ := hb p
  have ep : p = (⟨code e u,in_carrier e hu⟩ : Q.Conditions) := Subtype.ext h.symm
  have f := generic_meets B H ωM hg
  change Reads (b p) (streamEquiv.symm (streamEquiv f.stream)) ↔ p ∈ G
  rw [streamEquiv.symm_apply_apply,k.reads,← f.member_iff hu,ep]
  exact ⟨fun ⟨_,h⟩ => h,fun h => ⟨hu,h⟩⟩

/-- Local form of the reading test. The same choice works for every
ground name, input condition and generic of this one countable poset.
For a non-real name it reads exactly the intersection with omega. -/
theorem stage_reading [Countable ↥M] (hc : carrier e S ∈ M) (ho : order e S ∈ M)
    (B : ModelsGround M) (H : ModelsCuts M) (ωM : omegaSet ∈ M) :
    let Q := poset e P hc ho
    ∃ (test : Q.Conditions → Set C) (read : Z → C → C),
      (∀ p, MeasurableSet (test p)) ∧ (∀ τ, Measurable (read τ)) ∧
      ∀ G, ∀ hg : Generic Q G,
        let w := streamEquiv (generic_meets B H ωM hg).stream
        (∀ p, w ∈ test p ↔ p ∈ G) ∧
        ∀ τ ∈ M, ∀ n, read τ w n = true ↔ digit n ∈ val Q G τ := by
  obtain ⟨b,hb⟩ := fixed_reader (P := P) hc ho B H ωM
  let Q := poset e P hc ho
  refine ⟨fun p => {w | Generic Q (accept Q b w) ∧ p ∈ accept Q b w}, digitRead Q b,
    generic_borel Q b, digitRead_measurable Q b, fun G hg => ?_⟩
  let w := streamEquiv (generic_meets B H ωM hg).stream
  have eq : accept Q b w = G := hb _ hg
  have k : Generic Q (accept Q b w) := by rw [eq]; exact hg
  constructor
  · intro p
    change Generic Q (accept Q b w) ∧ p ∈ accept Q b w ↔ p ∈ G
    rw [eq,and_iff_right hg]
  · intro τ ht n
    exact (digitRead_correct Q B ωM ht k n).trans (by rw [eq])

end IU13B.Internal

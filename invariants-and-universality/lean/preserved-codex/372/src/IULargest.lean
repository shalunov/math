import IUShaniDiagram
import IUGraph
import IUFactor
import IURecovery
import IUTagClass
import IUTagBorel

/-! Canonical-Equivalences.tex 644–683, §3.7.2. The printed height is n + 2. -/
open Set Function Filter Topology
namespace InvariantsUniversality.ShaniFilter

variable {n : ℕ} {Y : Type} [MeasurableSpace Y] {R : Y → Y → Prop}

theorem project_eq_trunc (x : X n) :
    project x = trunc (Nat.le_succ n) (forget x) := by
  apply Subtype.ext
  funext i
  exact (Fin.snoc_castSucc (α := fun _ => Mat) _ _ i).symm

theorem project_hom : HomB (@Sh n) shRel project :=
  ⟨project_meas, fun _ _ h => prev_hom.2 (forget_hom.2 h)⟩

theorem Classifiable.equivalence (cls : Classifiable R) : Equivalence R := by
  obtain ⟨_,_,h⟩ := cls
  exact ⟨fun x => (h x x).mpr (isoEquiv.refl _),
    fun e => (h _ _).mpr (isoEquiv.symm ((h _ _).mp e)),
    fun e d => (h _ _).mpr (isoEquiv.trans ((h _ _).mp e) ((h _ _).mp d))⟩

/-- The reverse direction has no constancy premise. -/
theorem largestReverse (n : ℕ) :
    StandardBorelSpace (Tagged n) ∧ Equivalence (@taggedRel n) ∧
    MeasurableSet {z : Tagged n × Tagged n | taggedRel z.1 z.2} ∧
    Classifiable (@taggedRel n) ∧
    ∃ f : X n → Tagged n, HomB E taggedRel f ∧ ∀ᵇ x, f x = .inr (project x) :=
  ⟨tagged_standard n,taggedEquivalence n,tagged_borel n,tagged_classifiable n,recovery n⟩

/-- The two generic conclusions can be witnessed on the very same Borel set.
The observer is chosen before the arbitrary target and homomorphism. -/
theorem commonDomain (single : SingleRows) (n : ℕ) :
    ∃ f : X n → Tagged n, HomB E taggedRel f ∧
      ∀ {Z : Type} [MeasurableSpace Z] {T : Z → Z → Prop}, Classifiable T →
      ∀ π : X n → Z, HomB E T π →
        ∃ U : Set (Level n), MeasurableSet U ∧ U ∈ residual (Level n) ∧
        ∃ h : U → Z, HomB (fun p q => shRel p.val q.val) T h ∧
        ∃ G : Set (X n), MeasurableSet G ∧ G ∈ residual (X n) ∧
        ∀ x ∈ G, f x = .inr (project x) ∧ ∃ v : project x ∈ U, T (π x) (h ⟨project x,v⟩) := by
  obtain ⟨f,hf,gen⟩ := recovery n
  refine ⟨f,hf,?_⟩
  intro Z _ T cls π hπ
  obtain ⟨U,mU,gU,h,hh,g⟩ := largestForward single cls.equivalence cls hπ
  obtain ⟨W,mW,gW,hW⟩ := witness (gen.and g)
  have dx : DenseRange (Subtype.val : X n → Raw n) :=
    (dense_of_mem_residual generic_X).mono fun z hz => ⟨⟨z,hz⟩,rfl⟩
  refine ⟨U,mU,gU,h,hh,Subtype.val ⁻¹' W,mW.preimage measurable_subtype_coe,
    downGeneric IsInducing.subtypeVal dx gW,?_⟩
  intro x hx
  obtain ⟨_,a,_⟩ := hW x.val hx
  exact a

/-- Both directions with the inherited generic factorization predicate. -/
theorem largestClassifiableObservation (single : SingleRows) (n : ℕ) :
    HomB (@Sh n) shRel project ∧
    (∀ {Z : Type} [MeasurableSpace Z] {T : Z → Z → Prop}, Classifiable T →
      ∀ π : X n → Z, HomB E T π → Factors shRel T project π) ∧
    Classifiable (@taggedRel n) ∧
    ∃ f : X n → Tagged n, HomB E taggedRel f ∧ ∀ᵇ x, f x = .inr (project x) :=
  ⟨project_hom,fun cls _ hπ => largestForward single cls.equivalence cls hπ,
    tagged_classifiable n,recovery n⟩

/-- Ordinary countable signatures, including functions and constants. -/
theorem factorSignature (single : SingleRows) {L F : ℕ → Type}
    [∀ k, Countable (L k)] [∀ k, Countable (F k)]
    (c : Y → SignatureCode L F) (hc : Measurable c)
    (h : ∀ y z, R y z ↔ signatureIso (c y) (c z)) {π : X n → Y}
    (hπ : HomB E R π) : Factors shRel R project π :=
  (largestClassifiableObservation single n).2.1 (classifiable_of_signature c hc h) π hπ

theorem largestTwo (single : SingleRows) :
    (Nonempty (Level 0) ∧ Subsingleton (Level 0)) ∧
    (∀ {Z : Type} [MeasurableSpace Z] {T : Z → Z → Prop}, Classifiable T →
      ∀ π : X 0 → Z, HomB E T π → ∃ y, ∀ᵇ x, T (π x) y) ∧
    ∃ p : Level 0, HomB (@E 0) shRel (fun _ => p) ∧ ∀ x : X 0, p = project x :=
  ⟨singleton,fun cls _ hπ => forwardTwo single cls.equivalence cls hπ,recoveryTwo⟩

end InvariantsUniversality.ShaniFilter

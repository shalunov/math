import IU981Base
import IUPrintedCompactChoice9697Fused
import IU981Analytic

/-! Theorem 9.8.1, Source/InvariantChoice.tex 2425–2428.
Name each digit of a Borel selector by a partition into Borel pieces.
The code for a piece is evaluated on the diagonal of Baire space. -/

namespace InvariantsUniversality.DoubleLarge

open Set MeasureTheory
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.CompactRandomChoice (HasInvariantStrictChoice)

abbrev Digits := ℕ → ℕ → B

/-- Validity, coverage, disjointness, invariance, and selection. Truth
records of the opposite sign let failures be witnessed analytically. -/
def Selects (c : PairCode) (d : Digits) : Prop :=
  (∀ n k, rawValid (interpretTags gateTag (d n k))) ∧
  (∀ n (x : B), ∃ k, ¬ Signed gateTag gateBase false (d n k) (x,x)) ∧
  (∀ n k j, k ≠ j → ∀ x : B, Signed gateTag gateBase true (d n k) (x,x) →
    ¬ Signed gateTag gateBase true (d n j) (x,x)) ∧
  (∀ n k (x y : B), Signed gateTag gateBase true c.1 (x,y) →
    Signed gateTag gateBase true (d n k) (x,x) →
    ¬ Signed gateTag gateBase false (d n k) (y,y)) ∧
  (∀ x y : B, (∀ n, Signed gateTag gateBase true (d n (y n)) (x,x)) →
    ¬ Signed gateTag gateBase false c.2 (x,y))

private theorem signs_iff {a : B} (ha : rawValid (interpretTags gateTag a)) (x y : B) :
    Signed gateTag gateBase true a (x,y) ↔ ¬ Signed gateTag gateBase false a (x,y) :=
  (truthPositive_iff gateBase ha (x,y)).trans
    (not_not.symm.trans (not_congr (truthNegative_iff gateBase ha (x,y))).symm)

private theorem digits_of_measurable {f : B → B} (hf : Measurable f) :
    ∃ d : Digits, (∀ n k, rawValid (interpretTags gateTag (d n k))) ∧
      ∀ n k (x : B), Signed gateTag gateBase true (d n k) (x,x) ↔ f x n = k := by
  have code (n k : ℕ) : ∃ a : B, rawValid (interpretTags gateTag a) ∧
      ∀ x : B, Signed gateTag gateBase true a (x,x) ↔ f x n = k := by
    let V : Set (B × B) := {p | f p.1 n = k}
    have hV : MeasurableSet V :=
      ((measurable_pi_apply n).comp (hf.comp measurable_fst)) (measurableSet_singleton k)
    obtain ⟨t, ht, he⟩ := hasGateCode V hV
    have hv : rawValid (interpretTags gateTag (packGate t)) := by rw [packGate_interpret]; exact ht
    refine ⟨packGate t, hv, fun x => (truthPositive_iff gateBase hv (x,x)).trans ?_⟩
    change (x,x) ∈ decodeRoot gateBase (interpretTags gateTag (packGate t)) hv ↔ (x,x) ∈ V
    rw [decodeRoot_congr gateBase (packGate_interpret t) hv ht, he]
  choose d hd he using code
  exact ⟨d, hd, he⟩

theorem selects_iff (c : PairCode) (hc : c ∈ WellFormedPair gateTag gateTag gateBase gateBase) :
    (∃ d, Selects c d) ↔
      HasInvariantStrictChoice (actualPairSetoid gateTag gateTag gateBase gateBase c)
        (actualPairField gateTag gateBase c) := by
  have hE (x y : B) : Signed gateTag gateBase true c.1 (x,y) ↔
      actualPairSetoid gateTag gateTag gateBase gateBase c x y := by
    rw [actualPairSetoid, dite_eq_left hc]
    exact truthPositive_iff gateBase hc.choose (x,y)
  have hP (x y : B) : (x,y) ∈ actualPairField gateTag gateBase c ↔
      ¬ Signed gateTag gateBase false c.2 (x,y) :=
    signs_iff hc.choose_spec.choose x y
  constructor
  · rintro ⟨d,hv,ht,hd,hi,hs⟩
    have cover (x : B) (n : ℕ) : ∃ k, Signed gateTag gateBase true (d n k) (x,x) := by
      obtain ⟨k,hk⟩ := ht n x
      exact ⟨k, (signs_iff (hv n k) x x).mpr hk⟩
    choose f hf using cover
    have cell (x : B) (n k : ℕ) : f x n = k ↔ Signed gateTag gateBase true (d n k) (x,x) := by
      constructor
      · rintro rfl
        exact hf x n
      · intro h
        by_contra hne
        exact hd n (f x n) k hne x (hf x n) h
    refine ⟨f, measurable_pi_iff.mpr (fun n => measurable_to_countable' (fun k => ?_)),
      ?_, fun x => (hP x (f x)).mpr (hs x (f x) (hf x))⟩
    · have hdg := decodeAt_measurable gateBase (completeBase_borel wideFieldBasic_borel) (hv n k)
      convert hdg.preimage (measurable_id.prodMk measurable_id) using 1
      ext x
      exact (cell x n k).trans (truthPositive_iff gateBase (hv n k) (x,x))
    · intro x y hxy
      funext n
      exact ((cell y n (f x n)).mpr ((signs_iff (hv n (f x n)) y y).mpr
        (hi n (f x n) x y ((hE x y).mpr hxy) (hf x n)))).symm
  · rintro ⟨f,hf,hi,hs⟩
    obtain ⟨d,hv,cell⟩ := digits_of_measurable hf
    refine ⟨d,hv,?_,?_,?_,?_⟩
    · intro n x
      exact ⟨f x n, (signs_iff (hv n (f x n)) x x).mp ((cell n _ x).mpr rfl)⟩
    · intro n k j hne x h₁ h₂
      exact hne (((cell n k x).mp h₁).symm.trans ((cell n j x).mp h₂))
    · intro n k x y hxy hx
      apply (signs_iff (hv n k) y y).mp
      apply (cell n k y).mpr
      rw [← hi x y ((hE x y).mp hxy)]
      exact (cell n k x).mp hx
    · intro x y hy
      have he : f x = y := funext fun n => (cell n (y n) x).mp (hy n)
      exact (hP x y).mp (he ▸ hs x)

#print axioms selects_iff

section
variable {X : Type} [TopologicalSpace X]


private theorem ca_nat {p : X → ℕ → Prop} (hp : ∀ n, CA (fun x => p x n)) :
    CA (fun x => ∀ n, p x n) := by
  unfold CA
  convert CompactEnvelope.analytic_some_countable (fun n x => ¬ p x n) hp using 1
  ext x
  exact not_forall

private theorem ca_exists_not [T2Space X] {p : X → ℕ → Prop} (hp : ∀ n, AN (fun x => p x n)) :
    CA (fun x => ∃ n, ¬ p x n) := by
  unfold CA
  convert an_all (p := p) hp using 1
  ext x
  exact not_exists.trans (forall_congr' fun _ => not_not)

private theorem ca_imp [T2Space X] {p q : X → Prop} (hp : AN p) (hq : CA q) :
    CA (fun x => p x → q x) := by
  unfold CA
  convert an_and (p := p) (q := fun x => ¬ q x) hp hq using 1
  ext x
  exact not_imp

private theorem signed_an [PolishSpace X] {a : X → B} {x y : X → B}
    (ha : Continuous a) (hx : Continuous x) (hy : Continuous y) (b : Bool) :
    AN (fun u => Signed gateTag gateBase b (a u) (x u,y u)) :=
  signed_test_analytic ha (hx.prodMk hy) gateTag gateBase
    (completeBase_borel wideFieldBasic_borel) b

private theorem digit_an [PolishSpace X] {d : X → Digits} {x : X → B}
    (hd : Continuous d) (hx : Continuous x) (n k : ℕ) (b : Bool) :
    AN (fun u => Signed gateTag gateBase b (d u n k) (x u,x u)) :=
  signed_an ((continuous_apply k).comp ((continuous_apply n).comp hd)) hx hx b

private theorem continuous_digit {d : X → Digits} {y : X → B}
    (hd : Continuous d) (hy : Continuous y) (n : ℕ) :
    Continuous (fun u => d u n (y u n)) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  apply ((continuous_apply (y p n)).comp ((continuous_apply n).comp hd)).continuousAt.congr_of_eventuallyEq
  have h := ((continuous_apply n).comp hy).continuousAt (x := p)
  filter_upwards [h.eventually ((isOpen_discrete ({y p n} : Set ℕ)).mem_nhds rfl)] with u hu
  exact congrArg (d u n) (show y u n = y p n from hu)

end

theorem selects_ca : AnalyticSet {p : PairCode × Digits | ¬ Selects p.1 p.2} := by
  have : PolishSpace (PairCode × Digits) := by constructor
  have : PolishSpace ((PairCode × Digits) × B) := by constructor
  have : PolishSpace (((PairCode × Digits) × B) × B) := by constructor
  unfold Selects
  refine ca_and ?_ (ca_and ?_ (ca_and ?_ (ca_and ?_ ?_)))
  · refine ca_nat fun n => ca_nat fun k => ?_
    exact (rawInvalid_analytic gateTag).preimage
      ((continuous_apply k).comp ((continuous_apply n).comp continuous_snd))
  · refine ca_nat fun n => ca_all (ca_exists_not fun k => ?_)
    exact digit_an continuous_fst.snd continuous_snd n k false
  · refine ca_nat fun n => ca_nat fun k => ca_nat fun j => ?_
    refine ca_imp (isClosed_const (p := k ≠ j)).analyticSet ?_
    exact ca_all (ca_imp (digit_an continuous_fst.snd continuous_snd n k true)
      (ca_not (digit_an continuous_fst.snd continuous_snd n j true)))
  · refine ca_nat fun n => ca_nat fun k => ca_all (ca_all ?_)
    exact ca_imp (signed_an continuous_fst.fst.fst.fst continuous_fst.snd continuous_snd true)
      (ca_imp (digit_an continuous_fst.fst.snd continuous_fst.snd n k true)
        (ca_not (digit_an continuous_fst.fst.snd continuous_snd n k false)))
  · refine ca_all (ca_all (ca_imp (an_all (fun n => ?_)) (ca_not ?_)))
    · exact signed_an (continuous_digit continuous_fst.fst.snd continuous_snd n)
        continuous_fst.snd continuous_fst.snd true
    · exact signed_an continuous_fst.fst.fst.snd continuous_fst.snd continuous_snd false

#print axioms selects_ca

end InvariantsUniversality.DoubleLarge

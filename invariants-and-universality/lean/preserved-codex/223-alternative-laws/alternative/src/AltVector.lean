import AltLaws

/-! Explicit pullbacks for arbitrary internal raw vector sets, and
the independent-sample interpretation of the original joint law. -/
open IU823
open IU1082 (real nat)
open ZFSet (pair)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.JPCube (fairHaar)
open scoped Classical ENNReal
noncomputable section
namespace IU223.Alt

set_option maxHeartbeats 200000
set_option maxRecDepth 1000
variable {M : U} {Z : TransitiveZF M} {α : Type*} {A : Box Z α}
variable {I J : Type} {L : ListIndex Z I} {K : ListIndex Z J}


def rawEvent (K : ListIndex Z J) (b : U) (z : J → R M) :=
  vec K (fun j => real (z j).val) ∈ b

theorem vraw (w : Raw K) : V (Re Z) (fun x => vec K (fun j => real (w.get j x).val)) := by
  let B := K.box.prod (Re Z)
  apply V.subset B
  · intro x v h
    obtain ⟨j,rfl⟩ := ZFSet.mem_range.mp h
    exact (B.spec _).mpr ⟨(j,w.get j x),rfl⟩
  have left := V.fst (Re Z) B
  have right := V.snd (Re Z) B
  have h := w.graph.comp (B:=(Re Z).prod B) (r:=fun p => (p.2.1,p.1))
    (((V.fst K.box (Re Z)).comp (r:=Prod.snd) right).pairing left)
  exact (h.eq ((V.snd K.box (Re Z)).comp (r:=Prod.snd) right)).congr
    fun p => (vec_mem K (fun j => real (w.get j p.1).val) p.2.1 (real p.2.2.val)).symm

theorem raw_test {b : U} (hb : b ∈ M) : Test K (rawEvent K b) :=
  fun w => (vraw w).mem (V.const hb)

variable {a : Base L} {F : Family L K} {μ ν : Laws K} {f g : Raw K}

theorem actual_projections (T : Splitting Z) (B : BorelAccuracy Z) (P : ProductInput Z)
    (h : Lift a F μ) (k : Lift a F ν) (hf : ProductOf μ f) (hg : ProductOf ν g) :
    ∃ l r : Raw K, (∀ b ∈ M, rate l (rawEvent K b) = rate f (rawEvent K b)) ∧
      (∀ b ∈ M, rate r (rawEvent K b) = rate g (rawEvent K b)) ∧
      ∀ x j, deg M (l.get j x).val = deg M (r.get j x).val := by
  obtain ⟨l,r,hl,hr,c⟩ := product_of_lifts T B P h k hf hg
  exact ⟨l,r,fun _ hb => hl _ (raw_test hb),fun _ hb => hr _ (raw_test hb),c⟩

def original (r : Representatives a F) : Raw K := ⟨r.pick,r.graph⟩

theorem original_valid (r : Representatives a F) : Valid a F (original r) := by
  intro j b _
  exact mass_congr_full Z ((r.correct j).mono fun _ h => iff_of_eq (congrArg (fun z => z ∈ b) h))

def copyValue (a : Base L) (F : Family L K) (b : U) :=
  mass (fun x => vec K (fun j => out a F j (fresh K j x)) ∈ b)

theorem compare_with_outputs (H : InternalProbability Z) (B : BorelAccuracy Z)
    (T : Splitting Z) (P : ProductInput Z) (r : Representatives a F) (h : Valid a F f)
    {b : U} (hb : b ∈ M) :
    rate (independent f) (quotient K b) = copyValue a F b := by
  refine (arbitrary_representatives T B P h (original_valid r) b hb).trans ?_
  exact mass_congr_full Z ((fresh_representatives H r).mono fun _ e =>
    iff_of_eq (congrArg (fun z => vec K z ∈ b) (funext e)))

theorem compare_product (H : InternalProbability Z) (B : BorelAccuracy Z)
    (T : Splitting Z) (P : ProductInput Z) (r : Representatives a F) (h : Lift a F μ)
    (hf : ProductOf μ f) {b : U} (hb : b ∈ M) :
    rate f (quotient K b) = copyValue a F b :=
  (product_projection T P hf (quotient_test hb)).trans
    (compare_with_outputs H B T P r (valid_of_lift h hf.1) hb)

def jointWith (a : Base L) (F : Family L K) (w : Raw K) :=
  ∀ b ∈ M, mass (fun x => (vector a F x).val ∈ b) = rate w (quotient K b)

theorem joint_with_iff (H : InternalProbability Z) (B : BorelAccuracy Z)
    (T : Splitting Z) (P : ProductInput Z) (r : Representatives a F) (h : Lift a F μ)
    (hf : ProductOf μ f) : jointWith a F f ↔ JointLaw a F := by
  apply forall_congr'
  intro b
  apply forall_congr'
  intro hb
  rw [compare_product H B T P r h hf hb]
  rfl

/-- The quantifier over raw laws is not restricted to those given by
a sampler in the input. Existence alone uses the real sampling interface. -/
theorem every_lift (H : InternalProbability Z) (B : BorelAccuracy Z) (T : Splitting Z)
    (P : ProductInput Z) (R₀ : Sampling Z) (r : Representatives a F) (h : Lift a F μ) :
    (∃ w : Raw K, ProductOf μ w) ∧
    (∀ w : Raw K, ProductOf μ w → ∀ b ∈ M, rate w (quotient K b) = copyValue a F b) ∧
    (∀ w : Raw K, ProductOf μ w → (jointWith a F w ↔ JointLaw a F)) := by
  obtain ⟨w,hw⟩ := R₀ μ
  exact ⟨⟨_,canonical_product P hw⟩,fun _ hw _ hb => compare_product H B T P r h hw hb,
    fun _ hw => joint_with_iff H B T P r h hw⟩

end IU223.Alt

import PowerPoint
import PowerCodes
import PowerTest
import PowerFreeze

/-! Countable powers and class complexity, §2.4.1 (ls:thirdpower).
The endpoints use the original countable power on ℕ → X throughout. -/
namespace InvariantsUniversality.ThirdPower
open Set Filter Topology
universe u v
variable {X : Type u} {Y : Type v} {E : X → X → Prop}

/-- Slot n contains coordinate i from the copy applied to block j, where n = pair j i. -/
def blocks (r : (ℕ → X) → ℕ → X) (x : ℕ → ℕ → X) (n : ℕ) :=
  r (x (Nat.unpair n).1) (Nat.unpair n).2

theorem blocks_red {r : (ℕ → X) → ℕ → X} (hr : Red (power E) (power E) r) :
    Red (power (power E)) (power E) (blocks r) := by
  intro x y
  constructor
  · intro h n
    exact (hr _ _ |>.mp (h (Nat.unpair n).1)) (Nat.unpair n).2
  · intro h j
    apply (hr _ _).mpr
    intro i
    simpa only [blocks, Nat.unpair_pair] using h (Nat.pair j i)

theorem blocks_measurable [MeasurableSpace X] {r : (ℕ → X) → ℕ → X} (mr : Measurable r) :
    Measurable (blocks r) := by
  apply Measurable.of_eval
  intro n
  exact (measurable_pi_apply (Nat.unpair n).2).comp
    (mr.comp (measurable_pi_apply (Nat.unpair n).1))

variable [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {H : Y → Y → Prop}

/-- Once the class closures have been fixed, apply the Borel tests on a single
family C of closed sets. The final embedding lands in the successful section. -/
theorem continuous_copy (e : Equivalence E) (emb : Embeds (power E))
    {r : (ℕ → X) → ℕ → X} (mr : Measurable r) (rr : Red (power E) (power E) r)
    (same : ∀ x y i, cls E (r x i) = cls E (r y i))
    (h : Equivalence H) (mH : MeasurableSet {p : Y × Y | H p.1 p.2}) (s : SigmaThree H)
    {f : (ℕ → X) → Y} (cf : Continuous f) (hom : Hom (power E) H f) :
    ∃ b : (ℕ → X) → ℕ → X, Measurable b ∧ Red (power E) (power E) b ∧
      ∀ x y, H (f (b x)) (f (b y)) := by
  let z : ℕ → ℕ → X := Classical.arbitrary _
  let C (i : ℕ) := cls E (blocks r z i)
  have cl (i : ℕ) : IsClosed (C i) := isClosed_closure
  have ne (i : ℕ) : (C i).Nonempty := ⟨_, subset_closure (e.refl (blocks r z i))⟩
  have fixed (x : ℕ → ℕ → X) : (fun i => cls E (blocks r x i)) = C :=
    funext fun i => same (x (Nat.unpair i).1) (z (Nat.unpair i).1) (Nat.unpair i).2
  let A (k : ℕ) := {x : ℕ → ℕ → X | ∀ᶠ v : Tail C k in residual _,
    H (f (paste (blocks r x) v)) (f (blocks r x))}
  have mA (k : ℕ) : MeasurableSet (A k) :=
    measurable_test mH cf.measurable (blocks_measurable mr) cl k
  have cover (x : ℕ → ℕ → X) : ∃ k, x ∈ A k := by
    have hp := pointwise e h s cf hom (blocks r x)
    rw [fixed x] at hp
    exact hp
  obtain ⟨k,g,cg,rg,pref,hg⟩ := freeze e A mA cover (fun i => (Nat.unpair i).1)
  obtain ⟨a,ca,ra,ha⟩ := emb (g ⁻¹' A k) ((mA k).preimage cg.measurable) hg
  refine ⟨blocks r ∘ g ∘ a, (blocks_measurable mr).comp (cg.measurable.comp ca.measurable),
    fun x y => (ra x y).trans ((rg _ _).trans (blocks_red rr _ _)), ?_⟩
  intro x y
  apply test_intersection h (k := k) cl ne _ (ha x) (ha y)
  intro i hi
  exact congrArg (fun row => r row (Nat.unpair i).2) (pref (a x) (a y) i hi)

/-- The nontrivial implication for an arbitrary single Borel target. -/
theorem forward (e : Equivalence E) (mE : MeasurableSet {p : X × X | E p.1 p.2})
    (emb : Embeds (power E)) (d : Perp (power E) (@Eq (ℕ → Bool)))
    (h : Equivalence H) (mH : MeasurableSet {p : Y × Y | H p.1 p.2}) (s : SigmaThree H) :
    Perp (power E) H := by
  intro f mf hom
  obtain ⟨U,mU,hU,cU⟩ := borel_continuousOn mf
  obtain ⟨a,ca,ra,ha⟩ := emb U mU hU
  have c : Continuous (f ∘ a) := cU.comp_continuous ca ha
  have ha' : Hom (power E) H (f ∘ a) := fun x y p => hom _ _ ((ra x y).mp p)
  obtain ⟨r,mr,rr,same⟩ := fixedClosures e mE emb d
  obtain ⟨b,mb,rb,hb⟩ := continuous_copy e emb mr rr same h mH s c ha'
  exact ⟨a ∘ b, ca.measurable.comp mb, fun x y => (rb x y).trans (ra _ _), hb⟩

/-- **Countable powers and class complexity** (ls:thirdpower, L899–943).
Δ is equality on Cantor space. The target universe is arbitrary. -/
theorem thirdpower (e : Equivalence E) (mE : MeasurableSet {p : X × X | E p.1 p.2})
    (emb : Embeds (power E)) :
    Perp (power E) (@Eq (ℕ → Bool)) ↔
      ∀ (Z : Type v) [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
        (R : Z → Z → Prop), Equivalence R → MeasurableSet {p : Z × Z | R p.1 p.2} →
          SigmaThree R → Perp (power E) R := by
  constructor
  · intro d Z _ _ _ _ R h mR s
    exact forward e mE emb d h mR s
  · intro all f mf hf
    let _ : PolishSpace (ℕ → Bool) := PolishSpace.mk
    let Z := ULift.{v} (ℕ → Bool)
    let _ : PolishSpace Z := Homeomorph.ulift.isClosedEmbedding.polishSpace
    have s : SigmaThree (@Eq Z) := by
      intro y
      exact ⟨fun _ => {y}, fun _ => isClosed_singleton.isGδ, by simp⟩
    have d := all Z Eq ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
      (measurableSet_eq_fun measurable_fst measurable_snd) s
    let u : (ℕ → Bool) → Z := ULift.up
    have cu : Continuous u := continuous_uliftUp
    obtain ⟨r,mr,rr,hr⟩ := d (u ∘ f) (cu.measurable.comp mf)
      (fun x y hxy => congrArg u (hf x y hxy))
    exact ⟨r,mr,rr, fun x y => congrArg ULift.down (hr x y)⟩

end InvariantsUniversality.ThirdPower

#check InvariantsUniversality.ThirdPower.pointwise
#print axioms InvariantsUniversality.ThirdPower.fixedClosures
#print axioms InvariantsUniversality.ThirdPower.freeze
#print axioms InvariantsUniversality.ThirdPower.continuous_copy
#print axioms InvariantsUniversality.ThirdPower.forward
#print axioms InvariantsUniversality.ThirdPower.perp_iff_range
#check InvariantsUniversality.ThirdPower.thirdpower
#print axioms InvariantsUniversality.ThirdPower.thirdpower

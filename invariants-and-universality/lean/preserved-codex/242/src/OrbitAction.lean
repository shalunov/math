import OrbitLabel
import OrbitField
import OrbitFix

/-! Actual product actions and closed labels. A cylinder can be any open subset
of the group here, including all finite-prefix cylinders of L982–984. -/
namespace InvariantsUniversality.ThirdOrbit
open Set Filter Topology TopologicalSpace MeasureTheory ThirdPower
universe u v w
variable (G : ℕ → Type v) (X : ℕ → Type u) [∀ i, Group (G i)] [∀ i, MulAction (G i) (X i)]

/-- The actual orbit relations, with the orientation used by Mathlib. -/
abbrev orbits (i : ℕ) : X i → X i → Prop := (MulAction.orbitRel (G i) (X i)).r

theorem orbits_equiv (i : ℕ) : Equivalence (orbits G X i) :=
  (MulAction.orbitRel (G i) (X i)).iseqv

variable {G X} {Y : Type w}

def act (g : ∀ i, G i) (x : ∀ i, X i) (i : ℕ) : X i := g i • x i

theorem act_related (g : ∀ i, G i) (x : ∀ i, X i) :
    prodRel (orbits G X) (act g x) x :=
  fun i => MulAction.mem_orbit_iff.mpr ⟨g i,rfl⟩

theorem move {x y : ∀ i, X i} (h : prodRel (orbits G X) y x) :
    ∃ g : ∀ i, G i, act g x = y := by
  choose g hg using fun i => MulAction.mem_orbit_iff.mp (h i)
  exact ⟨g, funext hg⟩

theorem move_tail {k : ℕ} {x y : ∀ i, X i} (h : prodRel (orbits G X) y x)
    (pref : ∀ i, i < k → x i = y i) :
    ∃ g : ∀ i, G i, act g x = y ∧ ∀ i, i < k → g i = 1 := by
  obtain ⟨g,rfl⟩ := move h
  refine ⟨fun i => if i < k then 1 else g i, ?_, fun i hi => ite_eq_left hi⟩
  funext i
  by_cases hi : i < k
  · simp only [act, ite_eq_left hi, one_smul]
    exact pref i hi
  · simp only [act, ite_eq_right hi]

theorem act_comp (g h : ∀ i, G i) (x : ∀ i, X i) :
    act g (act h x) = act (g*h) x := funext fun i => (mul_smul (g i) (h i) (x i)).symm

variable [∀ i, TopologicalSpace (G i)] [TopologicalSpace Y]

def orbitLabel (V : Set (∀ i, G i)) (f : (∀ i, X i) → Y) (x : ∀ i, X i) :=
  label V (fun g => f (act g x))

variable {f : (∀ i, X i) → Y} {V : Set (∀ i, G i)} {H : Y → Y → Prop}

theorem orbitLabel_iff (x : ∀ i, X i) (y : Y) :
    y ∈ orbitLabel V f x ↔ ∀ U ∈ 𝓝 y, ¬IsMeagre ({g | f (act g x) ∈ U} ∩ V) := Iff.rfl

theorem orbitLabel_closed (V : Set (∀ i, G i)) (f : (∀ i, X i) → Y) (x : ∀ i, X i) :
    IsClosed (orbitLabel V f x) := label_closed _ _

theorem orbitLabel_same [∀ i, IsTopologicalGroup (G i)] {k : ℕ}
    (stable : ∀ h : ∀ i, G i, (∀ i, i < k → h i = 1) →
      ∀ g : ∀ i, G i, g*h ∈ V ↔ g ∈ V)
    {x y : ∀ i, X i} (h : prodRel (orbits G X) y x) (pref : ∀ i, i < k → x i = y i) :
    orbitLabel V f x = orbitLabel V f y := by
  obtain ⟨g,rfl,hg⟩ := move_tail h pref
  simp only [orbitLabel, act_comp]
  exact (label_translate (Homeomorph.mulRight g) (stable g hg) (fun a => f (act a x))).symm

/-- The printed good-cylinder test on a variable closed subspace. -/
def Good (H : Y → Y → Prop) (V : Set (∀ i, G i)) (f : (∀ i, X i) → Y) (x : ∀ i, X i) : Prop :=
  ∀ᶠ y : ↥(orbitLabel V f x) in residual _, H y.val (f x)

variable [PolishSpace Y]

theorem orbitLabel_residual (V : Set (∀ i, G i)) (f : (∀ i, X i) → Y) (x : ∀ i, X i) :
    ∀ᶠ g in residual (∀ i, G i), g ∈ V → f (act g x) ∈ orbitLabel V f x :=
  label_residual _ _

/-- The same residual membership in the subspace V, with its own topology. -/
theorem orbitLabel_relative (o : IsOpen V) (x : ∀ i, X i) :
    ∀ᶠ g : V in residual _, f (act g.val x) ∈ orbitLabel V f x := by
  have tr := tendsto_residual_of_isOpenMap continuous_subtype_val o.isOpenMap_subtype_val
  exact (tr.eventually (orbitLabel_residual V f x)).mono fun g hg => hg g.property

theorem orbitLabel_hit {U : Set Y} (oU : IsOpen U) (x : ∀ i, X i) :
    (orbitLabel V f x ∩ U).Nonempty ↔ ¬ IsMeagre ({g | f (act g x) ∈ U} ∩ V) :=
  label_hit oU

variable [∀ i, PolishSpace (G i)]

theorem orbitLabel_nonempty (o : IsOpen V) (n : V.Nonempty) (x : ∀ i, X i) :
    (orbitLabel V f x).Nonempty := label_nonempty o n _

variable [∀ i, TopologicalSpace (X i)] [∀ i, ContinuousSMul (G i) (X i)] [∀ i, PolishSpace (X i)]
  [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)] [MeasurableSpace Y] [BorelSpace Y]

theorem orbitLabel_borel (mf : Measurable f) (oV : IsOpen V) (U : Set Y) (oU : IsOpen U) :
    MeasurableSet {x | (orbitLabel V f x ∩ U).Nonempty} := by
  let _ : MeasurableSpace (∀ i, G i) := borel _
  let _ : BorelSpace (∀ i, G i) := ⟨rfl⟩
  have c : Continuous (fun p : (∀ i, X i) × (∀ i, G i) => act p.2 p.1) :=
    continuous_pi fun i => ((continuous_apply i).comp continuous_snd).smul
      ((continuous_apply i).comp continuous_fst)
  exact label_hits_borel (F := fun x g => f (act g x)) (mf.comp c.measurable) oV U oU

/-- An explicit countable Borel hit code classifying equality of the closed labels. -/
theorem orbitLabel_code (mf : Measurable f) (oV : IsOpen V) :
    ∃ c : (∀ i, X i) → ℕ → Bool, Measurable c ∧
      ∀ x y, c x = c y ↔ orbitLabel V f x = orbitLabel V f y := by
  classical
  obtain ⟨U,b⟩ := exists_seq_basis Y
  let c (x : ∀ i, X i) (n : ℕ) := if (orbitLabel V f x ∩ U n).Nonempty then true else false
  refine ⟨c, Measurable.of_eval fun n => Measurable.ite
    (p := fun x => (orbitLabel V f x ∩ U n).Nonempty)
    (orbitLabel_borel mf oV _ (b.isOpen (mem_range_self n))) measurable_const measurable_const, ?_⟩
  intro x y
  constructor
  · intro h
    have hits (n : ℕ) : (U n ∩ orbitLabel V f x).Nonempty ↔ (U n ∩ orbitLabel V f y).Nonempty := by
      rw [inter_comm (U n), inter_comm (U n)]
      simpa [c] using congrFun h n
    rw [← (orbitLabel_closed V f x).closure_eq, ← (orbitLabel_closed V f y).closure_eq]
    ext z
    simp only [b.mem_closure_iff, forall_mem_range, hits]
  · intro h
    funext n
    simp only [c, h]

theorem good_borel (mH : MeasurableSet {p : Y × Y | H p.1 p.2})
    (mf : Measurable f) (oV : IsOpen V) : MeasurableSet {x | Good H V f x} := by
  let A : Set ((∀ i, X i) × Y) := {p | H p.2 (f p.1)}
  have ma : MeasurableSet A := mH.preimage (measurable_snd.prodMk (mf.comp measurable_fst))
  exact field_test (orbitLabel_closed V f) (orbitLabel_borel mf oV) ma

end InvariantsUniversality.ThirdOrbit

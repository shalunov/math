import OrbitAction
import OrbitSeparate
import OrbitBasis

/-! §2.4.2, L982–1004. Good cylinders, the orbit core of each test and the
invariant coanalytic cover. We separate only after proving the cover. -/
namespace InvariantsUniversality.ThirdOrbit
open Set Filter Topology TopologicalSpace MeasureTheory ThirdPower
universe u v w

/-- The largest invariant subset of a test for an equivalence relation P. -/
def core {T : Type*} (P : T → T → Prop) (B : Set T) : Set T :=
  {x | ∃ y ∈ Bᶜ, P y x}ᶜ

theorem core_inv {T : Type*} {P : T → T → Prop} (e : Equivalence P) (B : Set T)
    (x y : T) (h : P x y) (hx : x ∈ core P B) : y ∈ core P B := by
  rintro ⟨z,hz,p⟩
  exact hx ⟨z,hz,e.trans p (e.symm h)⟩

theorem core_sub {T : Type*} {P : T → T → Prop} (e : Equivalence P) (B : Set T) :
    core P B ⊆ B := by
  intro x hx
  by_contra h
  exact hx ⟨x,h,e.refl x⟩

theorem core_coanalytic {T : Type*} [TopologicalSpace T] [PolishSpace T]
    [MeasurableSpace T] [BorelSpace T] {P : T → T → Prop}
    (m : MeasurableSet {p : T × T | P p.1 p.2}) {B : Set T} (mb : MeasurableSet B) :
    AnalyticSet (core P B)ᶜ := by
  rw [core,compl_compl]
  exact analytic_saturation m mb.compl

/-- A Borel trace covered by countably many Gδ sets is residually in one
of them on a nonempty open set. -/
theorem open_piece {T : Type*} [TopologicalSpace T] [PolishSpace T] [Nonempty T]
    [MeasurableSpace T] [BorelSpace T] {Y : Type*} [TopologicalSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {p : T → Y} (mp : Measurable p)
    {D : ℕ → Set Y} (gd : ∀ n, IsGδ (D n)) (cov : ∀ g, p g ∈ ⋃ n, D n) :
    ∃ (n : ℕ) (O : Set T), IsOpen O ∧ O.Nonempty ∧
      ∀ᶠ g in residual T, g ∈ O → p g ∈ D n := by
  have hn : ∃ n, ¬IsMeagre (p ⁻¹' D n) := by
    by_contra! h
    apply not_isMeagre_of_mem_residual (univ_mem : univ ∈ residual T)
    apply (isMeagre_iUnion h).mono
    rw [← preimage_iUnion]
    exact fun g _ => cov g
  obtain ⟨n,non⟩ := hn
  obtain ⟨O,oO,eq⟩ := ((gd n).measurableSet.preimage mp).baireMeasurableSet.residualEq_isOpen
  refine ⟨n,O,oO,?_,eq.mem_iff.mono fun _ h => h.mpr⟩
  by_contra empty
  apply non
  dsimp [IsMeagre]
  filter_upwards [eq.mem_iff] with g hg
  exact fun h => empty ⟨g,hg.mp h⟩

variable {G : ℕ → Type v} {X : ℕ → Type u} {Y : Type w}
    [∀ i, Group (G i)] [∀ i, MulAction (G i) (X i)]
    [∀ i, TopologicalSpace (G i)] [TopologicalSpace Y]

def hasGood (H : Y → Y → Prop) (V : ℕ → Set (∀ i, G i)) (f : (∀ i, X i) → Y) :=
  ⋃ n, {x | Good H (V n) f x}

variable [∀ i, PolishSpace (G i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, ContinuousSMul (G i) (X i)] [∀ i, PolishSpace (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, BorelSpace (X i)]
    [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {H : Y → Y → Prop} {f : (∀ i, X i) → Y}

theorem hasGood_borel (mH : MeasurableSet {p : Y × Y | H p.1 p.2})
    (mf : Measurable f) {V : ℕ → Set (∀ i, G i)} (oV : ∀ n, IsOpen (V n)) :
    MeasurableSet (hasGood H V f) :=
  MeasurableSet.iUnion fun n => good_borel mH mf (oV n)

variable [∀ i, IsTopologicalGroup (G i)]

/-- Choose a length k working for the entire orbit. The cylinder index n may
depend on the translated point, while the Gδ component D is unchanged. -/
theorem orbit_cover (h : Equivalence H) (s : SigmaThree H) (mf : Measurable f)
    (hom : Hom (prodRel (orbits G X)) H f)
    {V : ℕ → ℕ → Set (∀ i, G i)}
    (shrink : ∀ O : Set (∀ i, G i), IsOpen O → O.Nonempty →
        ∃ k, ∀ a : (∀ i, G i), ∃ n, ∀ g ∈ V k n, g * a ∈ O)
    (x : ∀ i, X i) :
    ∃ k, x ∈ core (prodRel (orbits G X)) (hasGood H (V k) f) := by
  let _ : MeasurableSpace (∀ i, G i) := borel _
  let _ : BorelSpace (∀ i, G i) := ⟨rfl⟩
  obtain ⟨D,gd,eq⟩ := s (f x)
  have c : Continuous (fun g : ∀ i, G i => act g x) :=
    continuous_pi fun i => (continuous_apply i).smul continuous_const
  have cov (g : ∀ i, G i) : f (act g x) ∈ ⋃ n, D n := by
    rw [← eq]
    exact hom _ _ (act_related g x)
  obtain ⟨j,O,oO,nO,reg⟩ := open_piece (mf.comp c.measurable) gd cov
  obtain ⟨k,small⟩ := shrink O oO nO
  refine ⟨k,?_⟩
  rintro ⟨y,hy,p⟩
  obtain ⟨a,rfl⟩ := move p
  obtain ⟨n,hn⟩ := small a
  apply hy
  apply mem_iUnion.mpr
  refine ⟨n,?_⟩
  let e := Homeomorph.mulRight a
  have reg' : ∀ᶠ g in residual (∀ i, G i), g ∈ V k n → f (act g (act a x)) ∈ D j := by
    have tr := tendsto_residual_of_isOpenMap e.continuous e.isOpenMap
    filter_upwards [tr.eventually reg] with g hg hv
    rw [act_comp]
    exact hg (hn g hv)
  have part : D j ⊆ {z | H z (f x)} := by
    rw [eq]
    exact subset_iUnion _ j
  exact (label_piece (p := fun g => f (act g (act a x))) (gd j) reg').mono
    fun _ hz => h.trans (part hz) (h.symm (hom _ _ p))

/-- An invariant Borel refinement obtained from the actual coanalytic sets A_k. -/
theorem good_refinement
    (m : ∀ i, MeasurableSet {p : X i × X i | orbits G X i p.1 p.2})
    (h : Equivalence H) (mH : MeasurableSet {p : Y × Y | H p.1 p.2})
    (s : SigmaThree H) (mf : Measurable f) (hom : Hom (prodRel (orbits G X)) H f)
    {V : ℕ → ℕ → Set (∀ i, G i)} (oV : ∀ k n, IsOpen (V k n))
    (shrink : ∀ O : Set (∀ i, G i), IsOpen O → O.Nonempty →
        ∃ k, ∀ a : (∀ i, G i), ∃ n, ∀ g ∈ V k n, g * a ∈ O) :
    ∃ B : ℕ → Set (∀ i, X i), (∀ k, MeasurableSet (B k)) ∧
      (∀ k, B k ⊆ core (prodRel (orbits G X)) (hasGood H (V k) f)) ∧
      (∀ k x y, prodRel (orbits G X) x y → x ∈ B k → y ∈ B k) ∧ ∀ x, ∃ k, x ∈ B k := by
  have e := prod_equiv (orbits_equiv G X)
  exact invariant_cover e (prod_borel m) _
    (fun k => core_coanalytic (prod_borel m) (hasGood_borel mH mf (oV k)))
    (fun _ => core_inv e _) (orbit_cover h s mf hom shrink)

end InvariantsUniversality.ThirdOrbit

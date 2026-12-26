import IU931SectionSeven

/-! Open sets of transporters have Borel hit tests when the orbit graph
is Borel. Realize the graph as a Polish space on which the first coordinate
is continuous. Its fibers are closed transitive spaces for the second-coordinate
action. Relative openness there gives countable tests for the transporters. -/

namespace InvariantsUniversality.ProductsAndOrbit931
open Set TopologicalSpace MeasureTheory Filter
open HKLColoring (graphOf)

universe u v w

variable {G : Type w} [Group G] [TopologicalSpace G] [PolishSpace G] [IsTopologicalGroup G]

section Effros
variable {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [MulAction G Y] [ContinuousSMul G Y]

private theorem local_nonmeager (trans : ∀ x y : Y, orbitRel G x y)
    (x : Y) {U : Set G} (ho : IsOpen U) (h1 : (1 : G) ∈ U) :
    ¬ IsMeagre {y | move U x y} := by
  let d := denseSeq G
  intro hm
  have small (n : ℕ) : IsMeagre {y : Y | move U x ((d n)⁻¹ • y)} :=
    hm.preimage_of_isOpenMap (continuous_const_smul _) (isOpenMap_smul _)
  apply not_isMeagre_of_isOpen isOpen_univ ⟨x, mem_univ _⟩
  apply (isMeagre_iUnion small).mono
  intro y _
  obtain ⟨g, rfl⟩ := trans x y
  have op : IsOpen ((fun a : G => a⁻¹ * g) ⁻¹' U) :=
    ho.preimage (continuous_id.inv.mul continuous_const)
  have hit : g ∈ (fun a : G => a⁻¹ * g) ⁻¹' U := by simpa using h1
  obtain ⟨n, hn⟩ := (denseRange_denseSeq G).exists_mem_open op ⟨g, hit⟩
  exact mem_iUnion.mpr ⟨n, (d n)⁻¹ * g, hn, mul_smul _ _ x⟩

omit [PolishSpace G] in
private theorem smaller_window {U : Set G} (ho : IsOpen U) (h1 : (1 : G) ∈ U) :
    ∃ W : Set G, IsOpen W ∧ (1 : G) ∈ W ∧ ∀ g ∈ W, ∀ k ∈ W, k⁻¹ * g ∈ U := by
  have op : IsOpen {p : G × G | p.2⁻¹ * p.1 ∈ U} :=
    ho.preimage (continuous_snd.inv.mul continuous_fst)
  obtain ⟨D, E, od, oe, hd, he, sub⟩ := isOpen_prod_iff.mp op 1 1
    (show (1 : G)⁻¹ * 1 ∈ U by simpa using h1)
  exact ⟨D ∩ E, od.inter oe, ⟨hd, he⟩, fun g hg k hk =>
    sub (show (g, k) ∈ D ×ˢ E from ⟨hg.1, hk.2⟩)⟩

/-- Effros openness at a point of a transitive Polish action. -/
private theorem local_open (trans : ∀ x y : Y, orbitRel G x y) (x : Y)
    {U : Set G} (ho : IsOpen U) (h1 : (1 : G) ∈ U) :
    ∃ O : Set Y, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, move U x y := by
  obtain ⟨V, ov, v1, smallV⟩ := smaller_window ho h1
  obtain ⟨W, ow, w1, smallW⟩ := smaller_window ov v1
  have bp : BaireMeasurableSet {y | move W x y} :=
    move_baire continuous_const continuous_id ow
  obtain ⟨P, op, he⟩ := bp.residualEq_isOpen
  have he' := eventuallyEqSet_iff.mp he
  have hit : P.Nonempty := by
    by_contra hn
    exact local_nonmeager trans x ow w1 (he'.mono fun y h hy => hn ⟨y, h.mp hy⟩)
  have inside (y) (hy : y ∈ P) : move V x y := by
    let D := W ∩ (fun g : G => g • y) ⁻¹' P
    have od : IsOpen D := ow.inter (op.preimage (continuous_id.smul continuous_const))
    have d1 : (1 : G) ∈ D := ⟨w1, show (1 : G) • y ∈ P by simpa using hy⟩
    have meet : ∃ z, move D y z ∧ move W x z := by
      by_contra hn
      apply local_nonmeager trans y od d1
      refine he'.mono ?_
      rintro z hz ⟨k, hk, rfl⟩
      exact hn ⟨_, ⟨k, hk, rfl⟩, hz.mpr hk.2⟩
    obtain ⟨_, ⟨k, hk, rfl⟩, ⟨g, hg, eg⟩⟩ := meet
    exact ⟨k⁻¹ * g, smallW g hg k hk.1, by rw [mul_smul, eg, inv_smul_smul]⟩
  obtain ⟨z, hz⟩ := hit
  obtain ⟨k, hk, ek⟩ := inside z hz
  refine ⟨(fun y => k • y) ⁻¹' P, op.preimage (continuous_const_smul k), ?_, ?_⟩
  · exact show k • x ∈ P by rwa [ek]
  · intro y hy
    obtain ⟨g, hg, eg⟩ := inside (k • y) hy
    exact ⟨k⁻¹ * g, smallV g hg k hk, by rw [mul_smul, eg, inv_smul_smul]⟩

/-- If the orbit of y is closed, small moves from y contain a relative
neighborhood of y in the orbit. -/
private theorem local_relative (y : Y) (closed : IsClosed {z | orbitRel G y z})
    {U : Set G} (ho : IsOpen U) (h1 : (1 : G) ∈ U) :
    ∃ O : Set Y, IsOpen O ∧ y ∈ O ∧ ∀ z ∈ O, orbitRel G y z → move U y z := by
  let S := {z | orbitRel G y z}
  let : PolishSpace S := closed.polishSpace
  let : MulAction G S := {
    smul g z := ⟨g • z.val, (orbitRel G).trans z.property ⟨g, rfl⟩⟩
    one_smul z := Subtype.ext (one_smul G z.val)
    mul_smul g k z := Subtype.ext (mul_smul g k z.val) }
  have : ContinuousSMul G S :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have tr (a b : S) : orbitRel G a b := by
    obtain ⟨g, hg⟩ := (orbitRel G).trans ((orbitRel G).symm a.property) b.property
    exact ⟨g, Subtype.ext hg⟩
  obtain ⟨L, ol, hl, sub⟩ := local_open tr ⟨y, (orbitRel G).refl y⟩ ho h1
  obtain ⟨O, op, rfl⟩ := isOpen_induced_iff.mp ol
  refine ⟨O, op, hl, ?_⟩
  intro z hz h
  obtain ⟨g, hg, eg⟩ := sub ⟨z, h⟩ hz
  exact ⟨g, hg, congrArg Subtype.val eg⟩

end Effros

section Tests
variable {Y : Type v} [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  [MulAction G Y] [ContinuousSMul G Y]

omit [IsTopologicalGroup G] in
/-- Countable tests for membership in the closure of the local orbit
of a Borelly assigned base point. -/
private theorem closure_borel (d : Y → Y) (md : Measurable d) {W : Set G} (ow : IsOpen W) :
    MeasurableSet {y | y ∈ closure ((fun g : G => g • d y) '' W)} := by
  let D := {n : ℕ | denseSeq G n ∈ W}
  let H (A : Set Y) := Aᶜ ∪ ⋃ n ∈ D, {y | denseSeq G n • d y ∈ A}
  have mH (A) (ha : A ∈ countableBasis Y) : MeasurableSet (H A) := by
    have mA := ((isBasis_countableBasis Y).isOpen ha).measurableSet
    exact mA.compl.union (MeasurableSet.biUnion (to_countable D) fun n _ =>
      mA.preimage ((continuous_const_smul (denseSeq G n)).measurable.comp md))
  suffices {y | y ∈ closure ((fun g : G => g • d y) '' W)} =
      ⋂ A ∈ countableBasis Y, H A by
    rw [this]
    exact MeasurableSet.biInter (countable_countableBasis Y) mH
  ext y
  change y ∈ closure ((fun g : G => g • d y) '' W) ↔ _
  rw [(isBasis_countableBasis Y).mem_closure_iff, mem_iInter₂]
  constructor
  · intro h A ha
    by_cases hy : y ∈ A
    · obtain ⟨_, hh, g, hg, rfl⟩ := h A ha hy
      have op : IsOpen (W ∩ (fun t : G => t • d y) ⁻¹' A) :=
        ow.inter (((isBasis_countableBasis Y).isOpen ha).preimage
          (continuous_id.smul continuous_const))
      obtain ⟨n, hn, hna⟩ := (denseRange_denseSeq G).exists_mem_open op ⟨g, hg, hh⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨n, hn, hna⟩)
    · exact Or.inl hy
  · intro h A ha hy
    obtain ⟨n, hn, hna⟩ := mem_iUnion₂.mp ((h A ha).resolve_left (not_not.mpr hy))
    exact ⟨_, hna, denseSeq G n, hn, rfl⟩

private theorem closed_orbit_test (d : Y → Y) (md : Measurable d)
    (same : ∀ y, orbitRel G y (d y)) (closed : ∀ y : Y, IsClosed {z | orbitRel G y z})
    {V : Set G} (op : IsOpen V) : MeasurableSet {y | move V (d y) y} := by
  let C := {W ∈ countableBasis G | ∃ U : Set G, IsOpen U ∧ (1 : G) ∈ U ∧
    ∀ h ∈ U, ∀ g ∈ W, h⁻¹ * g ∈ V}
  have cc : C.Countable := (countable_countableBasis G).mono fun _ h => h.1
  have eq : {y | move V (d y) y} =
      ⋃ W ∈ C, {y | y ∈ closure ((fun g : G => g • d y) '' W)} := by
    ext y
    rw [mem_iUnion₂]
    constructor
    · rintro ⟨g, hg, eg⟩
      have oq : IsOpen {p : G × G | p.1⁻¹ * p.2 ∈ V} :=
        op.preimage (continuous_fst.inv.mul continuous_snd)
      obtain ⟨U, L, ou, ol, hu, hl, sub⟩ :=
        isOpen_prod_iff.mp oq 1 g (show (1 : G)⁻¹ * g ∈ V by simpa using hg)
      obtain ⟨W, hw, hgw, sw⟩ := (isBasis_countableBasis G).exists_subset_of_mem_open hl ol
      refine ⟨W, ⟨hw, U, ou, hu, ?_⟩, subset_closure ⟨g, hgw, eg⟩⟩
      exact fun h hh k hk => sub (show (h,k) ∈ U ×ˢ L from ⟨hh, sw hk⟩)
    · rintro ⟨W, ⟨_, U, ou, hu, sub⟩, hy⟩
      obtain ⟨O, oo, hyo, localMove⟩ := local_relative y (closed y) ou hu
      obtain ⟨z, hz, g, hg, eg⟩ := mem_closure_iff.mp hy O oo hyo
      change g • d y = z at eg
      obtain ⟨h, hh, eh⟩ := localMove z hz ((orbitRel G).trans (same y) ⟨g, eg⟩)
      exact ⟨h⁻¹ * g, sub h hh g hg, by rw [mul_smul, eg, ← eh, inv_smul_smul]⟩
  rw [eq]
  exact MeasurableSet.biUnion cc fun W hw =>
    closure_borel d md ((isBasis_countableBasis G).isOpen hw.1)

end Tests

/-- Realize a Borel action with a complete Borel invariant as a continuous
action with closed orbits. The distinguished point d y can vary measurably. -/
private theorem invariant_test [MeasurableSpace G] [BorelSpace G]
    {Y : Type v} [MeasurableSpace Y] [StandardBorelSpace Y] [MulAction G Y]
    (act : Measurable (fun p : G × Y => p.1 • p.2))
    {X : Type u} [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : Y → X) (mf : Measurable f)
    (hf : ∀ y z, orbitRel G y z ↔ f y = f z)
    (d : Y → Y) (md : Measurable d) (same : ∀ y, f y = f (d y))
    {V : Set G} (op : IsOpen V) : MeasurableSet {y | move V (d y) y} := by
  let D := (fun A : Set X => f ⁻¹' A) '' countableBasis X
  have mD : ∀ A ∈ D, MeasurableSet A := by
    rintro _ ⟨A, ha, rfl⟩
    exact ((isBasis_countableBasis X).isOpen ha).measurableSet.preimage mf
  obtain ⟨τ, pol, bor, ca, test⟩ :=
    vaught_realization act D ((countable_countableBasis X).image _) mD
  have cf : Continuous f := by
    apply (isBasis_countableBasis X).continuous_iff.mpr
    intro A ha
    obtain ⟨W, hw, hw1, _⟩ := (isBasis_countableBasis G).exists_subset_of_mem_open
      (mem_univ (1 : G)) isOpen_univ
    have eq : f ⁻¹' A = {y | ¬ IsMeagre ({g : G | g • y ∈ f ⁻¹' A} ∩ W)} := by
      ext y
      have sameg (g : G) : f (g • y) = f y := ((hf y _).mp ⟨g, rfl⟩).symm
      constructor
      · intro hy hm
        apply not_isMeagre_of_isOpen ((isBasis_countableBasis G).isOpen hw) ⟨1, hw1⟩
        apply hm.mono
        intro g hg
        exact ⟨show f (g • y) ∈ A by rw [sameg]; exact hy, hg⟩
      · intro h
        obtain ⟨g, hg, _⟩ := nonempty_of_not_isMeagre h
        change f (g • y) ∈ A at hg
        rwa [sameg] at hg
    rw [eq]
    exact test _ ⟨A, ha, rfl⟩ W hw
  refine closed_orbit_test d md (fun y => (hf _ _).mpr (same y)) ?_ op
  intro y
  simp only [hf]
  exact isClosed_eq continuous_const cf

/-- Gao 7.1.2, open transporter test. Work on the actual Borel orbit
graph and let the group move just the second coordinate. -/
theorem move_open_borel {G : Type w} [Group G] [MetricSpace G] [PolishSpace G]
    [IsTopologicalGroup G] {X : Type u} [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousSMul G X]
    (bor : MeasurableSet (graphOf (orbitRel G (X := X))))
    {V : Set G} (op : IsOpen V) :
    MeasurableSet {p : X × X | move V p.1 p.2} := by
  let : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let E := graphOf (orbitRel G (X := X))
  let : StandardBorelSpace E := bor.standardBorel
  let : MulAction G E := {
    smul g p := ⟨(p.val.1, g • p.val.2), (orbitRel G).trans p.property ⟨g, rfl⟩⟩
    one_smul p := Subtype.ext (Prod.ext rfl (one_smul G p.val.2))
    mul_smul g h p := Subtype.ext (Prod.ext rfl (mul_smul g h p.val.2)) }
  let f (p : E) := p.val.1
  let d (p : E) : E := ⟨(p.val.1, p.val.1), (orbitRel G).refl _⟩
  have mf : Measurable f := measurable_fst.comp measurable_subtype_coe
  have ms : Measurable (fun p : E => p.val.2) := measurable_snd.comp measurable_subtype_coe
  have md : Measurable d := (mf.prodMk mf).subtype_mk
  have act : Measurable (fun p : G × E => p.1 • p.2) :=
    ((mf.comp measurable_snd).prodMk
      (continuous_smul.measurable.comp (measurable_fst.prodMk (ms.comp measurable_snd)))).subtype_mk
  have hf (y z : E) : orbitRel G y z ↔ f y = f z := by
    constructor
    · rintro ⟨g, rfl⟩
      rfl
    · intro e
      have h : orbitRel G (f y) z.val.2 := by rw [e]; exact z.property
      obtain ⟨g, eg⟩ := (orbitRel G).trans ((orbitRel G).symm y.property) h
      exact ⟨g, Subtype.ext (Prod.ext e eg)⟩
  have m := invariant_test act f mf hf d md (fun _ => rfl) op
  have eq : {p : X × X | move V p.1 p.2} = Subtype.val '' {p : E | move V (d p) p} := by
    ext p
    constructor
    · rintro ⟨g, hg, eg⟩
      exact ⟨⟨p, g, eg⟩, ⟨g, hg, Subtype.ext (Prod.ext rfl eg)⟩, rfl⟩
    · rintro ⟨q, ⟨g, hg, eg⟩, rfl⟩
      exact ⟨g, hg, congrArg (fun p : E => p.val.2) eg⟩
  rw [eq]
  exact bor.subtype_image m

end InvariantsUniversality.ProductsAndOrbit931

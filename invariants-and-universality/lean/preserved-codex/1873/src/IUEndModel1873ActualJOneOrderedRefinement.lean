import IUWholePrefixClassUpper
import IUOrdinalConditionalSpine
import HostUp
import IUGregoryActualInjectiveFirstJumpOrderedTransfer

open Set Function MeasureTheory Ordinal
open scoped Classical

namespace InvariantsUniversality.EndModel
open Chapter4.Interval
open HomogeneousHost GregoryFragment GregoryPairs

universe u x y r w

theorem literalPrintableFS_one (L : LadderSystem.{u}) :
    FS L (1 : Ordinal.{u}) = Jump Chapter4.Interval.Cantor := by
  simpa only [zero_add, fs_zero] using fs_add_one L 0

theorem literalFirstJump_eq_range (p q : ValueList) :
    (Jump Chapter4.Interval.Cantor).rel p q ↔ range p = range q := by
  change ((∀ n, ∃ m, p n = q m) ∧ (∀ m, ∃ n, p n = q m)) ↔ range p = range q
  constructor
  · intro h
    ext z
    constructor
    · rintro ⟨n,rfl⟩
      obtain ⟨m,hm⟩ := h.1 n
      exact ⟨m,hm.symm⟩
    · rintro ⟨m,rfl⟩
      exact h.2 m
  · intro h
    constructor
    · intro n
      have hp : p n ∈ range q := h ▸ mem_range_self n
      obtain ⟨m,hm⟩ := hp
      exact ⟨m,hm.symm⟩
    · intro m
      change q m ∈ range p
      exact h.symm ▸ mem_range_self m

theorem literalInjectiveFirstJump_to_printedFS_one (L : LadderSystem.{u}) :
    ∃ e : InjectiveFirstJumpList → (FS L 1).carrier, Measurable e ∧
      ∀ p q, injectiveFirstJumpSetoid.r p q ↔ (FS L 1).rel (e p) (e q) := by
  rw [literalPrintableFS_one L]
  exact ⟨Subtype.val,measurable_subtype_coe,fun p q => (literalFirstJump_eq_range p.val q.val).symm⟩

theorem literalPrintedFS_one_to_injectiveFirstJump (L : LadderSystem.{u}) :
    ∃ e : (FS L 1).carrier → InjectiveFirstJumpList, Measurable e ∧
      ∀ p q, (FS L 1).rel p q ↔ injectiveFirstJumpSetoid.r (e p) (e q) := by
  rw [literalPrintableFS_one L]
  exact ⟨firstJumpEncode,firstJumpEncode_measurable,fun p q =>
    (literalFirstJump_eq_range p q).trans (firstJumpEncode_exact p q).symm⟩

/-- Apply the actual ordered, arbitrary-standard-Borel-value arrow on
the canonical J₁ already supplied by the common-solution proof. The
new F-copy is entirely inside the given image, not a separately
chosen homogeneous domain on the original host. -/
theorem original1873_ordered_refinement_of_one_fixed_J1_copy
    (L : LadderSystem.{u}) {X : Type x} [MeasurableSpace X]
    {Y : Type y} [MeasurableSpace Y] [StandardBorelSpace Y]
    (E : Setoid X) (F : Setoid Y)
    (bF : MeasurableSet {p : Y × Y | F.r p.1 p.2})
    (below : Chapter1.Reduces F.r (FS L 1).rel) (pin : PrintedFirstJumpLiteralPosetPinned F)
    (g : (FS L 1).carrier → X) (mg : Measurable g)
    (gRed : ∀ a b, (FS L 1).rel a b ↔ E.r (g a) (g b))
    {I : Type r} [Countable I] {W : I → Type w}
    [∀ i, MeasurableSpace (W i)] [∀ i, StandardBorelSpace (W i)]
    (read : ∀ i, PairApart E → W i) (mRead : ∀ i, Measurable (read i))
    (inv : ∀ i (p q : PairApart E), E.r p.val.1 q.val.1 →
      E.r p.val.2 q.val.2 → read i p = read i q) :
    ∃ f : Y → (FS L 1).carrier, Measurable f ∧
      ∃ red : ∀ a b, F.r a b ↔ E.r (g (f a)) (g (f b)),
        ∀ i (p q : PairApart F), read i (hostPairMap E F (g ∘ f) red p) =
          read i (hostPairMap E F (g ∘ f) red q) := by
  let A := FS L (1 : Ordinal.{u})
  let D : Setoid A.carrier := ⟨A.rel,A.equiv⟩
  let _ : StandardBorelSpace A.carrier := fsStandard L 1
  obtain ⟨j,mj,jRed⟩ := literalInjectiveFirstJump_to_printedFS_one L
  obtain ⟨k,mk,kRed⟩ := literalPrintedFS_one_to_injectiveFirstJump L
  obtain ⟨b,mb,bRed⟩ := below
  have below' : PrintedInjectiveFirstJumpReduction F :=
    ⟨k ∘ b,mk.comp mb,fun a d => (bRed a d).trans (kRed (b a) (b d))⟩
  have pin' := printedFirstJumpBareGroundPinned_iff_literalPoset.mpr pin
  have arr : OrderedHostArrow.{0,y,r,w} D F :=
    host_up_ordered D F (fsBorel L 1) bF below' pin' j mj jRed
  let ordered (i : I) (p : PairApart D) : W i := read i (hostPairMap E D g gRed p)
  have mOrdered (i : I) : Measurable (ordered i) :=
    (mRead i).comp (measurable_hostPairMap E D mg gRed)
  have iOrdered (i : I) (p q : PairApart D) (h₁ : D.r p.val.1 q.val.1)
      (h₂ : D.r p.val.2 q.val.2) : ordered i p = ordered i q :=
    inv i _ _ ((gRed _ _).mp h₁) ((gRed _ _).mp h₂)
  obtain ⟨H,f,_,_,mf,fr,flat⟩ := arr ordered mOrdered iOrdered
  let f' (a : Y) : A.carrier := (f a).val
  refine ⟨f',measurable_subtype_coe.comp mf,
    fun a b => (fr a b).trans (gRed (f' a) (f' b)),?_⟩
  intro i p q
  exact flat i (f p.val.1) (f p.val.2) (f q.val.1) (f q.val.2)
    (fun h => p.property ((fr _ _).mpr h)) (fun h => q.property ((fr _ _).mpr h))

#print axioms literalInjectiveFirstJump_to_printedFS_one
#print axioms literalPrintedFS_one_to_injectiveFirstJump
#print axioms original1873_ordered_refinement_of_one_fixed_J1_copy

end InvariantsUniversality.EndModel

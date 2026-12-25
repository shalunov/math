import IUEndModel1873ActualLabelledCountableProductAndFSClassification
import IUEndModel1873ActualJOneOrderedRefinement
import ChangingHost

open Set Function MeasureTheory Ordinal
open scoped Classical

namespace InvariantsUniversality.EndModel
open Chapter4.Interval HomogeneousHost GregoryFragment GregoryPairs
universe u v w x y r s

/-- A fixed system with no restrictions on the observed classes is
permitted for the original rules, using only their own reflexive
point witnesses. It lets the pinning test ask solely for ordered
homogeneity, leaving all four answer families empty. -/
def original1873_universalKernel (X : Type x) : Setoid X :=
  ⟨fun _ _ => True,⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩⟩

theorem original1873_universalKernel_rules
    {X : Type x} [MeasurableSpace X]
    {J : Type v} {I : Type w} {Y : I → Type y}
    [∀ i, MeasurableSpace (Y i)] [∀ i, Nonempty (Y i)]
    (S T : I → Set J) (Q : ∀ i, Chapter1.Relation (Y i)) (hQ : ∀ i z, Q i z z) :
    Chapter1.satisfiesKernelRules S T Q (fun _ : J => (original1873_universalKernel X).r) := by
  intro i x
  let q := Classical.choice (inferInstance : Nonempty (Y i))
  exact ⟨fun _ => q,measurable_const,fun _ _ => ⟨fun _ => hQ i q,fun _ _ _ => trivial⟩⟩

/-- Necessity of ordinary pinning for the exact canonical host.
Only the reduction E ≤_B J_a is used in this direction. The raw
ordered F-copies supplied by the statement are enlarged by the
existing invariant analytic hull proof before applying the one
original Borel-coloring obstruction. -/
theorem original1873_canonical_host_ordered_copies_force_pinning
    (L : LadderSystem.{u}) (a : Ordinal.{u})
    {X : Type x} [MeasurableSpace X] [StandardBorelSpace X]
    {Y : Type y} [MeasurableSpace Y] [StandardBorelSpace Y]
    (E : Setoid X) (F : Setoid Y)
    (down : Chapter1.Reduces E.r (FS L a).rel)
    (mF : MeasurableSet {p : Y × Y | F.r p.1 p.2})
    (all : ∀ {I : Type r} [Countable I] {W : I → Type s}
      [∀ i, MeasurableSpace (W i)] [∀ i, StandardBorelSpace (W i)]
      (read : ∀ i, PairApart E → W i) (mRead : ∀ i, Measurable (read i)),
      (∀ i (p q : PairApart E), E.r p.val.1 q.val.1 → E.r p.val.2 q.val.2 →
        read i p = read i q) →
      ∃ g : Y → X, Measurable g ∧
        ∃ red : ∀ a b, F.r a b ↔ E.r (g a) (g b),
          ∀ i (p q : PairApart F), read i (hostPairMap E F g red p) =
            read i (hostPairMap E F g red q)) :
    PrintedFirstJumpLiteralPosetPinned F := by
  obtain ⟨p,mp,pRel⟩ := down
  have mE : MeasurableSet {p : X × X | E.r p.1 p.2} := by
    have hb := (fsBorel L a).preimage ((mp.comp measurable_fst).prodMk (mp.comp measurable_snd))
    have he : {p : X × X | E.r p.1 p.2} =
        (fun t : X × X => (p t.1,p t.2)) ⁻¹' {q | (FS L a).rel q.1 q.2} := by
      ext t
      exact pRel t.1 t.2
    exact he.symm ▸ hb
  have cls : Scott.Classifiable E :=
    original1873_pull_classifier p mp pRel (original1873_actual_FS_classifiable L a)
  have arr : OrderedHostArrow.{x,y,r,s} E F := by
    intro I _ W _ _ read mr inv
    obtain ⟨g,mg,red,flat⟩ := all read mr inv
    exact host_extend_ordered_copy E F mE g mg red read mr inv flat
  exact printedFirstJumpBareGroundPinned_iff_literalPoset.mp
    (host_arrow_necessity E F mE mF (ar_host_coloring E mE cls)
      (orderedHostArrow_to_arrow E F arr))

#print axioms original1873_universalKernel_rules
#print axioms original1873_canonical_host_ordered_copies_force_pinning

end InvariantsUniversality.EndModel

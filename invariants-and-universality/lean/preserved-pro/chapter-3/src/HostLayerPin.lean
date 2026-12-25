import HostLayerColor

universe i x u v
namespace InvariantsUniversality.HomogeneousHost
open Set Function MeasureTheory
open InvariantsUniversality.GregoryFragment InvariantsUniversality.GregoryPairs
open scoped Classical
noncomputable section

variable {I : Type i} {X : Type x} [MeasurableSpace X]

section CommonFiber
variable {B : Type u} [CompleteBooleanAlgebra B]

/-- Simultaneously realise the individual ground decisions. Intersect the
actual forced sets, so that every two points in the resulting set agree
on every indicated layer, including at limit stages. -/
theorem hostLayer_common_fiber [Countable I] (R : I → X → X → Prop)
    (trans : ∀ j x y z, R j x y → R j y z → R j x z)
    (C : HostBorelCoding X) (V : ℕ → ℕ → B) {H : Set X}
    (inH : ForcesBorel V (C.code '' H)) (J : Set I)
    (pinned : ∀ j ∈ J, ∃ p : X, ForcesBorel V {z | hostLayerAgreement R j p (C.back z)}) :
    ∃ K : Set ValueList, ForcesBorel V K ∧ (∀ z ∈ K, C.back z ∈ H) ∧
      ∀ z ∈ K, ∀ w ∈ K, ∀ j ∈ J, hostLayerAgreement R j (C.back z) (C.back w) := by
  choose p hp using (fun j : J => pinned j.val j.property)
  let A (j : J) : Set ValueList := {z | hostLayerAgreement R j.val (p j) (C.back z)}
  refine ⟨_, inH.inter (ForcesBorel.iInter A hp), fun _ hz => C.back_image_mem hz.1, ?_⟩
  intro z hz w hw j hj
  have left : hostLayerAgreement R j (p ⟨j,hj⟩) (C.back z) := mem_iInter.mp hz.2 ⟨j,hj⟩
  have right : hostLayerAgreement R j (p ⟨j,hj⟩) (C.back w) := mem_iInter.mp hw.2 ⟨j,hj⟩
  exact ⟨trans j _ _ _ left.2 right.1, trans j _ _ _ right.2 left.1⟩

end CommonFiber

section Pinning
variable [LinearOrder I] [WellFoundedLT I] [Countable I]
variable (E : Setoid X) (R : I → X → X → Prop)
  (mR : ∀ j, MeasurableSet {p : X × X | R j p.1 p.2})
  (trans : ∀ j x y z, R j x y → R j y z → R j x z)
  (classifies : ∀ x y, E.r x y ↔ ∀ j, R j x y ∧ R j y x)
  (read : ∀ j p, ∃ G : X → ValueList, Measurable G ∧
    ∀ x y, (∀ k, k < j → R k p x ∧ R k x p) →
      (∀ k, k < j → R k p y ∧ R k y p) →
      (R j x y ↔ range (G x) ⊆ range (G y)))

include mR trans classifies read

/-- A coherent name on a homogeneous set has a ground representative.
At each stage the roster is read using one ground point of the previously
forced common fiber. No uniform Borel choice of this point is required. -/
theorem hostFirstComparable_pinned {H : Set X}
    (hom : HomogeneousOn E.r (hostFirstComparable R) H)
    (C : HostBorelCoding X) {B : Type u} {Q : Type v}
    [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra Q] [Nontrivial B]
    (P : IndependentBooleanProduct B B Q) : HostBooleanPinnedOn C P E.r H := by
  intro V inH coherent
  have pinned (j : I) : ∃ p : X, ForcesBorel V {z | hostLayerAgreement R j p (C.back z)} := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      obtain ⟨K, forced, inside, lo⟩ := hostLayer_common_fiber R trans C V inH (Iio j) ih
      obtain ⟨t, ht⟩ := forced.pointExists
      obtain ⟨G, mG, hG⟩ := read j (C.back t)
      obtain ⟨F, hF⟩ := exists_BorelReadBank (mG.comp C.backBorel)
      have incl (z : ValueList) (hz : z ∈ K) (w : ValueList) (hw : w ∈ K) :
          R j (C.back z) (C.back w) ↔ range (F.read z) ⊆ range (F.read w) := by
        rw [hF]
        exact hG _ _ (lo t ht z hz) (lo t ht w hw)
      have pair : ForcesBorel (pairedName P V V)
          {z | range (F.read (evenRead z)) = range (F.read (oddRead z))} := by
        have m := measurable_rawRangeSetoid.preimage
          ((F.measurable_read.comp measurable_evenRead).prodMk
            (F.measurable_read.comp measurable_oddRead))
        apply ((coherent.inter (forcesBorel_left_on_pair P V forced)).inter
          (forcesBorel_right_on_pair P V forced)).monotone m
        intro z hz
        obtain ⟨h₁, h₂⟩ := (classifies _ _).mp hz.1.1 j
        exact Set.Subset.antisymm ((incl _ hz.1.2 _ hz.2).mp h₁) ((incl _ hz.2 _ hz.1.2).mp h₂)
      have color := hostFirstComparable_rosters E R classifies hom j K C.back F inside lo incl
      obtain ⟨w, hw, pin⟩ := force_roster_pin_either_color P V F K forced pair color
      refine ⟨C.back w, (forced.inter pin).monotone
        ((hostLayerAgreement_borel R mR j).preimage (measurable_const.prodMk C.backBorel)) ?_⟩
      intro z hz
      have eq : range (F.read z) = range (F.read w) := hz.2
      exact ⟨(incl w hw z hz.1).mpr eq.ge, (incl z hz.1 w hw).mpr eq.le⟩
  obtain ⟨K, forced, inside, all⟩ := hostLayer_common_fiber R trans C V inH univ (fun j _ => pinned j)
  obtain ⟨w, hw⟩ := forced.pointExists
  have mE := hostLayerClassification_borel R mR E classifies
  exact ⟨C.back w, inside _ hw, forced.monotone (mE.preimage (C.backBorel.prodMk measurable_const))
    (fun z hz => (classifies _ _).mpr fun j => all z hz w hw j (mem_univ j))⟩

/-- The same symmetric Borel invariant coloring works for every homogeneous
Borel restriction and every independent Boolean product. -/
theorem host_layer_pin :
    ∃ col : X → X → Prop, MeasurableSet {p : X × X | col p.1 p.2} ∧
      (∀ p q, col p q ↔ col q p) ∧
      (∀ p p' q q', E.r p p' → E.r q q' → (col p q ↔ col p' q')) ∧
      ∀ H : Set X, MeasurableSet H → HomogeneousOn E.r col H →
        ∀ (C : HostBorelCoding X) (B : Type u) (Q : Type v)
          [CompleteBooleanAlgebra B] [CompleteBooleanAlgebra Q] [Nontrivial B]
          (P : IndependentBooleanProduct B B Q), HostBooleanPinnedOn C P E.r H :=
  ⟨hostFirstComparable R, hostFirstComparable_borel R mR, hostFirstComparable_symm R,
    hostFirstComparable_invariant E R trans classifies, fun _ _ hom C _ _ _ _ _ P =>
      hostFirstComparable_pinned E R mR trans classifies read hom C P⟩

end Pinning
end
end InvariantsUniversality.HomogeneousHost

#print axioms InvariantsUniversality.HomogeneousHost.host_layer_pin

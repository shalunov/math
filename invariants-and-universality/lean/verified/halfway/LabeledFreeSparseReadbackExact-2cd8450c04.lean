module
public import LabeledFreeReadbackExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical DirectSum BigOperators Coordinates LevelDivision.Code
open Function Set MeasureTheory
open Coordinates LevelDivision LevelDivision.Code IU.Root.Ch17.JointGroups
noncomputable section

theorem gluedRead_vanishes_unlabeled {A X : Type*} [AddCommGroup A]
    (hA : TorsionFreeByPositive A) (b : PrimeLiftFamily A X)
    {m : ℕ} (hm : 0 < m) (x : A) (a : X)
    (ha : ∀ p, a ∉ Set.range (b.label p)) : gluedRead hA b m hm x a = 0 := by
  let w := gluedRead hA b m hm x
  have eh : (Finsupp.single a (w a) : Residues X m) = 0 := by
    apply primeResidues_ext hm
    intro p
    let e := primeFactorPow_dvd m hm p
    have h0 : reduceResidues X e w a = 0 := by
      rw [gluedRead_spec]
      exact Finsupp.mapDomain_of_notMem_range _ _ (ha (modPrimeIndex m p))
    rw [reduceResidues_apply] at h0
    unfold reduceResidues
    rw [map_zero,Finsupp.mapRange.addMonoidHom_apply,Finsupp.mapRange_single]
    change Finsupp.single a (ZMod.castHom e _ (w a)) = 0
    rw [h0,Finsupp.single_zero]
  exact (Finsupp.single_eq_zero.mp eh : w a = 0)

theorem labeled_free_truncation_has_lift {A X : Type*} [AddCommGroup A]
    (hA : TorsionFreeByPositive A) (b : PrimeLiftFamily A X)
    (e : (Σ p, b.index p) ↪ X) (he : ∀ p i, b.label p i = e ⟨p,i⟩)
    (m : ℕ) (hm : 0 < m) (x : A) :
    ∃ z : ((Σ p, b.index p) →₀ ℤ),
      Finsupp.mapDomain e z = freeTruncation m hm (homToR hA b x) ∧
      quotientMod A m (assemble (fun i : Σ p, b.index p => b.lift i.1 i.2) z) =
        quotientMod A m x := by
  let w := freeTruncation m hm (homToR hA b x)
  obtain ⟨z,hz⟩ := (Finsupp.mem_range_mapDomain_iff (e : (Σ p, b.index p) → X) e.injective w).mpr (by
    intro a ha
    have h0 : gluedRead hA b m hm x a = 0 := gluedRead_vanishes_unlabeled hA b hm x a
      (fun p ⟨i,hi⟩ => ha ⟨⟨p,i⟩,(he p i).symm.trans hi⟩)
    change ((reduce X m hm (homToR hA b x) a).val : ℤ) = 0
    rw [homToR_modulo,h0,ZMod.val_zero,Int.natCast_zero])
  let L (i : Σ p, b.index p) := b.lift i.1 i.2
  let read := Function.extend e L (fun _ => 0)
  have hr (i : Σ p, b.index p) : read (e i) = L i :=
    e.injective.extend_apply _ _ i
  have hb (p : PrimeNat) (i : b.index p) : read (b.label p i) = b.lift p i := by
    rw [he p i,hr]
  refine ⟨z,hz,?_⟩
  have hl := labeled_free_clipped_joint_rep hA b read hb m hm x
  change quotientMod A m (assemble read w) = _ at hl
  rw [← hz,assemble_mapDomain_relabel] at hl
  have hL : read ∘ e = L := funext hr
  rw [hL] at hl
  exact hl

end
end InvariantsUniversality.BorelTensors
#print axioms InvariantsUniversality.BorelTensors.labeled_free_truncation_has_lift

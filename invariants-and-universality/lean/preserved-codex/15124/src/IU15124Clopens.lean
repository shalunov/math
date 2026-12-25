import IUPrinted15121ActualAtomlessPowerSameBoundCofinalityAndCompleteTheory
import IUPrinted15121ActualNativeNonemptyCompanionExistsAndModelComplete

/-! §15.12.4. Embed each nonempty finite power by a clopen partition
of the Stone space into exactly the required number of nonempty parts. -/

namespace InvariantsUniversality.ResidualDetector.AtomicTest

open TopologicalSpace
universe u v

theorem finite_power_embedding {σ : Signature.{v}} {A B : Type u}
    [AlgebraOf σ A] [BooleanAlgebra B] [Nontrivial B]
    (hB : ∀ b : B, ¬ IsAtom b) (n : ℕ) (hn : 0 < n) :
    Nonempty (σ.actualFirstOrderLanguage.Embedding
      (ULift.{u} (Fin n) → A) (BooleanPower B A)) := by
  classical
  let E : B ≃o Clopens (StonePoint B) := StonePoint.canonicalClopenOrderIso
  have hat (c : Clopens (StonePoint B)) : ¬ IsAtom c :=
    fun hc => hB (E.symm c) ((E.symm.isAtom_iff c).2 hc)
  have htop : (⊤ : Clopens (StonePoint B)) ≠ ⊥ := by
    intro h
    have h' := congrArg E.symm h
    rw [map_top, map_bot] at h'
    exact top_ne_bot h'
  let s : Finset (ULift.{u} (Fin n)) := Finset.univ
  have hs : s.Nonempty := ⟨⟨⟨0,hn⟩⟩,Finset.mem_univ _⟩
  obtain ⟨p,hp,_,_,code,hcode⟩ :=
    actualAtomlessClopen_partition_and_code hat ⊤ htop s hs
  let lift : ContinuousMap (StonePoint B)
      {q : StonePoint B // q ∈ (⊤ : Clopens (StonePoint B))} :=
    ⟨fun q => ⟨q,Set.mem_univ q⟩,continuous_id.subtype_mk _⟩
  let label : LocallyConstant (StonePoint B) (ULift.{u} (Fin n)) :=
    (code.comap lift).map Subtype.val
  have onto : Function.Surjective label := by
    intro i
    have hi : i ∈ s := Finset.mem_univ _
    have hne : (p i : Set (StonePoint B)).Nonempty := by
      apply Set.nonempty_iff_ne_empty.mpr
      exact fun h => hp i hi (Clopens.ext h)
    obtain ⟨q,hq⟩ := hne
    exact ⟨q,congrArg Subtype.val ((hcode (lift q) ⟨i,hi⟩).mpr hq)⟩
  let f : Hom σ (ULift.{u} (Fin n) → A) (BooleanPower B A) :=
    ⟨fun a => label.map a, fun _ _ => LocallyConstant.ext (fun _ => rfl)⟩
  refine ⟨actualOrdinaryEmbedding f ?_⟩
  intro a b hab
  funext i
  obtain ⟨q,rfl⟩ := onto i
  exact congrArg (fun g : BooleanPower B A => g q) hab

#print axioms finite_power_embedding
end InvariantsUniversality.ResidualDetector.AtomicTest

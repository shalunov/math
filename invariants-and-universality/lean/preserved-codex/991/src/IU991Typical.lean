import HostScott
import SharpRepairPhysicalAccount
import Batteries.Tactic.OpenPrivate

/-! Theorem 9.9.1, Source/InvariantChoice.tex 2467–2487.
Apply the typical comparison of Source/Canonical-Equivalences.tex 462–475
to the product law. Only the Borel core of the failures is ranked. -/

namespace InvariantsUniversality.StructuralCollision
open Set MeasureTheory HomogeneousHost HomogeneousHost.Scott
open private rank_obstruction from HostScott

/-- Isomorphism of two Borel readings is a projection over permutations,
so its truth set belongs to the completion of every finite law. -/
theorem iso_null {Z : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    (ν : Measure Z) [IsFiniteMeasure ν] {A B : Z → Diagram}
    (ha : Measurable A) (hb : Measurable B) :
    NullMeasurableSet {z | Isomorphic (A z) (B z)} ν := by
  let := upgradeStandardBorel Z
  let W : Set (Z × (ℕ → ℕ)) := {p |
    (∀ i j, p.2 i ≠ p.2 j ∨ i = j) ∧
    (∀ j, ∃ i, p.2 i = j) ∧
    (∀ t u : Word, t.map p.2 ≠ u ∨ A p.1 t = B p.1 u)}
  have mp (i : ℕ) : Measurable (fun p : Z × (ℕ → ℕ) => p.2 i) :=
    (measurable_pi_apply i).comp measurable_snd
  have mw (t u : Word) : MeasurableSet {p : Z × (ℕ → ℕ) | t.map p.2 = u} := by
    induction t generalizing u with
    | nil => exact MeasurableSet.const ([] = u)
    | cons i t ih =>
      cases u with
      | nil => simp
      | cons j u =>
        simp only [List.map_cons, List.cons.injEq]
        exact ((mp i) (measurableSet_singleton j)).inter (ih u)
  have hW : MeasurableSet W := by
    refine MeasurableSet.inter (allB fun i => allB fun j => ?_) (MeasurableSet.inter
      (allB fun j => exB fun i => ?_) (allB fun t => allB fun u => ?_))
    · exact (measurableSet_eq_fun (mp i) (mp j)).compl.union (MeasurableSet.const (i = j))
    · exact (mp i) (measurableSet_singleton j)
    · exact (mw t u).compl.union (measurableSet_eq_fun
        ((measurable_pi_apply t).comp (ha.comp measurable_fst))
        ((measurable_pi_apply u).comp (hb.comp measurable_fst)))
  have he : {z | Isomorphic (A z) (B z)} = Prod.fst '' W := by
    ext z
    constructor
    · rintro ⟨e,h⟩
      refine ⟨(z,e), ⟨fun i j => or_iff_not_imp_left.mpr ?_, e.surjective, ?_⟩, rfl⟩
      · exact fun hij => e.injective (not_not.mp hij)
      · intro t u
        by_cases hu : t.map e = u
        · exact Or.inr (hu ▸ h t)
        · exact Or.inl hu
    · rintro ⟨⟨z,f⟩,⟨hi,hs,hm⟩,rfl⟩
      have hf : Function.Injective f := fun i j h => (hi i j).resolve_left (not_not.mpr h)
      exact ⟨Equiv.ofBijective f ⟨hf,hs⟩, fun t => (hm t (t.map f)).resolve_left (not_not.mpr rfl)⟩
  rw [he]
  exact Transport.SharpRepair.analytic_nullMeasurableSet ν (hW.analyticSet_image measurable_fst)

/-- A countable depth suffices at almost every independent pair. -/
theorem typical (η : Measure Diagram) [IsFiniteMeasure η] :
    ∃ κ : Set Ordinal.{0}, ∃ _ : Countable κ, ∃ _ : WellFoundedLT (WithTop κ),
      ∀ᵐ p ∂η.prod η, Approx (⊤ : WithTop κ) p.1 [] p.2 [] → Isomorphic p.1 p.2 := by
  obtain ⟨Y,hsub,hY,he⟩ :=
    (iso_null (η.prod η) measurable_fst measurable_snd).compl.exists_measurable_subset_ae_eq
  let : StandardBorelSpace Y := hY.standardBorel
  let R (p : Y) := Step p.val.1 p.val.2
  have mr (a b : Node) : MeasurableSet {p : Y | R p a b} :=
    step_borel (measurable_fst.comp measurable_subtype_coe)
      (measurable_snd.comp measurable_subtype_coe) a b
  have wf (p : Y) : WellFounded (R p) := step_wf (hsub p.property)
  obtain ⟨κ,hκ,rank⟩ := countable_uniform_rank R mr wf List.length
    (by rintro p a b ⟨i,j,rfl,_⟩; rfl)
  let : Countable κ := hκ.to_subtype
  refine ⟨κ, inferInstance, inferInstance, ?_⟩
  filter_upwards [he.mem_iff] with p hp
  intro h
  by_contra hn
  obtain ⟨r,hr⟩ := rank ⟨p,hp.mpr hn⟩
  exact rank_obstruction (M := p.1) (N := p.2) (fun a => (r a : WithTop κ))
    (fun a b s => WithTop.coe_lt_coe.mpr (hr a b s)) ⊤ [] (WithTop.coe_lt_top _)
    (by simp [Fair]) h

#print axioms iso_null
#print axioms typical
end InvariantsUniversality.StructuralCollision

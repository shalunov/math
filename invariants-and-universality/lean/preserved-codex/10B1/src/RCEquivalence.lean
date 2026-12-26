import RCGenerated
import RCCone
import RCMass
open Set Function Filter MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.GregoryFragment (ValueList EnumerationTest)
open InvariantsUniversality.HomogeneousHost
open EastonGround
noncomputable section
namespace InvariantsUniversality.RandomCollapse10B1
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsAndUniversality.MeasureGeometry

def Inv (A : Set Cantor) : Prop := ∀ a b, actualTapeDegreeSame a b → (a ∈ A ↔ b ∈ A)

def misses (f : Cantor → Cantor) (ρ : Measure Cantor) : Prop :=
  ∀ A : Set Cantor, MeasurableSet A → Inv A → ρ A = 0 →
    ∃ r : Cantor, ∀ s, physicalTapeReducesTo r s → f s ∉ A

def reps (z : TapeName) (ρ : Measure Cantor) : RO :=
  ⨆ w : TapeName, degreeSameBoolean z w ⊓ randomBoolean ρ w

def sat (A : Set Cantor) : Set Cantor := {r | ∃ t ∈ A, actualTapeDegreeSame r t}

theorem sat_inv (A : Set Cantor) : Inv (sat A) := by
  have e := actualTapeDegreeSame_equivalence
  intro a b h
  exact ⟨by rintro ⟨t,m,g⟩; exact ⟨t,m,e.trans (e.symm h) g⟩,
    by rintro ⟨t,m,g⟩; exact ⟨t,m,e.trans h g⟩⟩

theorem sat_eq {φ : ℕ → Branch} (h : Cover φ) (A : Set Cantor) :
    sat A = ⋃ n, (φ n).e ⁻¹' A ∩ (φ n).e.source := by
  ext a
  rw [mem_iUnion]
  constructor
  · rintro ⟨t,ht,g⟩
    obtain ⟨n,hn,rfl⟩ := (h.exactGraph a t).mp g
    exact ⟨n,ht,hn⟩
  · rintro ⟨n,ht,hn⟩
    exact ⟨_,ht,(h.exactGraph _ _).mpr ⟨n,hn,rfl⟩⟩

theorem sat_meas {φ : ℕ → Branch} (h : Cover φ) {A : Set Cantor} (m : MeasurableSet A) :
    MeasurableSet (sat A) := by
  rw [sat_eq h]
  exact .iUnion fun i => (m.preimage (φ i).fwd).inter (φ i).dom

theorem sat_null (ρ : Measure Cantor) [IsProbabilityMeasure ρ] {φ : ℕ → Branch}
    (h : Cover φ) {A : Set Cantor} (m : MeasurableSet A) : ρ (sat A) = 0 ↔ xi ρ φ A = 0 := by
  rw [sat_eq h,measure_iUnion_null_iff,xi_null]
  exact forall_congr' fun i => by rw [branch_mass ρ (φ i) m]

theorem misses_random {f : Cantor → Cantor} (mf : Measurable f)
    (ρ : Measure Cantor) [IsProbabilityMeasure ρ] {φ : ℕ → Branch} (h : Cover φ)
    (i : misses f ρ) : randomBoolean (xi ρ φ) (y f) = ⊤ := by
  refine (random_iff _ _).mpr fun A m hz => ?_
  have H := i _ (sat_meas h m) (sat_inv A) ((sat_null ρ h m).mpr hz)
  obtain ⟨r,hr⟩ := H
  have E := cone_transfer (m.preimage mf).compl ⟨r,fun t ht ha =>
    hr t ht ⟨f t,ha,actualTapeDegreeSame_equivalence.refl _⟩⟩
  rwa [ev_compl x (m.preimage mf),compl_eq_top,ev_map x mf m] at E

theorem branch_witness (z : TapeName) (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    {φ : ℕ → Branch} (h : Cover φ) (hr : randomBoolean (xi ρ φ) z = ⊤) (n : ℕ) :
    ev z (region ρ φ n) ≤ degreeSameBoolean z (applyName (φ n).e.symm z) ⊓
      randomBoolean ρ (applyName (φ n).e.symm z) := by
  have mr := region_meas ρ φ n
  let b := φ n
  refine le_inf ?_ ?_
  · have eq := ev_map_pair z measurable_id b.inv actualTapeDegreeSame_borel
    rw [apply_id] at eq
    unfold degreeSameBoolean
    rw [← eq]
    refine ev_mono z mr (actualTapeDegreeSame_borel.preimage
      (measurable_id.prodMk b.inv)) ?_
    intro t ht
    exact actualTapeDegreeSame_equivalence.symm ((h.exactGraph (b.e.symm t) t).mpr
      ⟨n,b.e.map_target ht.2,b.e.right_inv ht.2⟩)
  · unfold randomBoolean
    refine le_iInf fun A => ?_
    obtain ⟨A,m,hA⟩ := A
    change ev z (region ρ φ n) ≤ (ev (applyName b.e.symm z) A)ᶜ
    rw [← ev_map z b.inv m,le_compl_iff_disjoint_right,disjoint_iff,
        ← ev_inter _ mr (m.preimage b.inv)]
    exact (random_iff _ _).mp hr _ (mr.inter (m.preimage b.inv))
      ((region_null ρ φ h.identity n _).mp (branch_inv_null ρ b m hA))

theorem random_reps (z : TapeName) (ρ : Measure Cantor) [IsProbabilityMeasure ρ]
    {φ : ℕ → Branch} (h : Cover φ) (hr : randomBoolean (xi ρ φ) z = ⊤) : reps z ρ = ⊤ := by
  have m := MeasurableSet.iUnion (region_meas ρ φ)
  have e := ev_ae z _ hr m (ae_iff.mpr (region_full ρ φ h.identity))
  rw [ev_iUnion _ (region_meas ρ φ)] at e
  apply top_unique
  refine e.ge.trans (iSup_le fun n => ?_)
  exact (branch_witness z ρ h hr n).trans (le_iSup
    (fun w => degreeSameBoolean z w ⊓ randomBoolean ρ w) (applyName (φ n).e.symm z))

theorem reps_misses {f : Cantor → Cantor} (mf : Measurable f)
    (hom : ∀ a b, actualTapeDegreeSame a b → actualTapeDegreeSame (f a) (f b))
    (ρ : Measure Cantor) (hr : reps (y f) ρ = ⊤) : misses f ρ := by
  intro A m inv hz
  rcases borel_cone_dichotomy_1073 (f ⁻¹' A) (m.preimage mf)
    (fun a b h => inv _ _ (hom a b h)) with h|h
  · have e : ev (y f) A = ⊤ := (ev_map x mf m).symm.trans (cone_transfer (m.preimage mf) h)
    have bot : reps (y f) ρ ≤ ⊥ := by
      refine iSup_le fun w => ?_
      have le := ev_pair_imp (y f) w m m actualTapeDegreeSame_borel
        (fun a b g => (inv a b g).mp)
      rw [e,inf_top_eq] at le
      have lc : randomBoolean ρ w ≤ (ev w A)ᶜ :=
        iInf_le (fun D : {D : Set Cantor // MeasurableSet D ∧ ρ D = 0} =>
          (ev w D.val)ᶜ) ⟨A,m,hz⟩
      exact (inf_le_inf le lc).trans inf_compl_eq_bot.le
    exact (ro_ne (hr.symm.trans (le_bot_iff.mp bot))).elim
  · exact h

theorem equivalences {f : Cantor → Cantor} (mf : Measurable f)
    (hom : ∀ a b, actualTapeDegreeSame a b → actualTapeDegreeSame (f a) (f b))
    (ρ : Measure Cantor) [IsProbabilityMeasure ρ] {φ : ℕ → Branch} (h : Cover φ) :
    (misses f ρ ↔ randomBoolean (xi ρ φ) (y f) = ⊤) ∧
    (randomBoolean (xi ρ φ) (y f) = ⊤ ↔ reps (y f) ρ = ⊤) := by
  have a := misses_random mf ρ h
  have b := random_reps (y f) ρ h
  have c := reps_misses mf hom ρ
  exact ⟨⟨a,c ∘ b⟩,⟨b,a ∘ c⟩⟩
end InvariantsUniversality.RandomCollapse10B1

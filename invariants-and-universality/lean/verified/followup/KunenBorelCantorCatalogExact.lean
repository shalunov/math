module
public import KunenBorelRankEvalExact
public import Mathlib.MeasureTheory.MeasurableSpace.Prod
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

@[expose] public section
universe u
namespace InvariantsUniversality.KunenBorel
open scoped Classical Ordinal
open InvariantsUniversality.LevelDivision.Code
noncomputable section

abbrev Cantor := ℕ → Bool

def cantorRow (c : Cantor) (n : ℕ) : Cantor := fun i => c (Nat.pair n i)

def cantorJoin (c : ℕ → Cantor) : Cantor := fun i => c (Nat.unpair i).1 (Nat.unpair i).2

@[simp] theorem cantorRow_join (c : ℕ → Cantor) (n : ℕ) :
    cantorRow (cantorJoin c) n = c n := by
  funext i
  simp [cantorRow,cantorJoin,Nat.unpair_pair]

theorem cantorRow_measurable (n : ℕ) : Measurable (fun c => cantorRow c n) :=
  Measurable.of_eval (fun i => measurable_pi_apply (Nat.pair n i))

theorem cantor_cardinal : Cardinal.mk Cantor = Cardinal.continuum := by
  rw [Cardinal.mk_arrow,Cardinal.mk_nat,Cardinal.mk_bool,Cardinal.lift_id,Cardinal.lift_aleph0,Cardinal.continuum]

theorem cantor_uncountable : ¬Countable Cantor := by
  intro h
  have e := (Cardinal.mk_le_aleph0_iff.mpr h)
  rw [cantor_cardinal] at e
  exact (not_le_of_gt Cardinal.aleph0_lt_continuum) e

abbrev BitIndex := (ℕ × Bool) ⊕ (ℕ × Bool)
def bitSet : BitIndex → Set (Cantor × Cantor)
  | .inl (i,b) => {q | q.1 i = b}
  | .inr (i,b) => {q | q.2 i = b}

def bitSource (n : ℕ) : BitIndex := (Encodable.decode (α:=BitIndex) n).getD (.inl (0,false))

theorem bitSource_surj : Function.Surjective bitSource := by
  intro c
  exact ⟨Encodable.encode c, by simp [bitSource]⟩

def bitGenerator (n : ℕ) : Set (Cantor × Cantor) := bitSet (bitSource n)

theorem bitSet_measurable (k : BitIndex) : MeasurableSet (bitSet k) := by
  rcases k with ⟨i,b⟩|⟨i,b⟩
  · change MeasurableSet ((fun q : Cantor × Cantor => q.1 i) ⁻¹' {b})
    exact ((measurable_pi_apply i).comp measurable_fst) (measurableSet_singleton b)
  · change MeasurableSet ((fun q : Cantor × Cantor => q.2 i) ⁻¹' {b})
    exact ((measurable_pi_apply i).comp measurable_snd) (measurableSet_singleton b)

theorem bitGenerator_generates :
    MeasurableSpace.generateFrom (Set.range bitGenerator) = inferInstanceAs (MeasurableSpace (Cantor×Cantor)) := by
  let M := MeasurableSpace.generateFrom (Set.range bitGenerator)
  apply le_antisymm
  · apply MeasurableSpace.generateFrom_le
    rintro _ ⟨n,rfl⟩
    exact bitSet_measurable _
  · have hm (b : BitIndex) : @MeasurableSet _ M (bitSet b) := by
      obtain ⟨n,h⟩ := bitSource_surj b
      exact MeasurableSpace.measurableSet_generateFrom ⟨n,congrArg bitSet h⟩
    have hf : @Measurable (Cantor×Cantor) Cantor M _ Prod.fst := by
      apply Measurable.of_eval
      intro i
      apply measurable_to_countable'
      intro b
      exact hm (.inl (i,b))
    have hg : @Measurable (Cantor×Cantor) Cantor M _ Prod.snd := by
      apply Measurable.of_eval
      intro i
      apply measurable_to_countable'
      intro b
      exact hm (.inr (i,b))
    intro s hs
    exact (hf.prodMk hg) hs

def codePairEquiv : (Code×Cantor) ≃ᵐ Cantor :=
  PolishSpace.measurableEquivNatBoolOfNotCountable (fun _h => cantor_uncountable
    ((show Function.Injective (fun c : Cantor => ((fun _ : ℕ => 0), c)) from
      fun _ _ e => congrArg Prod.snd e).countable))

def catalog (a : Set.Iio (Ordinal.omega 1)) : Set (Cantor × Cantor) :=
  {q | ((codePairEquiv.symm q.1).2, q.2) ∈ rankDecode bitGenerator a (codePairEquiv.symm q.1).1}

theorem catalog_measurable (a : Set.Iio (Ordinal.omega 1)) : MeasurableSet (catalog a) := by
  let p (q : Cantor × Cantor) := codePairEquiv.symm q.1
  have hp : Measurable p := codePairEquiv.symm.measurable.comp measurable_fst
  let F (q : Cantor × Cantor) : Code × (Cantor×Cantor) := ((p q).1,(p q).2,q.2)
  have hf : Measurable F := hp.fst.prodMk (hp.snd.prodMk measurable_snd)
  exact hf (rankDecode_eval bitGenerator (fun n => bitSet_measurable _) a)

theorem catalog_covers (R : Set (Cantor × Cantor)) (hR : MeasurableSet R) :
    ∃ (a : Set.Iio (Ordinal.omega 1)) (u : Cantor → Cantor),
      ∀ x y, (u x,y) ∈ catalog a ↔ (x,y) ∈ R := by
  have hG : @MeasurableSet _ (MeasurableSpace.generateFrom (Set.range bitGenerator)) R :=
    bitGenerator_generates.symm ▸ hR
  obtain ⟨a,c,_h⟩ := rankDecode_covers bitGenerator R hG
  refine ⟨a,fun x => codePairEquiv (c,x),fun x y => ?_⟩
  simp only [catalog,Set.mem_ofPred_eq,MeasurableEquiv.symm_apply_apply,_h]

end
end InvariantsUniversality.KunenBorel
#print axioms InvariantsUniversality.KunenBorel.catalog_covers
#print axioms InvariantsUniversality.KunenBorel.catalog_measurable

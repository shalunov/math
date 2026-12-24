module
public import PositiveTorsionModulusExact
public import PackedCyclicBorelEvalExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators DirectSum LevelDivision.Code
open Function MeasureTheory Set
open Coordinates LevelDivision LevelDivision.Code IU.Root.Ch17.JointGroups
noncomputable section

structure CyclicAxisRecords {L : Type*} (o : L → ℕ) (B : Type*) [AddCommGroup B]
    [MeasurableSpace B] [MeasurableSpace L] where
  order : B → ℕ
  pos_order : ∀ x, 0 < order x
  meas_order : Measurable order
  record : ℕ → B → Raw L ℤ
  meas_record : ∀ m, Measurable (record m)
  refines : ∀ m n x, 0 < m → 0 < n → order x ∣ m → m ∣ n →
    ∃ d : CyclicSum o, cyclicPack o (pack (record m x)) -
      cyclicPack o (pack (record n x)) = m • d
  add_mod : ∀ m x y, 0 < m → order x ∣ m → order y ∣ m → order (x+y) ∣ m →
    ∃ d : CyclicSum o, cyclicPack o (pack (record m (x+y))) -
      (cyclicPack o (pack (record m x)) + cyclicPack o (pack (record m y))) = m • d

def CyclicAxisRecords.trunc {L : Type*} {o : L → ℕ} {B : Type*} [AddCommGroup B]
    [MeasurableSpace B] [MeasurableSpace L] (R : CyclicAxisRecords o B) (m : ℕ) (x : B) :
    CyclicSum o := cyclicPack o (pack (R.record m x))

def CyclicAxisRecords.TorsionWitness {L : Type*} {o : L → ℕ} {B : Type*} [AddCommGroup B]
    [MeasurableSpace B] [MeasurableSpace L] (R : CyclicAxisRecords o B) : Prop :=
  ∀ m x, 0 < m → R.order x ∣ m → R.order x • R.trunc m x = 0

theorem exact_modular_cyclic_receiver {r : ℕ} {L : Fin r → Type} {B : Fin r → Type}
    {o : ∀ i, L i → ℕ} [∀ i, AddCommGroup (B i)] [∀ i, MeasurableSpace (B i)]
    [∀ i, MeasurableSpace (L i)] {D : Type} [AddCommGroup D] [MeasurableSpace D]
    {s t : Fin r} (hst : s≠t) (R : ∀ i, CyclicAxisRecords (o i) (B i))
    (hs : (R s).TorsionWitness) (ht : (R t).TorsionWitness)
    (f : MultilinearMap ℤ (MultiCyclicAxes o) D)
    (hf : Measurable (fun p : ∀ i, Raw (L i) ℤ => f (fun i => cyclicPack (o i) (pack (p i))))) :
    ∃ g : MultilinearMap ℤ B D, Measurable g ∧
      ∀ (x : ∀ i, B i) (m : ℕ), 0 < m → (∀ i, (R i).order (x i) ∣ m) →
        g x = f (fun i => (R i).trunc m (x i)) := by
  have H (i : Fin r) (h : i=s ∨ i=t) (m : ℕ) (x : B i) :
      0<m → (R i).order x ∣ m → (R i).order x • (R i).trunc m x = 0 := by
    rcases h with rfl | rfl
    · exact hs m x
    · exact ht m x
  obtain ⟨g,hg⟩ := two_anchors_variable_positive_modulus f hst (fun i => (R i).order)
    (fun i => (R i).pos_order) (fun i => (R i).trunc) H
    (fun i => (R i).refines) (fun i => (R i).add_mod)
  refine ⟨g,?_,hg⟩
  let code (x : ∀ i, B i) := ∏ i, (R i).order (x i)
  have hc : Measurable code := by
    apply measurable_countable_finset_prod
    exact fun i _ => (R i).meas_order.comp (measurable_pi_apply i)
  let read (m : ℕ) (x : ∀ i, B i) := f (fun i => (R i).trunc m (x i))
  have hr (m : ℕ) : Measurable (read m) := hf.comp
    (Measurable.of_eval fun i => ((R i).meas_record m).comp (measurable_pi_apply i))
  have he (x : ∀ i, B i) : g x = read (code x) x := hg x (code x)
    (Finset.prod_pos (fun i _ => (R i).pos_order (x i)))
    (fun i => Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  simpa only [← he] using (measurable_countable_cases code hc read hr)

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.exact_modular_cyclic_receiver

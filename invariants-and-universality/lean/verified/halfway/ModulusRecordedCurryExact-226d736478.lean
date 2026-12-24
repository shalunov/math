module
public import MixedStratumDescentExact
public import SuccessiveRootsExact

@[expose] public section
namespace InvariantsUniversality.BorelTensors
open scoped Classical BigOperators LevelDivision.Code
open Function Set MeasureTheory
open LevelDivision SuccessiveRoots IU.Root.Ch17.JointGroups
noncomputable section

theorem completion_form_at_level_from_kernel {r : ℕ}
    (F : CompletionForm CantorLex r) {m : ℕ} (hm : 0 < m)
    (hk : ∀ (x : Arguments r) (i : Fin r), reduce CantorLex m hm (x i) = 0 → F x = 0)
    (ht : ∀ x, m • F x = 0) : IsAtLevel F hm := by
  let q := (reduce CantorLex m hm).toIntLinearMap
  obtain ⟨g,hg⟩ := multilinear_descends_surjections F (fun _ => q)
    (fun _ => reduction_surjective m hm) hk
  refine ⟨⟨g,?_⟩,ht⟩
  apply MultilinearMap.ext
  exact fun x => (hg x).symm

theorem recorded_curry_from_killed_modulus {S : Type} [AddCommGroup S] [MeasurableSpace S]
    {j r : ℕ} (b : Table S j (CompletionForm CantorLex r))
    (m : (Fin j → S) → ℕ) (hm : Measurable m) (hp : ∀ x, 0 < m x)
    (hk : ∀ (x : Fin j → S) (y : Arguments r) (i : Fin r),
      reduce CantorLex (m x) (hp x) (y i) = 0 → b x y = 0)
    (ht : ∀ (x : Fin j → S) (y : Arguments r), m x • b x y = 0)
    (hb : Measurable (fun q : (Fin j → S) × Arguments r => b q.1 q.2)) :
    ∃ c : Table S j (Values r), Nonempty (Recorded (fun x => c x)) ∧ ∀ x, (c x).val = b x := by
  have level (x : Fin j → S) : IsAtLevel (b x) (hp x) :=
    completion_form_at_level_from_kernel (b x) (hp x) (hk x) (ht x)
  let W := (LevelForms CantorLex r).toIntSubmodule
  let c : Table S j (Values r) := b.codRestrict W (fun x => ⟨m x,hp x,level x⟩)
  exact ⟨c,⟨⟨m,hm,hp,level,hb⟩⟩,fun _ => rfl⟩

end
end InvariantsUniversality.BorelTensors

#print axioms InvariantsUniversality.BorelTensors.recorded_curry_from_killed_modulus

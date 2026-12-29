import PFJ.Bound
import PFJ.Stability
import PFJ.PerfectRange

/-! Instantiation of the perfect range lemma at the actual Turing relation. -/
open Set
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open IUA41

namespace PFJ

theorem range_of_escape {f : Cantor → Cantor} (hf : Measurable f) (hi : Inv f)
    (hn : ¬ ConstCone (induced f)) {a : Degree} (he : Escapes (induced f) a)
    : ∃ P : Set Cantor, P.Nonempty ∧ Perfect P ∧
      (∀ x ∈ P, Inc (actualDegree x) (induced f a) ∧ actualDegree x ∈ induced f '' cone a) ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Inc (actualDegree x) (actualDegree y) := by
  let s := dj a (induced f a)
  let A := actualDegree ⁻¹' cone s
  have hu : ¬ (f '' A).Countable := by
    intro hc
    apply cone_image_uncountable hf hi hn s
    apply (hc.image actualDegree).mono
    rintro _ ⟨d, hd, rfl⟩
    obtain ⟨x, rfl⟩ := actualDegree_surjective d
    exact ⟨f x, ⟨x, hd, rfl⟩, (induced_real hi x).symm⟩
  obtain ⟨P, hP, hp, hpf, havoid⟩ := perfectRange ActualTuringLe
    (reduce_borel measurable_fst measurable_snd) ActualTuringLe.refl lowerTapes_countable
    f hf A (cone_borel s) hu
  refine ⟨P, hp, hpf, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := hP hx
    rw [← induced_real hi]
    exact ⟨he _ hy, actualDegree y, (le_dj_left _ _).trans hy, rfl⟩
  · intro x hx y hy hxy
    exact ⟨fun h => havoid x hx y hy hxy ((below_real _ _).mp h),
      fun h => havoid y hy x hx hxy.symm ((below_real _ _).mp h)⟩

variable {f : Cantor → Cantor}

theorem escape (hf : Measurable f) (hi : Inv f)
    (hn : ¬ DomCone (induced f)) (hc : ¬ ConstCone (induced f)) :
    OnCone (Escapes (induced f)) := by
  obtain ⟨s,hs⟩ := common_bound hf hi (stability hf hi hn)
  obtain ⟨t,ht⟩ := avoid_countable hf hi hc (lower_countable s)
  refine ⟨dj s t,fun a ha b hb => ?_⟩
  obtain ⟨hsa,hta⟩ := dj_below.mp ha
  obtain ⟨hab,hfb⟩ := dj_below.mp hb
  have hsb := hsa.trans hab
  exact ⟨fun h => ht b (hta.trans hab) (hs b hsb _ (h.trans hfb) (Below.refl _)),
    fun h => ht a hta (hs b hsb _ hfb h)⟩

theorem incomparable_range (hf : Measurable f) (hi : Inv f)
    (hn : ¬ DomCone (induced f)) (hc : ¬ ConstCone (induced f)) :
    OnCone fun a => ∃ P : Set Cantor, P.Nonempty ∧ Perfect P ∧
      (∀ x ∈ P, Inc (actualDegree x) (induced f a) ∧ actualDegree x ∈ induced f '' cone a) ∧
      ∀ x ∈ P, ∀ y ∈ P, x ≠ y → Inc (actualDegree x) (actualDegree y) :=
  onCone_mono (escape hf hi hn hc) (fun _ => range_of_escape hf hi hc)

theorem outputs_of_escape (hf : Measurable f) (hi : Inv f) (hc : ¬ ConstCone (induced f))
    {a : Degree} (he : Escapes (induced f) a) (hI : ExactImage (induced f) a) :
    PerfectOutputs (induced f) a := by
  obtain ⟨P,hn,hp,h1,h2⟩ := range_of_escape hf hi hc he
  exact ⟨P,hn,hp,fun x hx => ⟨(h1 x hx).1,fun k hk => by rw [hI k hk]; exact (h1 x hx).2⟩,h2⟩

/-- A concrete obstruction for the two conull degree fibers, at every
sufficiently high good base, should both Part I alternatives fail. -/
theorem missing_pattern (hf : Measurable f) (hi : Inv f)
    (hn : ¬ DomCone (induced f)) (hc : ¬ ConstCone (induced f)) :
    OnCone fun a => Good (induced f) a →
      ∃ k : ℕ, 2 ≤ k ∧ ∃ b, a ≼ b ∧
        let A := {d | induced f d = induced f a}
        let B := {d | induced f d = induced f b}
        DBorel A ∧ DBorel B ∧ ConullAt a A ∧ ConullAt b B ∧
        Inc (induced f b) (induced f a) ∧ induced f b ∉ J (induced f) a k ∧
        ¬ ∃ P, Pattern a b k A B P := by
  apply onCone_mono (cone_inter (escape hf hi hn hc) (fiber_slices hf hi hn))
  rintro a ⟨he,hs⟩ ⟨k,hk,hu⟩
  obtain ⟨t,ht⟩ := avoid_countable hf hi hc hu
  let b := dj t (dj a (induced f a))
  have hb : dj a (induced f a) ≼ b := le_dj_right _ _
  have hba := (le_dj_left _ _).trans hb
  have hinc := he b hb
  have hmiss : induced f b ∉ J (induced f) a k :=
    fun hm => ht b (le_dj_left _ _) ⟨hm,hinc⟩
  obtain ⟨hA,hB,hsa,hsb,_⟩ := hs b hba
  refine ⟨k,hk,b,hba,hA,hB,hsa,hsb,hinc,hmiss,?_⟩
  rintro ⟨P,hP⟩
  exact hmiss ⟨P,hP.witness hba hk⟩

end PFJ

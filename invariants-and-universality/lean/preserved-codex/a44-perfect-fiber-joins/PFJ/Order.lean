import PFJ.Pattern
import IU1073Cone

noncomputable section
open MeasureTheory Set
open scoped Classical
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.SmoothFiber9416
open InvariantsUniversality.InvariantChoice.FiniteSlices
open IUA41
namespace PFJ

variable {F : Degree → Degree} {a b : Degree} {f : Cantor → Cantor}

theorem directed (s : Set Degree) (hs : s.Countable) : ∃ b, ∀ x ∈ s, x ≼ b := by
  rcases s.eq_empty_or_nonempty with he|hne
  · exact ⟨actualDegree (fun _ => false),by simp [he]⟩
  obtain ⟨g,rfl⟩ := hs.exists_eq_range hne
  refine ⟨actualDegree (countableTapeJoin (fun i => rep (g i))), ?_⟩
  rintro _ ⟨i,rfl⟩
  have h : ActualTuringLe (rep (g i)) (countableTapeJoin (fun j => rep (g j))) :=
    nativeTapeLe_countableTapeJoin (fun j => rep (g j)) i
  simpa only [deg_rep] using (below_real _ _).mpr h

theorem cone_inter {p q : Degree → Prop} (hp : OnCone p) (hq : OnCone q) :
    OnCone fun a => p a ∧ q a := by
  obtain ⟨s,hs⟩ := hp
  obtain ⟨t,ht⟩ := hq
  exact ⟨dj s t,fun x hx => ⟨hs x (dj_below.mp hx).1,ht x (dj_below.mp hx).2⟩⟩

theorem onCone_mono {p q : Degree → Prop} (hp : OnCone p) (h : ∀ a, p a → q a) :
    OnCone q := by
  obtain ⟨s,hs⟩ := hp
  exact ⟨s,fun a ha => h a (hs a ha)⟩

theorem countable_inter {ι : Type} {p : ι → Degree → Prop} {s : Set ι}
    (hc : s.Countable) (h : ∀ i ∈ s, OnCone (p i)) :
    OnCone fun a => ∀ i ∈ s, p i a := by
  choose d hd using h
  let D : s → Degree := fun i => d i.val i.property
  have : Countable s := hc.to_subtype
  obtain ⟨u,hu⟩ := directed (range D) (countable_range D)
  exact ⟨u,fun a ha i hi => hd i hi a ((hu _ (Set.mem_range_self (f := D) ⟨i,hi⟩)).trans ha)⟩

theorem cone_borel (a : Degree) : DBorel (cone a) := by
  obtain ⟨s,rfl⟩ := actualDegree_surjective a
  simp only [DBorel,cone,preimage_ofPred_eq,below_real]
  exact reduce_borel measurable_const measurable_id

theorem output_borel (hf : Measurable f) (hi : Inv f) (c : Degree) :
    DBorel {d | induced f d = c} := by
  obtain ⟨s,rfl⟩ := actualDegree_surjective c
  simp only [DBorel,preimage_ofPred_eq,induced_real hi]
  exact degree_borel hf measurable_const

theorem lower_countable (a : Degree) : {b | b ≼ a}.Countable := by
  apply ((lowerTapes_countable (rep a)).image actualDegree).mono
  exact fun b hb => ⟨rep b,hb,deg_rep _⟩

theorem degree_preimage_countable {s : Set Degree} (h : s.Countable) :
    (actualDegree ⁻¹' s).Countable := by
  have hu : (⋃ c ∈ s, actualDegree ⁻¹' {c}).Countable :=
    h.biUnion (fun c _ => actualDegree_fibres_countable c)
  exact hu.mono fun x hx => Set.mem_iUnion₂.mpr ⟨actualDegree x,hx,rfl⟩

theorem domination_empty (hd : DomCone F) : OnCone fun a => ∀ k, 2 ≤ k → J F a k = ∅ := by
  obtain ⟨s,hs⟩ := hd
  refine ⟨s,fun a ha k hk => Set.eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro c ⟨P,hP⟩
  apply perfect_uncountable hP.perfect hP.inhabited
  apply (degree_preimage_countable (lower_countable (F a))).mono
  intro x hx
  have hsx : face a {x} ≼ F (face a {x}) := hs (face a {x}) (ha.trans (le_face _ _))
  rw [hP.small {x} (by simpa [Inside] using hx) (by simp; omega)] at hsx
  exact (point_le_face a (Finset.mem_singleton_self x)).trans hsx

theorem const_not_dom (hc : ConstCone F) : ¬ DomCone F := by
  rintro ⟨t,ht⟩
  obtain ⟨c,s,hs⟩ := hc
  apply cantor_uncountable
  apply (degree_preimage_countable (lower_countable c)).mono
  intro x _
  let d := dj (dj s t) (actualDegree x)
  have hd : dj s t ≼ d := le_dj_left _ _
  have h : d ≼ F d := ht d ((le_dj_right _ _).trans hd)
  rw [hs d ((le_dj_left _ _).trans hd)] at h
  exact (le_dj_right _ _).trans h

theorem perfect_excludes_good (h : PerfectOutputs F a) : ¬ Good F a := by
  obtain ⟨P,hn,hp,hs,_⟩ := h
  rintro ⟨k,hk,hc⟩
  apply perfect_uncountable hp hn
  apply (degree_preimage_countable hc).mono
  intro x hx
  exact
    ⟨(hs x hx).2 k hk,(hs x hx).1⟩

theorem good_excludes_perfect (h : CofinalGood F) : ¬ OnCone (PerfectOutputs F) := by
  rintro ⟨s,hs⟩
  obtain ⟨a,ha,hg⟩ := h s
  exact perfect_excludes_good (hs a ha) hg

theorem const_singleton (hc : ConstCone F) : OnCone fun a => ExactImage F a →
    ∀ k, 2 ≤ k → J F a k = {F a} := by
  obtain ⟨c,s,hs⟩ := hc
  refine ⟨s,fun a ha he k hk => ?_⟩
  rw [he k hk]
  ext d
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact (hs b (ha.trans hb)).trans (hs a ha).symm
  · rintro (rfl : d = F a)
    exact ⟨a,Below.refl _,rfl⟩

theorem decide_cone {p : Degree → Prop} (hm : DBorel {x | p x}) :
    OnCone p ∨ OnCone fun x => ¬ p x := by
  have hinv : ∀ x y, actualTapeDegreeSame x y →
      (p (actualDegree x) ↔ p (actualDegree y)) := by
    intro x y h
    rw [same.mpr h]
  rcases borel_cone_dichotomy_1073 _ hm hinv with ⟨s,hs⟩|⟨s,hs⟩
  · left
    refine ⟨actualDegree s,fun a ha => ?_⟩
    obtain ⟨x,rfl⟩ := actualDegree_surjective a
    exact hs x ((below_real _ _).mp ha)
  · right
    refine ⟨actualDegree s,fun a ha => ?_⟩
    obtain ⟨x,rfl⟩ := actualDegree_surjective a
    exact hs x ((below_real _ _).mp ha)

theorem avoid_countable (hf : Measurable f) (hi : Inv f) (hn : ¬ ConstCone (induced f))
    {s : Set Degree} (hc : s.Countable) : OnCone fun a => induced f a ∉ s := by
  have h : ∀ c ∈ s, OnCone fun a => induced f a ≠ c := by
    intro c _
    exact (decide_cone (output_borel hf hi c)).resolve_left fun he => hn ⟨c,he⟩
  exact onCone_mono (countable_inter (p := fun c a => induced f a ≠ c) hc h)
    (fun a ha ha' => ha (induced f a) ha' rfl)

theorem cone_image_uncountable (hf : Measurable f) (hi : Inv f)
    (hn : ¬ ConstCone (induced f)) (a : Degree) :
    ¬ (induced f '' cone a).Countable := by
  intro h
  obtain ⟨s,hs⟩ := avoid_countable hf hi hn h
  exact hs (dj s a) (le_dj_left _ _) ⟨_,le_dj_right _ _,rfl⟩

end PFJ

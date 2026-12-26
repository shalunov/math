import IU491Regular
import IU491Category

/-! Choosing a positive compact and keeping a fixed positive lower bound
under extensions of the finite group of flips. -/

namespace InvariantsUniversality.JPCube.Effective.Haar
open Set MeasureTheory JP491EffectiveSeparation Computable
open scoped ENNReal

def enough (r : RealVar) (z : ℕ × ℕ) : Prop :=
  eps z.2 < fairHaar (table Index r [] (z.1,false))ᶜ

noncomputable def choice (r : RealVar) : ℕ × ℕ := least (enough r)
noncomputable def bad (r : RealVar) : Space := table Index r [] ((choice r).1,false)

theorem choice_ar : Fn (fun r (_ : Unit) => choice r) := by
  unfold choice
  apply Fn.least
  exact (lookupOpen (const []) ((fst.comp snd).pair (const false))).large (snd.comp snd)

theorem bad_ar {α : Type} [Primcodable α] : AO (fun r (_ : α) => bad r) := by
  have h : AO (fun r (k : ℕ) => table Index r [] (k,false)) :=
    lookupOpen (const []) (Computable.id.pair (const false))
  exact h.subst ((choice_ar.sub (const ())).map fst)

theorem compact_start {c : Code} (h : WellFounded (Child c)) (r : RealVar)
    (e : table Index r = update c (table Index r)) (hp : 0 < fairHaar (denote c h [])) :
    IsCompact (bad r)ᶜ ∧ (bad r)ᶜ ⊆ denote c h [] ∧ eps (choice r).2 < fairHaar (bad r)ᶜ := by
  obtain ⟨k, hk⟩ := slack hp
  rw [zero_add] at hk
  obtain ⟨hu, _, hg⟩ := regular h r e [] k
  let U := table Index r [] (k,true)
  let V := table Index r [] (k,false)
  have sub : denote c h [] ⊆ Vᶜ ∪ (U ∩ V) := by
    intro x hx
    by_cases g : x ∈ V
    · exact .inr ⟨hu hx, g⟩
    · exact .inl g
  have pos : 0 < fairHaar Vᶜ := by
    by_contra! g
    have bound := (measure_mono (μ := fairHaar) sub).trans (measure_union_le Vᶜ (U ∩ V))
    rw [le_zero_iff.mp g, zero_add] at bound
    exact (not_lt_of_ge bound) (hg.trans hk)
  obtain ⟨m, hm⟩ := slack pos
  rw [zero_add] at hm
  have ex : ∃ z, enough r z := ⟨(k,m),hm⟩
  refine ⟨(bad_ar.op r ()).isClosed_compl.isCompact, ?_, least_spec ex⟩
  exact fun _ hx => notMem_compl_iff.mp fun hy =>
    hx ((regular h r e [] (choice r).1).2.1 hy)

/-- The complement of the compact intersection over all flips supported on l. -/
def escape (U : Space) (l : List ℕ) : Space :=
  {x | ∃ y ∈ U, ∀ i, i ∉ l → x i = y i}

theorem escape_nil (U : Space) : escape U [] = U := by
  ext x
  constructor
  · rintro ⟨y,hy,h⟩
    rwa [show x = y from funext fun i => h i (by simp)]
  · exact fun h => ⟨x,h,fun _ _ => rfl⟩

theorem escape_cons (U : Space) (l : List ℕ) (b : ℕ) :
    escape U (b :: l) = escape U l ∪ flip {b} ⁻¹' escape U l := by
  ext x
  constructor
  · rintro ⟨y, hy, h⟩
    by_cases hb : x b = y b
    · exact .inl ⟨y, hy, fun i hi => by
        by_cases e : i = b
        · rwa [e]
        · exact h i (by simp [hi,e])⟩
    · refine .inr ⟨y, hy, ?_⟩
      intro i hi
      by_cases e : i = b
      · subst i
        simp [flip]
        cases he : x b <;> cases hg : y b <;> simp_all
      · simpa [flip,e] using h i (by simp [hi,e])
  · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
    · exact ⟨y, hy, fun i hi => h i (fun he => hi (List.mem_cons_of_mem _ he))⟩
    · refine ⟨y,hy,?_⟩
      intro i hi
      simp only [List.mem_cons, not_or] at hi
      simpa [flip,hi.1] using h i hi.2

theorem escape_open {U : Space} (ho : IsOpen U) (l : List ℕ) : IsOpen (escape U l) := by
  induction l with
  | nil => rwa [escape_nil]
  | cons b l ih => rw [escape_cons]; exact ih.union (ih.preimage (continuous_flip _))

theorem escape_gen {U : Space} (ho : IsOpen U) (l : List ℕ) :
    escape U l = gen (fun v => ∃ w : W, w.length = v.length ∧ cyl w ⊆ U ∧
      Category.agrees (w,l) v) := by
  ext x
  constructor
  · rintro ⟨y,hy,h⟩
    obtain ⟨n,_,he⟩ := exists_prefix ho hy 0
    refine ⟨word x n, ⟨word y n, by simp [word], by simpa only [cylWord], ?_⟩, memWord x n⟩
    intro i hi hn
    have hin : i < n := by simpa [word] using hi
    simp [pad, word, hin, h i hn]
  · rintro ⟨v, ⟨w,hw,hu,h⟩,hx⟩
    refine ⟨fun i => if i ∈ l then pad w i else x i, hu ?_, fun i hi => by simp [hi]⟩
    intro i hi
    by_cases he : i ∈ l
    · simp [he,pad]
    · have e := (PiNat.mem_cylinder_iff.mp hx i (hw ▸ hi)).trans (h i hi he)
      simpa [he,pad] using e

theorem escape_ar {α : Type} [Primcodable α] {U : RealVar → α → Space} (hu : AO U)
    {l : α → List ℕ} (hl : Computable l) : AO (fun r x => escape (U r x) (l x)) := by
  refine AO.congr (U := fun r x => gen (fun v => ∃ w : W, w.length = v.length ∧
    cyl w ⊆ U r x ∧ Category.agrees (w,l x) v)) ?_ fun r x => (escape_gen (hu.op r x) _).symm
  apply AO.generated
  apply Ar.ex
  exact (Ar.eq (list_length.comp snd) (list_length.comp (snd.comp fst))).conj
    ((hu.cov.sub ((fst.comp fst).pair snd)).conj
      (Category.agrees_ar (snd.pair (hl.comp (fst.comp fst))) (snd.comp fst)))

theorem slack_iff {U : Space} (ho : IsOpen U) (a : ℝ≥0∞) :
    a < fairHaar Uᶜ ↔ fairHaar U + a < 1 := by
  rw [← ENNReal.add_lt_add_iff_left (measure_ne_top fairHaar U) (b := a) (c := fairHaar Uᶜ),
    measure_add_measure_compl ho.measurableSet, measure_univ]

/-- A level-n cylinder contained in U remains there under every flip at b ≥ n.
Count its mass once in the overlap to bound the loss in the compact. -/
theorem far_flip {U : Space} (ho : IsOpen U) {a : ℝ≥0∞} (h : a < fairHaar Uᶜ) :
    ∃ n, ∀ b ≥ n, a < fairHaar (U ∪ flip {b} ⁻¹' U)ᶜ := by
  have hs := (slack_iff ho a).mp h
  have e : fairHaar U + fairHaar U + a < 1 + fairHaar U := by
    rw [add_assoc, add_comm (1 : ℝ≥0∞)]
    exact ENNReal.add_lt_add_left (measure_ne_top _ _) hs
  have lim : fairHaar U = ⨆ n, fairHaar (level U n) := by
    rw [← (level_mono U).measure_iUnion, level_sup ho]
  conv at e => rhs; rw [lim, ENNReal.add_iSup]
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp e
  refine ⟨n, fun b hb => ?_⟩
  let L := flip {b} ⁻¹' U
  have sub : level U n ⊆ U ∩ L := by
    intro x hx
    rw [level_iff, cylWord] at hx
    exact ⟨hx (PiNat.self_mem_cylinder x n), hx (PiNat.mem_cylinder_iff.mpr fun i hi =>
      by simp [flip, (hi.trans_le hb).ne])⟩
  have lo : IsOpen L := ho.preimage (continuous_flip _)
  have m := measure_union_add_inter (μ := fairHaar) U lo.measurableSet
  have f : fairHaar L = fairHaar U := flip_measure {b} ho.measurableSet
  rw [f] at m
  refine (slack_iff (ho.union lo) _).mpr ?_
  apply (ENNReal.add_lt_add_iff_right (measure_ne_top fairHaar (U ∩ L))).mp
  rw [add_right_comm, m]
  exact hn.trans_le (add_le_add_right (measure_mono sub) _)

end InvariantsUniversality.JPCube.Effective.Haar

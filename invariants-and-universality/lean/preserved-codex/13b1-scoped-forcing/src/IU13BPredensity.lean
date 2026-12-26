import IU13BValid

/-! Failure of predensity in §13.B.1, line 3436. Each entry of the family
is labelled using the same initial assignment, which already decides all
commitments of that family. Only the finite extra labels of a single
second condition are needed to witness failure. -/
noncomputable section
namespace IU13B
open scoped Classical

namespace Second

def Fits (F : C → C) (p q : Second) :=
  Ext F ⟨p.s,q.H⟩ q

def Compatible (F : C → C) (p q : Second) :=
  ∃ t : Second, t.Ext F p ∧ t.Ext F q

theorem fits_of_common {F : C → C} {p q t : Second} (hp : t.Ext F p)
    (hq : t.Ext F q) (h : q.s.len ≤ p.s.len) : Fits F p q := by
  refine ⟨h,fun _ k => k,fun i hi =>
    (hp.2.2.1 i (hi.trans_le h)).symm.trans (hq.2.2.1 i hi),?_⟩
  intro i lo hi x hx k hk
  change bits (p.s.pad i x) k = _
  rw [← hp.2.2.1 i hi]
  exact hq.2.2.2 i lo (hi.trans_le hp.1) x hx k hk

theorem common_of_fits {F : C → C} {p q : Second} (h : Fits F p q) :
    Compatible F p q :=
  ⟨⟨p.s,p.H ∪ q.H⟩, ⟨le_rfl,Finset.subset_union_left,fun _ _ => rfl,
    fun _ a b => (Nat.not_lt.mpr a b).elim⟩,h.1,Finset.subset_union_right,h.2.2⟩

theorem compatible_iff (F : C → C) (p q : Second) :
    Compatible F p q ↔ Fits F p q ∨ Fits F q p := by
  constructor
  · rintro ⟨t,hp,hq⟩
    rcases le_total q.s.len p.s.len with h | h
    · exact Or.inl (fits_of_common hp hq h)
    · exact Or.inr (fits_of_common hq hp h)
  · rintro (h|h)
    · exact common_of_fits h
    obtain ⟨t,a,b⟩ := common_of_fits h
    exact ⟨t,b,a⟩

end Second

namespace Predensity

def replaceStem (c d : Code) : Code := (d.1,c.2.1,d.2.2)
def Fits (c d : Code) := R.ExtTest (replaceStem c d) d

def Extends (c d : Code) := R.ExtTest (c.1,d.2) d

def Agrees (F : C → C) (a : Assignment) := ∀ x y, a.val x = some y → F x = y

theorem fits_iff {p q : R} {c d : Code} (hp : p.Codes c) (hq : q.Codes d)
    {F : C → C} (hf : Agrees F q.a) :
    Fits c d ↔ Second.Fits F p.b q.b := by
  let u : R := ⟨q.a,⟨p.b.s,q.b.H⟩,q.ok⟩
  have hu : u.Codes (replaceStem c d) := ⟨hp.1,hp.2.1,hq.2.2⟩
  have ch (x : C) (hx : x ∈ q.b.H) : F x = q.a.total x := hf _ _ (q.data hx)
  unfold Fits
  rw [← hu.ext_iff hq]
  exact ⟨fun h => h.2.change (fun x hx => (ch x hx).symm),
    fun h => ⟨fun _ _ k => k,Second.Ext.change h ch⟩⟩

theorem extends_iff {p q : R} {c d : Code} (hp : p.Codes c) (hq : q.Codes d) :
    Extends c d ↔ p.a.Ext q.a := by
  constructor
  · intro h x y k
    obtain ⟨i,hi,e⟩ := (hq.2.2.1 x y).mp k
    have v : R.Graph c (d.1 i).2.1 (d.1 i).2.2 := h.1 i hi
    rw [e] at v
    exact (hp.graph x y).mpr v
  · intro h
    have ok (x : C) (hx : x ∈ q.b.H) : p.a.val x ≠ none := by
      rw [h _ _ (q.data hx)]
      simp
    let u : R := ⟨p.a,q.b,ok⟩
    have hu : u.Codes (c.1,d.2) := ⟨hq.1,hq.2.1,hp.2.2.1,hq.2.2.2⟩
    exact (hu.ext_iff hq).mp ⟨h,Second.ext_refl _ _⟩

def Witness (d : ℕ → Code) (c : Code) :=
  R.Valid c ∧ Extends c (d 0) ∧ ∀ i, ¬(Fits c (d i) ∨ Fits (d i) c)

theorem witness_measurable : Measurable (fun z : (ℕ → Code) × Code => Witness z.1 z.2) := by
  have hc : Measurable (fun z : (ℕ → Code) × Code => z.2) := measurable_snd
  have hd (i : ℕ) : Measurable (fun z : (ℕ → Code) × Code => z.1 i) :=
    (measurable_pi_apply i).comp measurable_fst
  refine (R.valid_measurable.comp hc).and (Measurable.and ?_ (Measurable.forall fun i => ?_))
  · exact R.extTest_measurable.comp ((hc.fst.prodMk (hd 0).snd).prodMk (hd 0))
  · have u := hd i
    exact Measurable.not (Measurable.or
      (R.extTest_measurable.comp ((u.fst.prodMk (hc.snd.fst.prodMk u.snd.snd)).prodMk u))
      (R.extTest_measurable.comp ((hc.fst.prodMk (u.snd.fst.prodMk hc.snd.snd)).prodMk hc)))

def failure : Set (ℕ → C) := {r | ∃ c, Witness (fun i => codeEquiv.symm (r i)) c}

theorem failure_analytic : MeasureTheory.AnalyticSet failure := by
  have hd : Measurable (fun r : ℕ → C => fun i => codeEquiv.symm (r i)) :=
    Measurable.of_eval fun i => codeEquiv.symm.measurable.comp (measurable_pi_apply i)
  have hm : MeasurableSet {z : (ℕ → C) × Code |
      Witness (fun i => codeEquiv.symm (z.1 i)) z.2} :=
    (witness_measurable.comp ((hd.comp measurable_fst).prodMk measurable_snd)).setOf
  have he : failure = Prod.fst '' {z : (ℕ → C) × Code |
      Witness (fun i => codeEquiv.symm (z.1 i)) z.2} := by
    ext r
    exact ⟨fun ⟨c,h⟩ => ⟨(r,c),h,rfl⟩,fun ⟨⟨_,c⟩,h,e⟩ => ⟨c,e ▸ h⟩⟩
  rw [he]
  exact hm.analyticSet_image measurable_fst

/-- The witness graph uses no extra information beyond the labels of the
finite commitment list. Existing values, in particular all endpoints, persist. -/
def labelled (a : Assignment) (t : Second) (F : C → C) (h : Agrees F a) : R where
  a := {
    val := fun x => if x ∈ t.H then some (F x) else a.val x
    small := by
      apply (t.H.countable_toSet.union a.small).mono
      intro x hx
      by_cases e : x ∈ t.H
      · exact Or.inl e
      · exact Or.inr (by simpa [e] using hx)
    fixed := by
      intro x hx
      simp [h x _ (a.fixed x hx),a.fixed x hx] }
  b := t
  ok := by
    intro x hx
    simp [hx]

theorem labels (a : Assignment) (t : Second) (F : C → C) (h : Agrees F a) :
    (labelled a t F h).a.Ext a ∧ Agrees F (labelled a t F h).a := by
  constructor
  · intro x y k
    simp [labelled,h x y k,k]
  · intro x y k
    by_cases e : x ∈ t.H
    · simpa [labelled,e] using k
    · exact h x y (by simpa [labelled,e] using k)

/-- The countable family is supplied with the labels of a single initial
assignment. Predensity quantifies over *all* second conditions. -/
theorem failure_iff {q : ℕ → R} {r : ℕ → C}
    (codes : ∀ i, (q i).Codes (codeEquiv.symm (r i)))
    (same : ∀ i, (q i).a = (q 0).a) :
    r ∈ failure ↔ ∃ F : C → C, Agrees F (q 0).a ∧
      ∃ t : Second, ∀ i, ¬ Second.Compatible F t (q i).b := by
  constructor
  · rintro ⟨c,hv,ha,bad⟩
    obtain ⟨p,hp⟩ := hv.exists_codes
    have he := (extends_iff hp (codes 0)).mp ha
    have hf : Agrees p.a.total p.a := fun _ _ h => Assignment.total_eq h
    have old : Agrees p.a.total (q 0).a := fun x y h => hf _ _ (he x y h)
    refine ⟨_,old,p.b,fun i h => bad i ?_⟩
    have hi : Agrees p.a.total (q i).a := by rw [same i]; exact old
    rw [fits_iff hp (codes i) hi,fits_iff (codes i) hp hf]
    exact (Second.compatible_iff _ _ _).mp h
  · rintro ⟨F,h,t,bad⟩
    obtain ⟨he,hf⟩ := labels _ t _ h
    obtain ⟨c,hc⟩ := (labelled _ t _ h).exists_code
    refine ⟨c,hc.valid,(extends_iff hc (codes 0)).mpr he,fun i k => bad i ?_⟩
    have hi : Agrees F (q i).a := by rw [same i]; exact h
    rw [fits_iff hc (codes i) hi,fits_iff (codes i) hc hf] at k
    exact (Second.compatible_iff _ _ _).mpr k

end Predensity
end IU13B

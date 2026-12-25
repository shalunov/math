module
public import IU1183Choice

@[expose] public section
open MeasureTheory Set Function Filter
open scoped Cardinal
namespace InvariantsAndUniversality.MeasureGeometry.Atomless1183
noncomputable section
open MarkedMatching
universe u
variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {b : X → Cardinal.{u}}

theorem active_countable (μ : Measure X) (cb : (range b).Countable) :
    Countable (Active μ b) := by
  change Set.Countable {a | μ {x | b x = a} ≠ 0 ∧ 0 < a}
  refine cb.mono fun a ha => ?_
  by_contra h
  have he : {x | b x = a} = ∅ := eq_empty_of_forall_notMem fun x hx => h ⟨x,hx⟩
  exact ha.1 (by rw [he,measure_empty])

theorem active_ae (cb : (range b).Countable) (hn : Nonempty (Choices μ b)) :
    ∀ᵐ x ∂μ, ∃ i : Active μ b, b x = i.1 := by
  let : Countable (range b) := cb.to_subtype
  obtain ⟨f⟩ := hn
  have h : ∀ᵐ x ∂μ, ∀ j : range b, b x = j.1 → μ {y | b y = j.1} ≠ 0 := by
    apply ae_all_iff.mpr
    intro j
    by_cases hz : μ {y | b y = j.1} = 0
    · have hne : ∀ᵐ x ∂μ, b x ≠ j.1 := ae_iff.mpr (by simpa only [not_not] using hz)
      exact hne.mono fun _ hx he => (hx he).elim
    · exact Eventually.of_forall fun _ _ => hz
  filter_upwards [h,f.2] with x hx hf
  refine ⟨⟨b x,hx ⟨b x,mem_range_self x⟩ rfl,?_⟩,rfl⟩
  rw [← hf, ← Cardinal.mk_ord_toType (f.1.val x).1]
  exact bot_lt_iff_ne_bot.mpr (Cardinal.mk_ne_zero_iff.mpr ⟨(f.1.val x).2⟩)

private def relabel {I J : Type*} (g : I → J) (f : LabelFn X I) : LabelFn X J where
  val := g ∘ f.val
  countable := by rw [range_comp]; exact f.countable.image g
  fiber j := by
    have h : {x | (g ∘ f.val) x = j} =
        ⋃ i ∈ range f.val ∩ {z | g z = j}, {x | f.val x = i} := by
      ext x
      constructor
      · exact fun hx => mem_iUnion₂.mpr ⟨_,⟨mem_range_self x,hx⟩,rfl⟩
      · intro hx
        obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
        exact (congrArg g (show f.val x = i from hxi)).trans hi.2
    rw [h]
    exact MeasurableSet.biUnion (f.countable.mono inter_subset_left) fun i _ => f.fiber i

/-- One choice of label on each positive stratum gives a global choice.
Every choice is obtained modulo null sets, and disagreement is calculated
on each stratum separately. -/
theorem roster_exists (mb : ∀ a, MeasurableSet {x | b x = a})
    (cb : (range b).Countable) (hn : Nonempty (Choices μ b)) :
    ∃ F : Roster μ b → Choices μ b,
      (∀ f : Choices μ b, ∃ r, (F r).1.val =ᵐ[μ] f.1.val) ∧
      ∀ r s, ∀ i : Active μ b, ∀ᵐ x ∂μ.restrict {x | b x = i.1},
        ((F r).1.val x ≠ (F s).1.val x ↔ (r i).val x ≠ (s i).val x) := by
  classical
  let : Countable (Active μ b) := active_countable μ cb
  let : ∀ i : Active μ b, Nonempty i.1.ord.ToType := fun i =>
    Cardinal.mk_ne_zero_iff.mp (by rw [Cardinal.mk_ord_toType]; exact i.2.2.ne')
  let k (i : Active μ b) : i.1.ord.ToType → CanonicalCardinalSlot.{u} := fun t => ⟨i.1,t⟩
  have hk (i : Active μ b) : Injective (k i) :=
    fun _ _ h => eq_of_heq (Sigma.mk.inj h).2
  let a : Choices μ b := Classical.choice hn
  let U := {x | ∃ i : Active μ b, b x = i.1}
  have mU : MeasurableSet U := by
    rw [show U = ⋃ i : Active μ b, {x | b x = i.1} by ext; simp only [U,mem_ofPred_eq,mem_iUnion]]
    exact MeasurableSet.iUnion fun i => mb i.1
  let g (r : Roster μ b) (x : X) : CanonicalCardinalSlot.{u} :=
    if h : x ∈ U then k h.choose ((r h.choose).val x) else a.1.val x
  have hg (r : Roster μ b) (x : X) (i : Active μ b) (hx : b x = i.1) :
      g r x = k i ((r i).val x) := by
    have h : x ∈ U := ⟨i,hx⟩
    simp only [g,dite_eq_left h]
    exact congrArg (fun z : Active μ b => k z ((r z).val x))
      (show h.choose = i from Subtype.ext (h.choose_spec.symm.trans hx))
  have hcount (r : Roster μ b) : (range (g r)).Countable := by
    have c : (⋃ i : Active μ b, range (relabel (k i) (r i)).val).Countable :=
      countable_iUnion fun i => (relabel _ _).countable
    apply (a.1.countable.union c).mono
    rintro _ ⟨x,rfl⟩
    by_cases hx : x ∈ U
    · obtain ⟨i,h⟩ := hx
      exact Or.inr (mem_iUnion.mpr ⟨i,x,(hg r x i h).symm⟩)
    · exact Or.inl ⟨x,by simp only [g,dite_eq_right hx]⟩
  have hfiber (r : Roster μ b) (y : CanonicalCardinalSlot.{u}) :
      MeasurableSet {x | g r x = y} := by
    have he : {x | g r x = y} =
        (Uᶜ ∩ {x | a.1.val x = y}) ∪ ⋃ i : Active μ b,
          {x | b x = i.1} ∩ {x | (relabel (k i) (r i)).val x = y} := by
      ext x
      constructor
      · intro h
        change g r x = y at h
        by_cases hx : x ∈ U
        · obtain ⟨i,hi⟩ := hx
          exact Or.inr (mem_iUnion.mpr ⟨i,hi,(hg r x i hi).symm.trans h⟩)
        · simp only [g,dite_eq_right hx] at h
          exact Or.inl ⟨hx,h⟩
      · rintro (⟨hx,h⟩ | h)
        · exact (dite_eq_right (show x ∉ U from hx)).trans h
        · obtain ⟨i,hi,h⟩ := mem_iUnion.mp h
          exact (hg r x i hi).trans h
    rw [he]
    exact (mU.compl.inter (a.1.fiber y)).union (MeasurableSet.iUnion fun i =>
      (mb i.1).inter ((relabel (k i) (r i)).fiber y))
  have hmark (r : Roster μ b) : ∀ᵐ x ∂μ, (g r x).1 = b x := by
    filter_upwards [active_ae cb hn] with x hx
    obtain ⟨i,h⟩ := hx
    rw [hg r x i h]
    exact h.symm
  let F (r : Roster μ b) : Choices μ b := ⟨⟨g r,hcount r,hfiber r⟩,hmark r⟩
  refine ⟨F, ?_, ?_⟩
  · intro f
    let r : Roster μ b := fun i => relabel (invFun (k i)) f.1
    refine ⟨r,?_⟩
    filter_upwards [active_ae cb hn, f.2] with x hx hf
    obtain ⟨i,hi⟩ := hx
    change g r x = f.1.val x
    rw [hg r x i hi]
    change k i (invFun (k i) (f.1.val x)) = f.1.val x
    apply invFun_eq
    have he := hf.trans hi
    generalize f.1.val x = y at he ⊢
    obtain ⟨c,t⟩ := y
    change c = i.1 at he
    subst c
    exact ⟨t,rfl⟩
  · intro r s i
    filter_upwards [ae_restrict_mem (μ := μ) (mb i.1)] with x hx
    change g r x ≠ g s x ↔ _
    rw [hg r x i hx,hg s x i hx]
    exact not_congr (hk i).eq_iff

#print axioms active_countable
#print axioms active_ae
#print axioms roster_exists

end
end InvariantsAndUniversality.MeasureGeometry.Atomless1183

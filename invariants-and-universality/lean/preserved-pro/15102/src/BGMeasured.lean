import BGCovered
open Cardinal IU.Root.Packing InvariantsUniversality.KunenBorel InvariantsUniversality.BorelTensors IU.Root.Ch17.JointGroups
open scoped commutatorElement Classical Cardinal
universe u
noncomputable section
namespace InvariantsUniversality.Deletion.EquationalGroups.Blocks


section
variable {X : Type} [MeasurableSpace X]

theorem mAll {I : Type} [Countable I] {p : X → I → Prop}
    (h : ∀ i, MeasurableSet {x | p x i}) : MeasurableSet {x | ∀ i, p x i} := by
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter h

theorem mExists {I : Type} [Countable I] {p : X → I → Prop}
    (h : ∀ i, MeasurableSet {x | p x i}) : MeasurableSet {x | ∃ i, p x i} := by
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion h

theorem mAnd {p q : X → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x ∧ q x} := hp.inter hq

theorem mImp {p q : X → Prop} (hp : MeasurableSet {x | p x}) (hq : MeasurableSet {x | q x}) :
    MeasurableSet {x | p x → q x} := by
  simp only [imp_iff_not_or]
  exact hp.compl.union hq

theorem mConst (p : Prop) : MeasurableSet {_x : X | p} := by
  by_cases h : p <;> simp [h]

variable {D : Type} [CommGroup D] [MeasurableSpace D] [StandardBorelSpace D]

structure MeasOpt (f : X → Option D) : Prop where
  bit : MeasurableSet {x | f x ≠ none}
  val : Measurable (fun x => (f x).getD 1)

namespace MeasOpt

variable {f g : X → Option D}

omit [StandardBorelSpace D] in
theorem comp {Z : Type} [MeasurableSpace Z] {q : Z → X} (hf : MeasOpt f) (hq : Measurable q) :
    MeasOpt (fun z => f (q z)) := ⟨hq hf.bit,hf.val.comp hq⟩

theorem eq (hf : MeasOpt f) (hg : MeasOpt g) : MeasurableSet {x | f x = g x} := by
  have he : {x | f x = g x} =
      ({x | f x ≠ none}ᶜ ∩ {x | g x ≠ none}ᶜ) ∪
      ({x | f x ≠ none} ∩ {x | g x ≠ none} ∩ {x | (f x).getD 1 = (g x).getD 1}) := by
    ext x
    cases fx : f x <;> cases gx : g x <;> simp [fx,gx]
  rw [he]
  exact (hf.bit.compl.inter hg.bit.compl).union
    ((hf.bit.inter hg.bit).inter (measurableSet_eq_fun hf.val hg.val))

omit [StandardBorelSpace D] in
theorem some {a : X → D} (ha : Measurable a) : MeasOpt (fun x => some (a x)) :=
  ⟨by simp,ha⟩

omit [StandardBorelSpace D] in
theorem if' (hf : MeasOpt f) (hg : MeasOpt g) {p : X → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) : MeasOpt (fun x => if p x then f x else g x) := by
  constructor
  · have e : {x | (if p x then f x else g x) ≠ none} =
        ({x | p x} ∩ {x | f x ≠ none}) ∪ ({x | p x}ᶜ ∩ {x | g x ≠ none}) := by
      ext x
      by_cases h : p x <;> simp [h]
    rw [e]
    exact (hp.inter hf.bit).union (hp.compl.inter hg.bit)
  · simpa only [apply_ite (fun y : Option D => y.getD 1)] using Measurable.ite hp hf.val hg.val

end MeasOpt

variable {T : Set Law} {n : ℕ}
variable (H : (Fin (n+1) → Labels) → Rows T n D)

omit [StandardBorelSpace D] in
theorem meas_read (hH : Measurable H) (w : Local T ℵ₀ (n+1)) :
    MeasOpt (fun v => readRows T n D H v w) := by
  have h := (measurable_pi_apply w).comp hH
  have hb : MeasurableSet {v | (H v w).1 = true} := h.fst (measurableSet_singleton true)
  exact MeasOpt.if' (MeasOpt.some h.snd) (f:=fun v => some (H v w).2)
    (g:=fun _ => none) ⟨by simp,measurable_const⟩ hb


omit [MeasurableSpace D] [StandardBorelSpace D] in
theorem correct_iff {W : Type} [Group W] (r : W → Option D) : Correct r ↔
  r 1 = some 1 ∧
  (∀ x y, r x ≠ none → r y ≠ none → r (x*y) = some ((r x).getD 1 * (r y).getD 1)) ∧
  (∀ x, r x ≠ none → r x⁻¹ = some ((r x).getD 1)⁻¹) ∧
  (∀ x y, r x ≠ none → r (y*x*y⁻¹) = r x) :=
  ⟨fun h => ⟨h.one,h.mul,h.inv,h.conj⟩,fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩⟩

theorem guard_measurable (hH : Measurable H)
    (hm : Measurable (fun p : D × D => p.1*p.2)) (hi : Measurable (fun x : D => x⁻¹)) :
    MeasurableSet {v | Guard (readRows T n D H) v} := by
  have : Countable (Local T ℵ₀ (n+1)) := countable_local T _
  have m := meas_read H hH
  apply mAnd
  · simp only [correct_iff]
    refine mAnd ((m _).eq (MeasOpt.some measurable_const)) (mAnd ?_ (mAnd ?_ ?_))
    · refine mAll fun x => mAll fun y => mImp (m x).bit (mImp (m y).bit ?_)
      exact (m _).eq (MeasOpt.some (hm.comp ((m x).val.prodMk (m y).val)))
    · exact mAll fun x => mImp (m x).bit ((m _).eq (MeasOpt.some (hi.comp (m x).val)))
    · exact mAll fun x => mAll fun _ => mImp (m x).bit ((m _).eq (m x))
  · refine mAnd (mAll fun x => mImp (mConst _) (m x).bit) (mAnd ?_ ?_)
    · refine mAll fun _ => mImp ?_ (mAll fun x => mImp (m x).bit (m _).bit)
      exact mAll fun i => mAll fun j => mImp
        (measurableSet_eq_fun (measurable_pi_apply i) (measurable_pi_apply j)) (mConst _)
    · exact mAll fun u => mAll fun x => (m _).eq ((m x).comp
        (Measurable.of_eval fun i => measurable_pi_apply (u i)))

end
#print axioms guard_measurable
end InvariantsUniversality.Deletion.EquationalGroups.Blocks
end


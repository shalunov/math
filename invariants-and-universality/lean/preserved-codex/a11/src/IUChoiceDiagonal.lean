import IUGHAna
import IUIndex

/-! A diagonal well-foundedness test for all Borel selectors. The
selector code is a sequence of Borel codes, one for each output digit.
No evaluation on invalid codes is used to infer a selector. -/

open Set MeasureTheory GH
namespace IUA11.Choice
set_option synthInstance.maxSize 4096

private theorem eval_var {X : Type} [MeasurableSpace X] [StandardBorelSpace X]
    {f : X → Code} {g : X → Par} {u : X → Bool}
    (hf : Measurable f) (hg : Measurable g) (hu : Measurable u) :
    AP (fun x => Eval Par (f x) (g x) (u x)) :=
  (AP.some (fun b : Bool =>
    (AP.ofSet (measurableSet_eq_fun hu (measurable_const (a := b)))).and
      (AP.evaluation Par hf hg b))).congr fun _ => by simp

theorem diagonal {Y Z : Type} [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y]
    [TopologicalSpace Z] [PolishSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (Q : Z → Set Y) (d : Z → Par) (hd : Measurable d)
    (hQ : AP (fun p : Z × Y => p.2 ∉ Q p.1)) :
    ∃ P : Z → Reln, (∀ i j, MeasurableSet {z | P z i j}) ∧
      (∀ z, WellFounded (P z) → (Q z).Nonempty) ∧
      ∀ g : Par → Y, Measurable g → ∃ s, ∀ z, d z = s → g s ∈ Q z → WellFounded (P z) := by
  have := par_large
  have : Uncountable (ℕ → Code) := Function.Injective.uncountable
    (f := fun p : Par => fun n (_ : List ℕ) => p n)
    (fun _ _ h => funext fun n => congrFun (congrFun h n) [])
  have : Uncountable (Y × Par) := Function.Injective.uncountable
    (f := Prod.mk (Classical.arbitrary Y)) (fun _ _ h => congrArg Prod.snd h)
  let e : Par ≃ᵐ (ℕ → Code) :=
    PolishSpace.measurableEquivOfNotCountable not_countable not_countable
  let b : (Y × Par) ≃ᵐ (ℕ → Bool) :=
    PolishSpace.measurableEquivNatBoolOfNotCountable not_countable
  let bad (z : Z) := (∃ n, ¬ Valid (e (d z) n)) ∨ ∃ w : ℕ → Bool,
    (∀ n, Eval Par (e (d z) n) (d z) (w n)) ∧ (b.symm w).1 ∉ Q z
  have me (n : ℕ) : Measurable (fun z => e (d z) n) :=
    (measurable_pi_apply _).comp (e.measurable.comp hd)
  have hb : AP bad := by
    unfold bad
    apply AP.or
    · exact AP.some fun n => AP.invalid (me n)
    apply AP.ex
    apply AP.and
    · apply AP.all
      intro n
      exact eval_var ((me n).comp measurable_fst) (hd.comp measurable_fst)
        ((measurable_pi_apply n).comp measurable_snd)
    · exact hQ.pre (measurable_fst.prodMk (b.symm.measurable.comp measurable_snd).fst)
  obtain ⟨P,mP,hP⟩ := coanalytic_rel (A := {z | bad z}ᶜ)
    (by rw [compl_compl]; exact hb.analytic)
  refine ⟨P,mP,?_,?_⟩
  · intro z hw
    have hn : ¬bad z := (hP z).mpr hw
    have hv (n) : Valid (e (d z) n) := by_contra fun h => hn (.inl ⟨n,h⟩)
    have ht (n) : ∃ r, Eval Par (e (d z) n) (d z) r := by
      by_cases h : d z ∈ read Par (e (d z) n)
      · exact ⟨true,(eval_true (hv n)).mpr h⟩
      · exact ⟨false,(eval_false (hv n)).mpr h⟩
    choose w hw' using ht
    exact ⟨(b.symm w).1,by_contra fun h => hn (.inr ⟨w,hw',h⟩)⟩
  · intro g mg
    let f (s : Par) := b (g s,0)
    have mf : Measurable f := b.measurable.comp (mg.prodMk measurable_const)
    choose c hv hc using fun n => codeExists
      (measurableSet_eq_fun ((measurable_pi_apply n).comp mf) (measurable_const (a := true)))
    let s := e.symm c
    have es : e s = c := e.apply_symm_apply _
    refine ⟨s,fun z hz hg => (hP z).mp ?_⟩
    change ¬ bad z
    unfold bad
    rw [hz,es]
    rintro (⟨n,hn⟩|⟨w,hw,hn⟩)
    · exact hn (hv n)
    have he : w = f s := by
      funext n
      specialize hw n
      cases he : w n with
      | true =>
        rw [he,eval_true (hv n),hc] at hw
        exact Eq.symm hw
      | false =>
        rw [he,eval_false (hv n),hc] at hw
        exact Eq.symm (Bool.eq_false_iff.mpr hw)
    rw [he] at hn
    exact hn (by simpa [f] using hg)

end IUA11.Choice

import BHNormalize
import BParam
import BHPushBorel

/-! Normalize polynomial names on finite real block tuples. Each product
is read on the concatenated tuple before taking its two coordinates. -/
namespace Blocks.System

variable {k I : Type} [Field k] [Countable k] {lie : Bool}
    {T : Set (Term k × Term k)} {n : ℕ}
    {P : I → Sheet k (ℕ → k) ℝ ℕ} (A : System P lie T n)

theorem word_charts
    (eq : ∀ {m l} (x : A.Words m) (y : A.Words l),
      MeasurableSet {p : Params m × Params l | A.valQ p.1 x = A.valQ p.2 y}) :
    ∃ _ : MeasurableSpace (A.E.V ⧸ A.K), StandardBorelSpace (A.E.V ⧸ A.K) ∧
      (∀ {m} (x : A.Words m), Measurable (fun v => A.valQ v x)) ∧
      (∀ {Z : Type} [MeasurableSpace Z] (f : (A.E.V ⧸ A.K) × (A.E.V ⧸ A.K) → Z),
        (∀ {m l} (x : A.Words m) (y : A.Words l),
          Measurable (fun p : Params m × Params l => f (A.valQ p.1 x,A.valQ p.2 y))) →
          Measurable f) := by
  have enum (m : ℕ) : ∃ e : ℕ → A.Words m, Function.Surjective e := by
    let _ := A.count_words m
    exact exists_surjective_nat _
  choose e he using enum
  let c := fun m (v : Params m) j => A.valQ v (e m j)
  have onto (x : A.E.V ⧸ A.K) : ∃ m v j, c m v j = x := by
    obtain ⟨x,rfl⟩ := A.K.mkQ_surjective x
    obtain ⟨m,v,y,rfl⟩ := A.eval_onto x
    obtain ⟨i,rfl⟩ := he m y
    exact ⟨m,v,i,rfl⟩
  have hi : Names.Inter c := by
    intro x m v j l w i h h'
    obtain ⟨r,u,z,hz,hs⟩ := A.inter v (e m j) w (e l i) (h.trans h'.symm)
    obtain ⟨a,rfl⟩ := he r z
    exact ⟨r,u,a,hz.trans h,hs⟩
  have hr : Names.Recode c := by
    intro m v j l w h
    obtain ⟨z,hz⟩ := A.recode v (e m j) w h
    obtain ⟨a,rfl⟩ := he l z
    exact ⟨a,hz⟩
  obtain ⟨d,hs,meas,pair⟩ := quotient_borel c onto (fun m l i j => eq (e m i) (e l j)) hi hr
  refine ⟨d,hs,?_,?_⟩
  · intro m x
    obtain ⟨i,rfl⟩ := he m x
    exact meas m i
  · intro Z _ f hf
    exact pair f (fun m l i j => hf (e m i) (e l j))

variable [MeasurableSpace k]

theorem regular_quotient (φ : A.E.V →ₗ[k] (ℕ → k))
    (eq : ∀ {m l} (x : A.Words m) (y : A.Words l),
      MeasurableSet {p : Params m × Params l | A.valQ p.1 x = A.valQ p.2 y})
    (val : ∀ {m} (x : A.Words m), Measurable (fun v => φ (A.atV v x))) :
    ∃ _ : MeasurableSpace (A.E.V ⧸ A.K), RegularBase A.K A.ann φ := by
  obtain ⟨d,hs,meas,pair⟩ := A.word_charts eq
  let Q := A.E.V ⧸ A.K
  have unary (f : Q → Q) (hf : ∀ {m} (x : A.Words m), Measurable (fun v => f (A.valQ v x))) :
      Measurable f := by
    have h : Measurable (fun p : Q × Q => f p.1) :=
      pair _ (fun x _ => (hf x).comp measurable_fst)
    exact h.comp (measurable_id.prodMk measurable_id)
  refine ⟨d,hs,pair _ ?_,unary _ ?_,fun r => unary _ ?_,pair _ ?_⟩
  · intro m l x y
    obtain ⟨a,b,h⟩ := A.append_words x y
    convert (meas (a+b)).comp (append_measurable (m := m) (l := l)) using 1
    funext p
    simp only [Function.comp_apply,valQ,map_add,(h p.1 p.2).1,(h p.1 p.2).2]
  · intro m x
    simpa only [valQ,map_neg] using meas (-x)
  · intro m x
    simpa only [valQ,map_smul] using meas (r • x)
  · intro m l x y
    obtain ⟨a,b,h⟩ := A.append_words x y
    let z := A.vmul _ a b
    convert ((meas z).prodMk (val z)).comp (append_measurable (m := m) (l := l)) using 1
    funext p
    simp only [Function.comp_apply,valQ,lifted_mk,z,atV_mul,(h p.1 p.2).1,(h p.1 p.2).2]
    rfl

end Blocks.System

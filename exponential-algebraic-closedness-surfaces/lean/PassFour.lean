module
public import LocalLift
@[expose] public section
noncomputable section
open Set Metric Filter Topology
namespace EAC.ResultI

variable {n : ℕ} {V : Set (Point n)} {R : Point n → Prop}

/-- If a terminal request really fails, each late center of every
scaled window lies in a relative open set devoid of regular tests. -/
theorem inaccessible (h : ¬Served V R) (W : Window V R) :
    ∀ᶠ j in atTop, ∀ᶠ p in 𝓝[V] (W.v j), ¬ GoodRegular V p := by
  have hn : ¬ ∃ᶠ j in atTop, ∃ᶠ p in 𝓝[V] (W.v j), GoodRegular V p :=
    fun he => h (W.lift he)
  simpa only [not_frequently] using hn

/-- Terminal alternatives for this proof route. They are consequences
of a counterexample. No proof of their impossibility is built in. -/
inductive Residual (V : Set (Point n)) (R : Point n → Prop)
    (f : (Coord n → ℂ) → ℂ) : Prop
  | curve (e : AddDim V 1)
      (block : ¬Modeled V ∨ Abundant V (Excluded R f))
      (root : (∀ p, R p) → ¬Modeled V)
  | relative {k : ℕ} {A : Rows k n} (e : AddDim V 2) (hl : Low V) (hm : Maximal V A)
      (hV : Hyp (imageClosure V A)) (hF : Fold (imageClosure V A))
      (hC : AddDim (imageClosure V A) 1)
      (lo : AtLeast V (joint A) (k+1)) (hi : ¬ AtLeast V (joint A) (k+2))
      (block : RelativeBlock V A R f)
      (root : (∀ p, R p) → Modeled (imageClosure V A) →
        Abundant (imageClosure V A) (fun p => ¬Modeled (above V A p)))
  | strict (e : AddDim V 2) (st : Strict V) (hr : SelectorRanks V)
      (block : ∀ W : Window V R, ∀ᶠ j in atTop, ∀ᶠ p in 𝓝[V] (W.v j), ¬ GoodRegular V p)

/-- Unconditional localization, using the pass-three slicing and tight
descent. This theorem has the negation of the full target as its input. -/
theorem counterexample (h : ¬Target) :
    ∃ n, 0 < n ∧ ∃ V : Set (Point n), Hyp V ∧ Fold V ∧
      ∃ R, Request V R ∧ ¬Served V R ∧ ∃ f, Principal V R f ∧ Residual V R f := by
  obtain ⟨n,hn,W,hw,hf,b,R,req,⟨f,hpr⟩,hno⟩ := failure_iff.mp h
  have bad (hr : ∀ p, R p) : ¬Hit W := fun ⟨x,hx⟩ => hno ⟨x,hx,hr _⟩
  refine ⟨n,hn,W,hw,hf,R,req,hno,f,hpr,?_⟩
  cases b with
  | curve e =>
    refine .curve e ?_ fun hr => root_curve_gap (bad hr)
    by_cases hm : Modeled W
    · exact Or.inr (abundant_of_all hm (excluded_all hpr hno))
    · exact Or.inl hm
  | @relative k A e hl hm hv hd he lo hi =>
    exact .relative e hl hm hv hd he lo hi (relative_block A hpr hno)
      fun hr => root_relative_gap A (bad hr)
  | strict e hs =>
    exact .strict e hs (selector_ranks ⟨hw,hf,e⟩ hs) (inaccessible hno)
end EAC.ResultI
end

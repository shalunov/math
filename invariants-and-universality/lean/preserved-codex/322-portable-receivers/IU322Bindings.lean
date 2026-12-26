import IU322Receiver

/-! The remaining bindings at the printed carriers. No upstream copy
existence theorem is postulated here. -/
open Function Set IU321
open scoped Classical IU321
noncomputable section
namespace IU322

/-- For any proposed t, compose with the actual padding before taking the
unary list. The hypotheses following he are data for just this list on e. -/
theorem padded_no_collapse (t : X ↪ X) (L : ENum → ENum) (hL : Measurable L)
    (ok : ∀ a (x : X), (denote a).1 = x.1 → (denote (L a)).1 = (t x).1)
    (e : Xh ↪ X) (hl : BorelLift e) (he : PreservesShapes e)
    (fin : ∀ w, (∃ x : Xh, w ∈ (t (padding (inclusion (e x)))).1) →
      (supportOf (e.trans (inclusion.trans (padding.trans t))) w).Finite)
    (locality : ∀ (w : CE.C) (x y : Xh), w ∈ (t (padding (inclusion (e x)))).1 →
      (∀ r ∈ supportOf (e.trans (inclusion.trans (padding.trans t))) w, r ∈ x.1 ↔ r ∈ y.1) →
      w ∈ (t (padding (inclusion (e y)))).1)
    (rich : (∃ a b, (t (padding (inclusion (e a)))).1 ≠ (t (padding (inclusion (e b)))).1) →
      ∀ d, (labels (e.trans (inclusion.trans (padding.trans t))) d).Infinite) :
    BorelLift (e.trans (inclusion.trans (padding.trans t))) ∧
    PreservesShapes (e.trans (inclusion.trans (padding.trans t))) ∧
    ∀ r s : Rule,
    ((∀ a c : Pairs X, output r (mapPair t a) = output r (mapPair t c) ↔
      output s (mapPair t a) = output s (mapPair t c)) → r = s) ∧
    ((∀ a c : Pairs X, output r (mapPair t a) = output r (mapPair t c) ↔
      output s a = output s c) → r = s) := by
  obtain ⟨lift,shape,sep⟩ := arbitrary_domain (padding.trans t) (padded_input t L hL ok).1
    e hl he fin locality rich
  exact ⟨lift,shape,fun r s => ⟨(sep r s).1 ∘ (padded_comparison t r s).1,
    (sep r s).2 ∘ (padded_comparison t r s).2⟩⟩

/-- If the further injection itself is on countable parameters, padding
its output faithfully preserves every proposed identification. -/
theorem parameter_comparison (t : Xh ↪ Xh) (L : ENum → ENum) (hL : Measurable L)
    (ok : ∀ a, denote (L a) = t (denote a)) :
    BorelLift (t.trans padding) ∧ ∀ r (a b : Pairs Xh),
    output r (mapPair (t.trans padding) a) = output r (mapPair (t.trans padding) b) ↔
      unorderedKey r (mapPair t a) = unorderedKey r (mapPair t b) := by
  obtain ⟨K,hK,k⟩ := padding_lift
  refine ⟨⟨K ∘ L,hK.comp hL,fun a => ?_⟩,fun r a b => ?_⟩
  · rw [comp_apply,k,ok]
    rfl
  · rw [← pair_comp,← pair_comp]
    exact output_on_copy r padding_shapes _ _

/-- The ZFC receiver shares the ordinal copy with every realization.
The printed ordinal producer is still an explicit input. -/
theorem ordinary_on_one_copy {Y : Type*} (ord : OrdinalCopy.{0,0}) (F : Pairs X → Y)
    (hf : MixedBorel arity (fun _ p => F (pair p))) :
    ∃ e : Xh ↪ X, BorelLift e ∧ PreservesShapes e ∧
      (∃! r : Rule, ∀ a b : Pairs Xh,
        F (mapPair e a) = F (mapPair e b) ↔ unorderedKey r a = unorderedKey r b) ∧
      Nat.card Rule = 15 ∧ ∀ r, MixedBorel arity (fun _ p => output r (pair p)) ∧
        ∀ a b, output r (mapPair e a) = output r (mapPair e b) ↔
          unorderedKey r a = unorderedKey r b := by
  obtain ⟨e,l,h,k⟩ := fifteen_from_ordinalCopy ord F hf
  obtain ⟨n,_,_,m,d,_⟩ := all_occur
  exact ⟨e,l,h,k,n,fun r => ⟨m r,d r e h⟩⟩

namespace Internal
open IU823FO IU16410
universe u
variable (M : Model.{u})

/-- Actual subsets of a fixed standard arity in the membership model. -/
def finiteCode {ι : Type} [Finite ι] (label : ι ↪ ℕ) (U : Set ι) :=
  (finite_set M _ ((Set.toFinite U).image (num M ∘ label))).choose

theorem code_mem {ι : Type} [Finite ι] (label : ι ↪ ℕ) (U : Set ι) (w : M.obj) :
    M.mem w (finiteCode M label U) ↔ ∃ i ∈ U, num M (label i) = w :=
  (finite_set M _ ((Set.toFinite U).image (num M ∘ label))).choose_spec w

theorem code_inj {ι : Type} [Finite ι] (label : ι ↪ ℕ) :
    Injective (finiteCode M label) := by
  intro U V eq
  ext i
  have e : M.mem (num M (label i)) (finiteCode M label U) ↔
      M.mem (num M (label i)) (finiteCode M label V) := by rw [eq]
  simpa [code_mem,(num_inj M).eq_iff,label.injective.eq_iff] using e

def shapeCode {ι : Type} [Finite ι] (label : ι ↪ ℕ) (t : ι → M.obj) :=
  (finite_set M _ ((Set.toFinite (closed M t)).image (finiteCode M label))).choose

theorem shape_mem {ι : Type} [Finite ι] (label : ι ↪ ℕ) (t : ι → M.obj) (w : M.obj) :
    M.mem w (shapeCode M label t) ↔ ∃ U ∈ closed M t, finiteCode M label U = w :=
  (finite_set M _ ((Set.toFinite (closed M t)).image (finiteCode M label))).choose_spec w

theorem shape_eq {ι : Type} [Finite ι] (label : ι ↪ ℕ) (t s : ι → M.obj) :
    shapeCode M label t = shapeCode M label s ↔ closed M t = closed M s := by
  constructor
  · intro e
    ext U
    have h : M.mem (finiteCode M label U) (shapeCode M label t) ↔
        M.mem (finiteCode M label U) (shapeCode M label s) := by rw [e]
    simpa [shape_mem,(code_inj M label).eq_iff] using h
  · intro e
    exact M.ext _ _ fun w => by rw [shape_mem,shape_mem,e]

def fourLabels : J ↪ ℕ where
  toFun := Sum.elim Fin.val (fun i => i.val + 2)
  inj' := by
    rintro (a|a) (b|b) <;> simp only [Sum.elim_inl,Sum.elim_inr,
      Sum.inl.injEq,Sum.inr.injEq] <;> omega

/-- Application on the same e, for an actual internal map g with no
regularity restriction. The premise is the equality test on the
four-coordinate shape codes, with repetitions across the two sides. -/
theorem model_on_one_copy (e g : M.obj) (he : injection M e (hat M) (space M))
    (hg : On M g (pairs M (space M)) (IU823FO.read M g))
    (sh : ∀ t : J → M.obj, (∀ i, Small M (t i)) →
      shapeCode M fourLabels (IU823FO.read M e ∘ t) = shapeCode M fourLabels t)
    (mixed : ∀ x y u v, Legal M x → Legal M y → Legal M u → Legal M v →
      shapeCode M fourLabels (joint M x y) = shapeCode M fourLabels (joint M u v) →
      (answer M e g x = answer M e g y ↔ answer M e g u = answer M e g v)) :
    (∃ G, On M G (pairs M (hat M)) (IU823FO.read M g ∘ onPair M e)) ∧
    (∃! r : Rule, ∀ p q, M.mem p (pairs M (hat M)) → M.mem q (pairs M (hat M)) →
      (IU823FO.read M g (onPair M e p) = IU823FO.read M g (onPair M e q) ↔
        actual M r p = actual M r q)) ∧
    ∀ r, ∃ f, On M f (pairs M (space M)) (actual M r) ∧
      ∃! s : Rule, ∀ p q, M.mem p (pairs M (hat M)) → M.mem q (pairs M (hat M)) →
        (IU823FO.read M f (onPair M e p) = IU823FO.read M f (onPair M e q) ↔
          actual M s p = actual M s q) := by
  obtain ⟨_,G,hG,_⟩ := graph_composition M e g _ _ he hg
  exact ⟨⟨G,hG⟩,classify_literal M e g (fun x y u v a b c d h =>
    mixed x y u v a b c d ((shape_eq M fourLabels _ _).mpr h)),
    all_on_copy M e he (fun _ h => (shape_eq M fourLabels _ _).mp (sh _ h))⟩

end Internal
end IU322

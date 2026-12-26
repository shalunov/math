import GroupUniversality
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Rat.Encodable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.SetTheory.Cardinal.Finsupp
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Module.Shrink
import Mathlib.SetTheory.Cardinal.Ordinal
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Normed.Module.Seminorm.Basic
import Mathlib.Analysis.Normed.Group.SeparationQuotient
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Topology.Instances.RealVectorSpace

/-!
# The ordinary positive Banach clause of §17.9.6(b)

The endpoint is `ClarksonHost.exists_real_banach_host`. The definitions
`RealClarkson` and `Clarkson` use the printed midpoint inequality, respectively
over real and rational scalars. Throughout, p is a real number greater than 2.

Text: shalunov/math at 6fcbf322f7427c66d562949b1380a8b2cf5c36c9,
invariants-and-universality/Source/Boundary-of-Universality.tex,
lines 5731–5735 and 5803–5833, with the model argument at 5600–5627.

The unchanged GroupUniversality module comes from shalunov/math
at 5a85ee0f9bf56b034a0bec8ce13534fd9b281432. Only its model-theoretic
construction is used. Lean 4.35.0 with Mathlib
56a005855ea17e0b0958f73ec801ae140b0a1679.
-/

section BaseProof

namespace ClarksonHost

/-- The four norms of the printed Clarkson law, with rational halving. -/
def Clarkson (p : ℝ) (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℚ E] : Prop :=
  ∀ x y : E, ‖(1 / 2 : ℚ) • (x+y)‖ ^ p + ‖(1 / 2 : ℚ) • (x-y)‖ ^ p ≤
    (‖x‖ ^ p + ‖y‖ ^ p) / 2

end ClarksonHost

end BaseProof

section DenseProof

/-! The printed inequality and reduction to dense rational subspaces. -/

namespace ClarksonHost

open Cardinal

universe u

/-- The real Clarkson inequality as printed, with each vector halved over ℝ. -/
def RealClarkson (p : ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∀ x y : E, ‖(1 / 2 : ℝ) • (x+y)‖ ^ p + ‖(1 / 2 : ℝ) • (x-y)‖ ^ p ≤
    (‖x‖ ^ p + ‖y‖ ^ p) / 2

theorem clarkson_iff_real {p : ℝ} (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℚ E] [NormedSpace ℝ E] : Clarkson p E ↔ RealClarkson p E := by
  simp only [Clarkson, RealClarkson, ← Rat.cast_smul_eq_qsmul ℝ, Rat.cast_div, Rat.cast_one,
    Rat.cast_ofNat]

/-- The span of a small dense set stays small because a rational linear
combination uses only a finitely supported family of rational coefficients. -/
theorem dense_rat {G : Type u} [NormedAddCommGroup G] [NormedSpace ℚ G]
    {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (h : ∃ S : Set G, Dense S ∧ #↥S ≤ κ) :
    ∃ D : Submodule ℚ G, Dense (D : Set G) ∧ #↥D ≤ κ := by
  obtain ⟨s, hd, hc⟩ := h
  let : Nonempty s := hd.nonempty.to_subtype
  refine ⟨Submodule.span ℚ s, hd.mono Submodule.subset_span, ?_⟩
  rw [Finsupp.span_eq_range_linearCombination]
  refine (mk_le_of_surjective (LinearMap.surjective_rangeRestrict _)).trans ?_
  rw [mk_finsupp_lift_of_infinite']
  exact max_le (by simpa using hc) ((lift_le_aleph0.mpr mk_le_aleph0).trans hκ.le)

end ClarksonHost

end DenseProof

section SumProof

/-! The finite-support rational ℓᵖ sum used before elementary transfer. -/

namespace ClarksonHost

universe u v

variable {J : Type v} (E : J → Type u)
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace ℚ (E j)] {p : ℝ}

/-- Sum the inequalities for the four norm powers, using the same exponent
on every coordinate. No completeness of the summands is required. -/
theorem clarkson_lp (hp : 2 < p) (h : ∀ j, Clarkson p (E j))
    [Fact (1 ≤ ENNReal.ofReal p)] : Clarkson p (lp E (ENNReal.ofReal p)) := by
  have hp₀ : 0 < p := zero_lt_two.trans hp
  have het := ENNReal.toReal_ofReal hp₀.le
  have H (f : lp E (ENNReal.ofReal p)) :
      HasSum (fun j => ‖f j‖ ^ p) (‖f‖ ^ p) := by
    simpa only [het] using lp.hasSum_norm (hp₀.trans_eq het.symm) f
  intro x y
  refine hasSum_le ?_
    ((H ((1 / 2 : ℚ) • (x + y))).add (H ((1 / 2 : ℚ) • (x - y))))
    (((H x).add (H y)).div_const 2)
  exact fun j => h j (x j) (y j)

/-- The predicate `Memℓp f 0` means precisely finite support by
`memℓp_zero_iff`. The norm comes from the ambient ℓᵖ space. -/
def finiteSupport (q : ENNReal) : Submodule ℚ (lp E q) where
  carrier := {f | Memℓp f 0}
  zero_mem' := zero_memℓp
  add_mem' := fun hx hy => Memℓp.add hx hy
  smul_mem' := fun c _ hx => Memℓp.const_smul hx c

/-- A single rational normed sum containing each of the given spaces
isometrically by insertion in its coordinate. -/
theorem exists_sum (hp : 2 < p) (h : ∀ j, Clarkson p (E j)) :
    ∃ (A : Type (max u v)) (_ : NormedAddCommGroup A) (_ : NormedSpace ℚ A),
      Clarkson p A ∧ ∀ j, Nonempty (E j →ₗᵢ[ℚ] A) := by
  classical
  let q := ENNReal.ofReal p
  have hq : 1 ≤ q := ENNReal.one_le_ofReal.mpr (one_lt_two.trans hp).le
  have : Fact (1 ≤ q) := ⟨hq⟩
  let S := finiteSupport E q
  refine ⟨S, inferInstance, inferInstance, ?_, ?_⟩
  · exact fun x y => clarkson_lp E hp h x.val y.val
  · intro j
    let m : E j →ₗ[ℚ] lp E q := lp.lsingle q j
    have hm (x : E j) : m x ∈ S := lp.memℓp (lp.single (E := E) 0 j x)
    exact ⟨⟨m.codRestrict S hm, fun x => lp.norm_single (zero_lt_one.trans_le hq) j x⟩⟩

end ClarksonHost

end SumProof

section SmallProof

/-! Universe changes for the sum over spaces and the small rational host. -/

namespace ClarksonHost

open Cardinal

universe u

/-- Lifting the bound to index all guests does not change the hypothesis.
Every cardinal below a lifted cardinal itself comes from the smaller universe. -/
theorem lift_pow {κ : Cardinal.{u}} (h : (2 : Cardinal) ^< κ = κ) :
    (2 : Cardinal) ^< Cardinal.lift.{u+1} κ = Cardinal.lift.{u+1} κ := by
  have hle : (2 : Cardinal) ^< Cardinal.lift.{u+1} κ ≤ Cardinal.lift.{u+1} κ := by
    refine powerlt_le.mpr fun x hx => ?_
    obtain ⟨a, ha, rfl⟩ := lt_lift_iff.mp hx
    simpa only [lift_power, lift_ofNat] using
      lift_le.{u+1}.mpr ((le_powerlt 2 ha).trans_eq h)
  obtain ⟨b, hb, he⟩ := le_lift_iff.mp hle
  rw [← he, lift_inj]
  refine le_antisymm hb (h ▸ ?_ : κ ≤ b)
  refine powerlt_le.mpr fun a ha => ?_
  rw [← lift_le.{u+1}, lift_power, lift_ofNat, he]
  exact le_powerlt 2 (lift_lt.mpr ha)

/-- Transfer the normed rational space to a type in the original universe.
The isometry in the conclusion allows every guest embedding to be postcomposed. -/
theorem shrink_prehost {p : ℝ} {κ : Cardinal.{u}} (E : Type (u+1))
    [NormedAddCommGroup E] [NormedSpace ℚ E] (h : Clarkson p E)
    (hE : #E ≤ Cardinal.lift.{u+1} κ) :
    ∃ (A : Type u) (_ : NormedAddCommGroup A) (_ : NormedSpace ℚ A),
      Clarkson p A ∧ #A ≤ κ ∧ Nonempty (E →ₗᵢ[ℚ] A) := by
  have : Small.{u} E := small_of_lift_mk_le_lift (c := κ) (by
    rw [← lift_umax, lift_id]
    exact hE)
  let e : Shrink.{u} E ≃ₗ[ℚ] E :=
    (Shrink.addEquiv (α := E) : Shrink.{u} E ≃+ E).linearEquiv ℚ
  have hn (x : Shrink.{u} E) : ‖e x‖ = ‖x‖ := rfl
  refine ⟨Shrink.{u} E, inferInstance, inferInstance, ?_, ?_, ?_⟩
  · intro x y
    simp only [← hn, map_smul, map_add, map_sub]
    exact h (e x) (e y)
  · rw [← lift_le.{u+1}, lift_mk_shrink'']
    exact hE
  · refine ⟨⟨e.symm.toLinearMap, fun x => ?_⟩⟩
    change ‖e.symm x‖ = ‖x‖
    rw [← hn, e.apply_symm_apply]

end ClarksonHost

end SmallProof

section TransferProof

/-!
Rational norm diagrams for the ordinary Banach host in §17.9.6(b).

The approximants are maps from a single universal model into the original
sum. Every finite conjunction of true formulas (including negative ball
tests) has a solution there. The resulting proper filter lets us impose
all the bounds needed in any given finite calculation simultaneously.
-/

open FirstOrder FirstOrder.Language Cardinal Filter
open scoped FirstOrder Cardinal

namespace ClarksonHost

universe u v

namespace RationalDiagram

inductive Op : ℕ → Type u where
  | add : Op 2
  | smul : ℚ → Op 1

inductive Test : ℕ → Type u where
  | ball : ℚ → Test 1

abbrev lang : Language.{u,u} := ⟨Op, Test⟩

theorem countableLang : lang.{u}.card ≤ ℵ₀ := by
  let code : (Σ n, Op.{u} n) → Option ℚ := fun ⟨_, op⟩ => match op with
    | .add => none
    | .smul q => some q
  let rad : (Σ n, Test.{u} n) → ℚ := fun ⟨_, t⟩ => match t with
    | .ball q => q
  have h₁ : Countable (Σ n, Op.{u} n) := by
    refine Function.Injective.countable (f := code) ?_
    rintro ⟨_, a⟩ ⟨_, b⟩ h
    cases a <;> cases b <;> simp_all [code]
  have h₂ : Countable (Σ n, Test.{u} n) := by
    refine Function.Injective.countable (f := rad) ?_
    rintro ⟨_, a⟩ ⟨_, b⟩ h
    cases a
    cases b
    simp_all [rad]
  rw [Language.card_eq_card_functions_add_card_relations]
  simp only [Cardinal.lift_id, ← Cardinal.mk_sigma]
  change #(Σ n, Op.{u} n) + #(Σ n, Test.{u} n) ≤ ℵ₀
  exact (add_le_add Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0).trans_eq
    Cardinal.aleph0_add_aleph0

@[instance_reducible]
def normStructure (A : Type u) [NormedAddCommGroup A] [NormedSpace ℚ A] :
    lang.{u}.Structure A where
  funMap := fun {_} f x => match f with
    | .add => x 0 + x 1
    | .smul q => q • x 0
  RelMap := fun {_} r x => match r with
    | .ball q => ‖x 0‖ < (q : ℝ)

variable {M : Type u} [lang.{u}.Structure M]

def add (x y : M) : M := Structure.funMap (L := lang.{u}) Op.add ![x,y]

def sm (q : ℚ) (x : M) : M :=
  Structure.funMap (L := lang.{u}) (Op.smul q) (fun _ => x)

def ball (q : ℚ) (x : M) : Prop :=
  Structure.RelMap (L := lang.{u}) (Test.ball q) (fun _ => x)

section Diagram

variable (L : Language.{u,u}) (P A : Type u) [L.Structure P] [L.Structure A]

/-- Basic sets of assignments are defined by a single formula with
parameters named by the variables. Intersections use conjunction. -/
def assignments : Filter (P → A) where
  sets := {s | ∃ φ : L.Formula P, φ.Realize id ∧ ∀ g : P → A, φ.Realize g → g ∈ s}
  univ_sets := ⟨⊤, Formula.realize_top.mpr trivial, fun _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro _ _ ⟨φ, hφ, hs⟩ h
    exact ⟨φ, hφ, fun g hg => h (hs g hg)⟩
  inter_sets := by
    rintro _ _ ⟨φ, hφ, hs⟩ ⟨ψ, hψ, ht⟩
    refine ⟨φ ⊓ ψ, Formula.realize_inf.mpr ⟨hφ, hψ⟩, fun g hg => ?_⟩
    exact ⟨hs g (Formula.realize_inf.mp hg).1, ht g (Formula.realize_inf.mp hg).2⟩

theorem assignments_neBot [Nonempty A] [P ⊨ L.completeTheory A] :
    (assignments L P A).NeBot := by
  classical
  apply Filter.forall_mem_nonempty_iff_neBot.mp
  rintro s ⟨φ, hφ, hs⟩
  have hP : P ⊨ φ.exClosure := by
    refine (Formula.realize_exClosure φ).mpr ⟨fun i => i.val, ?_⟩
    exact (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
      (v := fun i => i.val) (xs := default) id (fun _ => rfl)).mpr hφ
  have hA : A ⊨ φ.exClosure := (realize_iff_of_model_completeTheory A P _).mp hP
  obtain ⟨v, hv⟩ := (Formula.realize_exClosure φ).mp hA
  let g : P → A := fun x => if h : x ∈ φ.freeVarFinset then v ⟨x, h⟩
    else Classical.choice (inferInstance : Nonempty A)
  refine ⟨g, hs g ?_⟩
  exact (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id)
    (v := v) (xs := default) g (fun i => by simp [g, i.property])).mp hv

theorem eventually_realize (φ : L.Formula P) :
    ∀ᶠ g in assignments L P A, φ.Realize g ↔ φ.Realize id := by
  by_cases h : φ.Realize id
  · exact ⟨φ, h, fun _ hg => iff_of_true hg h⟩
  · exact ⟨φ.not, Formula.realize_not.mpr h, fun _ hg => iff_of_false
      (Formula.realize_not.mp hg) h⟩

end Diagram

variable (A : Type u) [NormedAddCommGroup A] [NormedSpace ℚ A]

section
local instance : lang.{u}.Structure A := normStructure A

theorem eventually_add (x y : M) :
    ∀ᶠ g in assignments lang.{u} M A, g (add x y) = g x + g y := by
  let φ : lang.{u}.Formula M := (Term.var (add x y)).equal
    (.func Op.add (fun i => Term.var (![x,y] i)))
  filter_upwards [eventually_realize lang.{u} M A φ] with g hg
  exact Formula.realize_equal.mp (hg.mpr (Formula.realize_equal.mpr rfl))

theorem eventually_smul (q : ℚ) (x : M) :
    ∀ᶠ g in assignments lang.{u} M A, g (sm q x) = q • g x := by
  let φ : lang.{u}.Formula M := (Term.var (sm q x)).equal
    (.func (Op.smul q) (fun _ => Term.var x))
  filter_upwards [eventually_realize lang.{u} M A φ] with g hg
  exact Formula.realize_equal.mp (hg.mpr (Formula.realize_equal.mpr rfl))

theorem eventually_ball (q : ℚ) (x : M) :
    ∀ᶠ g in assignments lang.{u} M A, (‖g x‖ < (q : ℝ) ↔ ball q x) := by
  let φ : lang.{u}.Formula M := Relations.formula (L := lang.{u}) (Test.ball q)
    (fun _ => Term.var x)
  filter_upwards [eventually_realize lang.{u} M A φ] with g hg
  simp only [φ, Formula.realize_rel, Term.realize_var] at hg
  exact hg

end

end RationalDiagram

open RationalDiagram InvariantsUniversality.ModelHistory

/-- Choose the model and the common filter before considering any of
the small spaces. Both cardinal hypotheses are used at their stated strength. -/
theorem exists_transfer (A : Type u) [NormedAddCommGroup A] [NormedSpace ℚ A]
    {κ : Cardinal.{u}} (hκ : ℵ₀ < κ) (hpow : (2 : Cardinal) ^< κ = κ) :
    ∃ (M : Type u) (add : M → M → M) (sm : ℚ → M → M) (B : ℚ → M → Prop)
      (F : Filter (M → A)),
      Nonempty M ∧ #M ≤ κ ∧ F.NeBot ∧
      (∀ x y, ∀ᶠ g in F, g (add x y) = g x + g y) ∧
      (∀ q x, ∀ᶠ g in F, g (sm q x) = q • g x) ∧
      (∀ (q : ℚ) x, ∀ᶠ g in F, (‖g x‖ < (q : ℝ) ↔ B q x)) ∧
      ∀ (E : Type v) [NormedAddCommGroup E] [NormedSpace ℚ E],
        Cardinal.lift.{u} #E ≤ Cardinal.lift.{v} κ → (E →ₗᵢ[ℚ] A) →
        ∃ f : E → M, (∀ x y, f (x + y) = add (f x) (f y)) ∧
          (∀ q : ℚ, ∀ x, f (q • x) = sm q (f x)) ∧
          (∀ q x, B q (f x) ↔ ‖x‖ < (q : ℝ)) := by
  let L := lang.{u}
  let _ : L.Structure A := normStructure A
  have hL : L.card < κ := countableLang.trans_lt hκ
  obtain ⟨N, hN, hu⟩ := exists_elementarilyUniversal_model (L := L) A hκ hL hpow
  refine ⟨N, RationalDiagram.add, sm, ball, assignments L N A, inferInstance, hN,
    assignments_neBot L N A, eventually_add A, eventually_smul A, eventually_ball A, ?_⟩
  intro E _ _ hE e
  have hrange : #(Set.range e) ≤ κ :=
    Cardinal.lift_le.mp (Cardinal.mk_range_le_lift.trans hE)
  obtain ⟨S, hS, hcard⟩ := small_model_containing (L := L) hκ.le hL.le
    (Set.range e) hrange
  let f (x : E) : S := ⟨e x, hS ⟨x, rfl⟩⟩
  let _ : Nonempty S := ⟨f 0⟩
  let _ : S ⊨ L.completeTheory A :=
    (S.subtype.theory_model_iff (L.completeTheory A)).mpr inferInstance
  obtain ⟨j'⟩ := hu (Theory.ModelType.of (L.completeTheory A) S) hcard
  let j : S ↪ₑ[L] N := j'
  refine ⟨fun x => j (f x), ?_, ?_, ?_⟩
  · intro x y
    have hf : f (x + y) = RationalDiagram.add (f x) (f y) := by
      apply Subtype.ext
      exact map_add e x y
    refine (congrArg j hf).trans ((j.map_fun (Op.add : L.Functions 2) ![f x,f y]).trans ?_)
    unfold RationalDiagram.add
    congr 1
    funext i
    fin_cases i <;> rfl
  · intro q x
    have hf : f (q • x) = sm q (f x) := by
      apply Subtype.ext
      exact map_smul e q x
    exact (congrArg j hf).trans (j.map_fun (Op.smul q : L.Functions 1) (fun _ => f x))
  · intro q x
    have hb := j.map_rel (Test.ball q : L.Relations 1) (fun _ => f x)
    have hs := S.subtype.map_rel (Test.ball q : L.Relations 1) (fun _ => f x)
    change ball q (j (f x)) ↔ ‖x‖ < (q : ℝ)
    refine (hb.trans hs.symm).trans ?_
    change ‖e x‖ < (q : ℝ) ↔ ‖x‖ < (q : ℝ)
    rw [e.norm_map]

end ClarksonHost

end TransferProof

section WitnessProof

/-! Finite rational witnesses for strict failure of the printed inequality. -/

namespace ClarksonHost

/-- A nonnegative length admits a rational lower bound within any positive
tolerance. At zero we take zero, which needs no strict lower test. -/
private theorem lower_rat {a t : ℝ} (ha : 0 ≤ a) (ht : 0 < t) :
    ∃ i : ℚ, max 0 (a - t) ≤ (i : ℝ) ∧ ((i : ℝ) < a ∨ i = 0) := by
  rcases ha.eq_or_lt with rfl | ha'
  · refine ⟨0, ?_, Or.inr rfl⟩
    simp [ht.le]
  obtain ⟨i, hi, hi'⟩ := exists_rat_btwn (max_lt ha' (sub_lt_self a ht))
  exact ⟨i, hi.le, Or.inl hi'⟩

/-- If the law fails, bound each of the two midpoint norms from below and
each input norm from above by rationals that still give a strict violation. -/
theorem rational_witness {a b c d p : ℝ} (hp : 2 < p) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (h : (c ^ p + d ^ p) / 2 < a ^ p + b ^ p) :
    ∃ i j k l : ℚ, 0 ≤ (i : ℝ) ∧ 0 ≤ (j : ℝ) ∧
      ((i : ℝ) < a ∨ i = 0) ∧ ((j : ℝ) < b ∨ j = 0) ∧
      c < (k : ℝ) ∧ d < (l : ℝ) ∧
      ((k : ℝ)^p + (l : ℝ)^p) / 2 < (i : ℝ)^p + (j : ℝ)^p := by
  have hp₀ := (zero_lt_two.trans hp).le
  let up (t : ℝ) := ((c + t) ^ p + (d + t) ^ p) / 2
  let down (t : ℝ) := (max 0 (a - t)) ^ p + (max 0 (b - t)) ^ p
  have cup : Continuous up :=
    (((continuous_const.add continuous_id').rpow_const fun _ => Or.inr hp₀).add
      ((continuous_const.add continuous_id').rpow_const fun _ => Or.inr hp₀)).div_const 2
  have cdown : Continuous down :=
    ((continuous_const.max (continuous_const.sub continuous_id')).rpow_const
      fun _ => Or.inr hp₀).add
    ((continuous_const.max (continuous_const.sub continuous_id')).rpow_const
      fun _ => Or.inr hp₀)
  have hzero : up 0 < down 0 := by
    simpa only [up, down, add_zero, sub_zero, max_eq_right ha, max_eq_right hb] using h
  obtain ⟨t, ht, hgap⟩ := (cup.continuousAt.eventually_lt cdown.continuousAt hzero).exists_gt
  obtain ⟨i, hi, hi'⟩ := lower_rat ha ht
  obtain ⟨j, hj, hj'⟩ := lower_rat hb ht
  obtain ⟨k, hk, hk'⟩ := exists_rat_btwn (lt_add_of_pos_right c ht)
  obtain ⟨l, hl, hl'⟩ := exists_rat_btwn (lt_add_of_pos_right d ht)
  refine ⟨i, j, k, l, (le_max_left _ _).trans hi, (le_max_left _ _).trans hj,
    hi', hj', hk, hl, lt_of_le_of_lt ?_ (lt_of_lt_of_le hgap ?_)⟩
  · exact div_le_div_of_nonneg_right (add_le_add
      (Real.rpow_le_rpow (hc.trans hk.le) hk'.le hp₀)
      (Real.rpow_le_rpow (hd.trans hl.le) hl'.le hp₀)) zero_le_two
  · exact add_le_add (Real.rpow_le_rpow (le_max_left _ _) hi hp₀)
      (Real.rpow_le_rpow (le_max_left _ _) hj hp₀)

end ClarksonHost

end WitnessProof

section FinitePartProof

/-!
# Finite vectors and rational cuts

A point of the model is represented by its evaluation function on realizations
of finite diagrams. Addition and rational multiplication agree eventually.
Working with these functions makes the vector space laws pointwise. The
separation quotient identifies eventually equal representatives as well as
all differences of infinitesimal norm.
-/

noncomputable section
namespace ClarksonHost

open Filter Set Cardinal
open scoped Topology
universe u v

/-- Finite collections of operation equations and signed rational ball tests
are jointly realized in the original sum. -/
structure Diagram (A M : Type u) [NormedAddCommGroup A] [NormedSpace ℚ A] where
  add : M → M → M
  sm : ℚ → M → M
  ball : ℚ → M → Prop
  F : Filter (M → A)
  ne : F.NeBot
  plus : ∀ x y, ∀ᶠ g in F, g (add x y) = g x + g y
  scale : ∀ q x, ∀ᶠ g in F, g (sm q x) = q • g x
  test : ∀ (q : ℚ) x, ∀ᶠ g in F, (‖g x‖ < (q : ℝ) ↔ ball q x)

namespace Diagram
variable {A M : Type u} [NormedAddCommGroup A] [NormedSpace ℚ A]
variable [Nonempty M] (D : Diagram A M)

attribute [local instance] Diagram.ne

/-- The rational vector space of functions eventually represented by a model
point and eventually bounded in norm. -/
def finitePart : Submodule ℚ ((M → A) → A) where
  carrier := {f | (∃ x : M, f =ᶠ[D.F] fun g => g x) ∧
                  ∃ R : ℝ, ∀ᶠ g in D.F, ‖f g‖ ≤ R}
  zero_mem' := by
    obtain ⟨x⟩ := ‹Nonempty M›
    refine ⟨⟨D.sm 0 x, ?_⟩, 0, Eventually.of_forall fun _ => (norm_zero (E := A)).le⟩
    filter_upwards [D.scale 0 x] with g hg
    exact (hg.trans (zero_smul ℚ (g x))).symm
  add_mem' := by
    rintro f h ⟨⟨x, hx⟩, R, hR⟩ ⟨⟨y, hy⟩, S, hS⟩
    refine ⟨⟨D.add x y, ?_⟩, R + S, ?_⟩
    · filter_upwards [hx, hy, D.plus x y] with g h₁ h₂ h₃
      exact (congrArg₂ (· + ·) h₁ h₂).trans h₃.symm
    · filter_upwards [hR, hS] with g h₁ h₂
      exact (norm_add_le (f g) (h g)).trans (add_le_add h₁ h₂)
  smul_mem' := by
    rintro q f ⟨⟨x, hx⟩, R, hR⟩
    refine ⟨⟨D.sm q x, ?_⟩, ‖q‖ * R, ?_⟩
    · filter_upwards [hx, D.scale q x] with g h₁ h₂
      exact (congrArg (q • ·) h₁).trans h₂.symm
    · filter_upwards [hR] with g hg
      exact (norm_smul q (f g)).le.trans (mul_le_mul_of_nonneg_left hg (norm_nonneg q))

/-- Use a separate type so the topology comes from the cut seminorm,
independent of the product topology on all functions. -/
def Vectors : Type u := ↥D.finitePart

instance : AddCommGroup D.Vectors := inferInstanceAs (AddCommGroup D.finitePart)
instance : Module ℚ D.Vectors := inferInstanceAs (Module ℚ D.finitePart)

/-- Rational upper cut, viewed as a subset of the reals. -/
def cut (f : D.Vectors) : Set ℝ :=
  {r | ∃ q : ℚ, r = (q : ℝ) ∧ ∀ᶠ g in D.F, ‖f.val g‖ < (q : ℝ)}

theorem cut_nonempty (f : D.Vectors) : (D.cut f).Nonempty := by
  obtain ⟨R, hR⟩ := f.property.2
  obtain ⟨q, hq⟩ := exists_rat_gt R
  exact ⟨q, q, rfl, hR.mono fun _ h => lt_of_le_of_lt h hq⟩

theorem cut_bdd (f : D.Vectors) : BddBelow (D.cut f) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨q, rfl, hq⟩
  obtain ⟨g, hg⟩ := hq.exists
  exact (norm_nonneg _).trans hg.le

/-- Evaluation norms converge to the infimum of the cut. For a rational
strictly below the infimum, the corresponding ball test must be false. -/
theorem norm_tendsto (f : D.Vectors) :
    Tendsto (fun g => ‖f.val g‖) D.F (𝓝 (sInf (D.cut f))) := by
  obtain ⟨x, hx⟩ := f.property.1
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ha
    have hn : ¬D.ball q x := by
      intro h
      apply hq'.not_ge
      refine csInf_le (D.cut_bdd f) ⟨q, rfl, ?_⟩
      filter_upwards [hx, D.test q x] with g hg ht
      rw [hg]
      exact ht.mpr h
    filter_upwards [hx, D.test q x] with g hg ht
    rw [hg]
    exact hq.trans_le (le_of_not_gt (mt ht.mp hn))
  · obtain ⟨_, ⟨q, rfl, hq⟩, hqb⟩ := exists_lt_of_csInf_lt (D.cut_nonempty f) hb
    exact hq.mono fun _ hg => lt_trans hg hqb

def length : Seminorm ℚ D.Vectors := Seminorm.of (fun f => sInf (D.cut f))
  (fun f h => le_of_tendsto_of_tendsto' (D.norm_tendsto (f + h))
    ((D.norm_tendsto f).add (D.norm_tendsto h)) (fun g => norm_add_le (f.val g) (h.val g)))
  (fun q f => tendsto_nhds_unique (D.norm_tendsto (q • f))
    (((D.norm_tendsto f).const_mul ‖q‖).congr'
      (Eventually.of_forall fun g => (norm_smul q (f.val g)).symm)))

/-- These instances are used only on the submodule with its cut seminorm. -/
instance finiteGroup : SeminormedAddCommGroup D.Vectors :=
  D.length.toAddGroupSeminorm.toSeminormedAddCommGroup

instance finiteSpace : NormedSpace ℚ D.Vectors :=
  ⟨fun q f => (map_smul_eq_mul D.length q f).le⟩

theorem tendsto_length (f : D.Vectors) :
    Tendsto (fun g => ‖f.val g‖) D.F (𝓝 ‖f‖) := D.norm_tendsto f

/-- The separation quotient is exactly reduction modulo zero cut length. -/
theorem same_class (x y : D.Vectors) :
    SeparationQuotient.mk x = SeparationQuotient.mk y ↔ ‖x - y‖ = 0 := by
  rw [SeparationQuotient.mk_eq_mk, Metric.inseparable_iff, dist_eq_norm]

theorem mk_congr {x y : D.Vectors} (h : x.val =ᶠ[D.F] y.val) :
    SeparationQuotient.mk x = SeparationQuotient.mk y := by
  apply (D.same_class x y).mpr
  refine tendsto_nhds_unique (D.tendsto_length (x-y)) (tendsto_const_nhds.congr' ?_)
  filter_upwards [h] with g hg
  change (0 : ℝ) = ‖x.val g - y.val g‖
  rw [hg, sub_self, norm_zero]

/-- Although the space of functions is large, each quotient class can be
named by one point of the universal model. -/
theorem quotient_card : #(SeparationQuotient D.Vectors) ≤ #M := by
  have rep (z : SeparationQuotient D.Vectors) :
      ∃ (m : M) (x : D.Vectors), SeparationQuotient.mk x = z ∧
        x.val =ᶠ[D.F] fun g => g m := by
    obtain ⟨x, rfl⟩ := SeparationQuotient.surjective_mk z
    obtain ⟨m, hm⟩ := x.property.1
    exact ⟨m, x, rfl, hm⟩
  choose m x he hx using rep
  refine Cardinal.mk_le_of_injective (f := m) ?_
  intro z w h
  have hz := hx z
  rw [h] at hz
  exact (he z).symm.trans ((D.mk_congr (hz.trans (hx w).symm)).trans (he w))

private theorem lower_test (x : D.Vectors) (i : ℚ) (hi : (i : ℝ) < ‖x‖ ∨ i = 0) :
    ∀ᶠ g in D.F, (i : ℝ) ≤ ‖x.val g‖ := by
  rcases hi with h | rfl
  · exact ((tendsto_order.mp (D.tendsto_length x)).1 _ h).mono fun _ hg => hg.le
  · exact Eventually.of_forall fun g => by rw [Rat.cast_zero]; exact norm_nonneg _

/-- Realize all four rational bounds in a single assignment. This also works
when one of the two midpoint norms vanishes. -/
theorem finite_clarkson {p : ℝ} (hp : 2 < p) (hA : Clarkson p A) :
    Clarkson p D.Vectors := by
  intro x y
  by_contra! bad
  obtain ⟨i, j, k, l, hi, hj, ha, hb, hc, hd, gap⟩ :=
    rational_witness hp (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) bad
  have h₁ := D.lower_test _ i ha
  have h₂ := D.lower_test _ j hb
  have h₃ := (tendsto_order.mp (D.tendsto_length x)).2 _ hc
  have h₄ := (tendsto_order.mp (D.tendsto_length y)).2 _ hd
  obtain ⟨g, ⟨h₁g,h₂g⟩, h₃g,h₄g⟩ := ((h₁.and h₂).and (h₃.and h₄)).exists
  have hp₀ := (zero_lt_two.trans hp).le
  apply gap.not_ge
  exact (add_le_add (Real.rpow_le_rpow hi h₁g hp₀) (Real.rpow_le_rpow hj h₂g hp₀)).trans
    ((hA (x.val g) (y.val g)).trans
      (div_le_div_of_nonneg_right (add_le_add
        (Real.rpow_le_rpow (norm_nonneg _) h₃g.le hp₀)
        (Real.rpow_le_rpow (norm_nonneg _) h₄g.le hp₀)) zero_le_two))

theorem quotient_clarkson {p : ℝ} (hp : 2 < p) (hA : Clarkson p A) :
    Clarkson p (SeparationQuotient D.Vectors) := by
  intro x y
  obtain ⟨u, rfl⟩ := SeparationQuotient.surjective_mk x
  obtain ⟨v, rfl⟩ := SeparationQuotient.surjective_mk y
  simpa only [← SeparationQuotient.mk_add, ← SeparationQuotient.mk_sub,
    ← SeparationQuotient.mk_smul, SeparationQuotient.norm_mk] using
      D.finite_clarkson hp hA u v

omit [Nonempty M] in
/-- A real length is determined by the rational ball tests. -/
theorem standard_length (x : M) (r : ℝ)
    (hr : ∀ q, D.ball q x ↔ r < (q : ℝ)) :
    Tendsto (fun g : M → A => ‖g x‖) D.F (𝓝 r) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn ha
    filter_upwards [D.test q x] with g hg
    exact hq.trans_le (le_of_not_gt (mt (hg.trans (hr q)).mp hq'.not_gt))
  · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hb
    filter_upwards [D.test q x] with g hg
    exact ((hg.trans (hr q)).mpr hq).trans hq'

/-- A coordinate in the model has finite length, and its rational vector
operations hold after passage to the zero-length quotient. -/
theorem embed {E : Type v} [NormedAddCommGroup E] [NormedSpace ℚ E]
    (e : E → M) (he : ∀ x y, e (x + y) = D.add (e x) (e y))
    (hs : ∀ q : ℚ, ∀ x, e (q • x) = D.sm q (e x))
    (hb : ∀ q x, D.ball q (e x) ↔ ‖x‖ < (q : ℝ)) :
    Nonempty (E →ₗᵢ[ℚ] SeparationQuotient D.Vectors) := by
  have h (x : E) := D.standard_length (e x) ‖x‖ (fun q => hb q x)
  let v (x : E) : D.Vectors := ⟨fun g => g (e x), ⟨e x, EventuallyEq.rfl⟩,
    ‖x‖ + 1, ((tendsto_order.mp (h x)).2 _ (lt_add_one _)).mono fun _ hg => hg.le⟩
  refine ⟨{ toFun := fun x => SeparationQuotient.mk (v x)
            map_add' := ?_
            map_smul' := ?_
            norm_map' := ?_ }⟩
  · intro x y
    rw [← SeparationQuotient.mk_add]
    apply D.mk_congr
    change ∀ᶠ g in D.F, g (e (x + y)) = g (e x) + g (e y)
    rw [he]
    exact D.plus _ _
  · intro q x
    rw [← SeparationQuotient.mk_smul]
    apply D.mk_congr
    change ∀ᶠ g in D.F, g (e (q • x)) = q • g (e x)
    rw [hs]
    exact D.scale _ _
  · intro x
    change ‖SeparationQuotient.mk (v x)‖ = ‖x‖
    rw [SeparationQuotient.norm_mk]
    exact tendsto_nhds_unique (D.tendsto_length (v x)) (h x)

end Diagram
end ClarksonHost
end

end FinitePartProof

section RealExtensionProof

/-!
# From the rational quotient to a real Banach space

Mathlib's completion inherits the rational action. We extend each orbit map
along the dense inclusion ℚ → ℝ and verify the real module laws by density.
-/

noncomputable section

namespace ClarksonHost

open UniformSpace

section ScalarExtension

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℚ X]

private theorem dense_cast : DenseRange (Algebra.linearMap ℚ ℝ) :=
  Rat.isDenseEmbedding_coe_real.dense

private theorem orbit_bound (x : X) (q : ℚ) :
    ‖LinearMap.toSpanSingleton ℚ X x q‖ ≤ ‖x‖ * ‖Algebra.linearMap ℚ ℝ q‖ := by
  change ‖q • x‖ ≤ ‖x‖ * ‖(q : ℝ)‖
  rw [norm_smul, Rat.norm_cast_real, mul_comm]

variable [CompleteSpace X]

/-- The unique continuous extension of the rational orbit of a vector. -/
def realOrbit (x : X) : ℝ →L[ℚ] X :=
  (LinearMap.toSpanSingleton ℚ X x).extendOfNorm (Algebra.linearMap ℚ ℝ)

theorem realOrbit_rat (x : X) (q : ℚ) : realOrbit x (q : ℝ) = q • x :=
  LinearMap.extendOfNorm_eq dense_cast ⟨‖x‖, orbit_bound x⟩ q

private theorem realOrbit_add (x y : X) (r : ℝ) :
    realOrbit (x + y) r = realOrbit x r + realOrbit y r := by
  refine Rat.isDenseEmbedding_coe_real.dense.induction_on r
    (isClosed_eq (realOrbit (x + y)).continuous
      ((realOrbit x).continuous.add (realOrbit y).continuous)) ?_
  intro q
  simp only [realOrbit_rat, smul_add]

private theorem realOrbit_zero (r : ℝ) : realOrbit (0 : X) r = 0 := by
  refine Rat.isDenseEmbedding_coe_real.dense.induction_on r
    (isClosed_eq (realOrbit (0 : X)).continuous continuous_const) ?_
  intro q
  rw [realOrbit_rat, smul_zero]

private theorem realOrbit_mul (x : X) (r s : ℝ) :
    realOrbit x (r * s) = realOrbit (realOrbit x s) r := by
  refine Rat.isDenseEmbedding_coe_real.dense.induction_on r
    (isClosed_eq ((realOrbit x).continuous.comp (continuous_id.mul continuous_const))
      (realOrbit (realOrbit x s)).continuous) ?_
  intro q
  rw [realOrbit_rat, ← Rat.smul_def, map_smul]

/-- Real scalars on any complete rational normed space, via rational approximation. -/
@[instance_reducible] def completeRealSpace (X : Type*) [NormedAddCommGroup X] [NormedSpace ℚ X] [CompleteSpace X] :
    NormedSpace ℝ X where
  smul r x := realOrbit x r
  one_smul x := by
    change realOrbit x 1 = x
    simpa only [Rat.cast_one, one_smul] using realOrbit_rat x 1
  mul_smul r s x := realOrbit_mul x r s
  smul_add r x y := realOrbit_add x y r
  smul_zero r := realOrbit_zero r
  add_smul r s x := map_add (realOrbit x) r s
  zero_smul x := map_zero (realOrbit x)
  norm_smul_le r x := by
    change ‖realOrbit x r‖ ≤ ‖r‖ * ‖x‖
    rw [mul_comm]
    exact LinearMap.norm_extendOfNorm_apply_le dense_cast ‖x‖ (orbit_bound x) r

end ScalarExtension

/-- The real normed space structure on the completion of the rational quotient. -/
@[instance_reducible] def completionRealSpace (E : Type*) [NormedAddCommGroup E] [NormedSpace ℚ E] :
    NormedSpace ℝ (Completion E) :=
  completeRealSpace (Completion E)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℚ E]

/-- The midpoint inequality on a dense rational space passes to its completion. -/
theorem clarkson_completion {p : ℝ} (hp : 2 < p) (h : Clarkson p E) :
    Clarkson p (Completion E) := by
  have h₀ : 0 ≤ p := le_trans (by norm_num : (0 : ℝ) ≤ 2) hp.le
  intro x y
  refine Completion.induction_on₂ x y ?_ ?_
  · have cp {f : Completion E × Completion E → Completion E} (hf : Continuous f) :
        Continuous (fun z => ‖f z‖ ^ p) := hf.norm.rpow_const fun _ => Or.inr h₀
    exact isClosed_le
      ((cp ((continuous_fst.add continuous_snd).const_smul (1 / 2 : ℚ))).add
        (cp ((continuous_fst.sub continuous_snd).const_smul (1 / 2 : ℚ))))
      (((cp continuous_fst).add (cp continuous_snd)).div_const 2)
  · intro a b
    simpa only [← Completion.coe_add, ← Completion.coe_sub, ← Completion.coe_smul,
      Completion.norm_coe] using h a b

/-- Extend the given isometry from a dense rational subspace. Continuity and
additivity of the extension imply real linearity by density of rational scalars. -/
theorem extend_guest [NormedSpace ℝ (Completion E)] {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℚ G] [NormedSpace ℝ G] (D : Submodule ℚ G) (hd : Dense (D : Set G))
    (f : D →ₗᵢ[ℚ] E) :
    ∃ F : G →ₗᵢ[ℝ] Completion E, ∀ x : D, F x = (f x : Completion E) := by
  let g : D →ₗᵢ[ℚ] Completion E := Completion.toComplₗᵢ.comp f
  have hd' : DenseRange D.subtype := by simpa using hd
  have hn (x : D) : ‖g.toLinearMap x‖ = ‖D.subtype x‖ := g.norm_map x
  let F : G →ₗᵢ[ℚ] Completion E := g.toLinearMap.extendOfIsometry hd' hn
  refine ⟨{ toFun := F
            map_add' := map_add F
            map_smul' := map_real_smul F F.continuous
            norm_map' := F.norm_map }, ?_⟩
  intro x
  exact g.toLinearMap.extendOfIsometry_eq hd' hn x

end ClarksonHost
end

end RealExtensionProof

section PositiveProof

/-! Assembly of the ordinary positive clause only, §17.9.6(b). -/
namespace ClarksonHost

open Cardinal

universe u

/-- All eligible rational spaces in a fixed universe form an index type in
the next universe. Multiple copies of an isometry type do no harm. -/
private structure Piece (p : ℝ) (κ : Cardinal.{u}) where
  X : Type u
  [norm : NormedAddCommGroup X]
  [space : NormedSpace ℚ X]
  law : Clarkson p X
  small : #X ≤ κ

/-- One finite-support sum before passage to the universal model. -/
theorem exists_all_sum {p : ℝ} (hp : 2 < p) (κ : Cardinal.{u}) :
    ∃ (A : Type (u+1)) (_ : NormedAddCommGroup A) (_ : NormedSpace ℚ A),
      Clarkson p A ∧ ∀ (D : Type u) [NormedAddCommGroup D] [NormedSpace ℚ D],
      Clarkson p D → #D ≤ κ → Nonempty (D →ₗᵢ[ℚ] A) := by
  let X (j : Piece p κ) := j.X
  let _ : ∀ j, NormedAddCommGroup (X j) := Piece.norm
  let _ : ∀ j, NormedSpace ℚ (X j) := Piece.space
  obtain ⟨A, nA, sA, hA, he⟩ := exists_sum X hp (fun j => j.law)
  refine ⟨A, nA, sA, hA, ?_⟩
  intro D nD sD hD hcard
  exact he ⟨D, hD, hcard⟩

/-- One small rational normed space simultaneously receives all eligible
small rational normed spaces. The starting sum is allowed to be large. -/
theorem rational_host {p : ℝ} (hp : 2 < p) {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hpow : (2 : Cardinal) ^< κ = κ) :
    ∃ (E : Type u) (_ : NormedAddCommGroup E) (_ : NormedSpace ℚ E),
      Clarkson p E ∧ #E ≤ κ ∧
      ∀ (X : Type u) [NormedAddCommGroup X] [NormedSpace ℚ X],
        Clarkson p X → #X ≤ κ → Nonempty (X →ₗᵢ[ℚ] E) := by
  obtain ⟨A, nA, sA, hA, hsum⟩ := exists_all_sum hp κ
  have hκ' : ℵ₀ < Cardinal.lift.{u+1} κ := aleph0_lt_lift.mpr hκ
  obtain ⟨M, add, sm, B, F, hM, hsize, hF, ha, hs, hb, ht⟩ :=
    exists_transfer.{u+1,u} A hκ' (lift_pow hpow)
  let D : Diagram A M := ⟨add, sm, B, F, hF, ha, hs, hb⟩
  obtain ⟨E, nE, sE, hE, hc, ⟨j⟩⟩ :=
    shrink_prehost (SeparationQuotient D.Vectors) (D.quotient_clarkson hp hA)
      (D.quotient_card.trans hsize)
  refine ⟨E, nE, sE, hE, hc, ?_⟩
  intro X _ _ hX hsmall
  obtain ⟨e⟩ := hsum X hX hsmall
  obtain ⟨f, hf, hsm, hball⟩ := ht X (by simpa using Cardinal.lift_le.{u+1}.mpr hsmall) e
  obtain ⟨g⟩ := D.embed f hf hsm hball
  exact ⟨j.comp g⟩

open UniformSpace

/-- The ordinary positive real Banach host clause of §17.9.6(b).
The host is chosen before the guest. The density bound is the existence
of a dense subset of cardinality at most κ. -/
theorem exists_real_banach_host {p : ℝ} (hp : 2 < p) {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (hpow : (2 : Cardinal) ^< κ = κ) :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : NormedSpace ℝ H), CompleteSpace H ∧
      (∃ S : Set H, Dense S ∧ #↥S ≤ κ) ∧ RealClarkson p H ∧
      ∀ (G : Type u) [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G],
        (∃ S : Set G, Dense S ∧ #↥S ≤ κ) → RealClarkson p G → Nonempty (G →ₗᵢ[ℝ] H) := by
  obtain ⟨E, nE, sE, hE, hc, hu⟩ := rational_host hp hκ hpow
  let _ := completionRealSpace E
  refine ⟨Completion E, inferInstance, inferInstance, inferInstance,
    ⟨Set.range ((↑) : E → Completion E), Completion.denseRange_coe, mk_range_le.trans hc⟩,
    (clarkson_iff_real _).mp (clarkson_completion hp hE), ?_⟩
  intro G _ _ _ hd hG
  let _ := NormedSpace.restrictScalars ℚ ℝ G
  obtain ⟨D,hD,hcD⟩ := dense_rat hκ hd
  obtain ⟨f⟩ := hu D (fun x y => (clarkson_iff_real G).mpr hG x.val y.val) hcD
  obtain ⟨F, _⟩ := extend_guest D hD f
  exact ⟨F⟩
end ClarksonHost

end PositiveProof

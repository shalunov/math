import IU481PotentialInterface
import IUOrdinalConditionalSpine

/-!
A clopen bit is read at stage zero. To read an eventual limit we take the orbit
of the tuple of row invariants under finite row complements. Equality of those
countable sets is exactly one Friedman–Stanley jump. All source tapes live in
the same Cantor group. Translation by a tape reads its bit at every base point.
-/

namespace InvariantsUniversality.Chapter4.HighSources

open InvariantsUniversality.Chapter4.Interval
open Set Function Filter Ordinal
open scoped Classical

noncomputable section
variable {X : Type} [TopologicalSpace X]

namespace LimitTape

abbrev Tape := ℕ → Bool

def diff (x y : Tape) : Tape := fun i => (x i ^^ y i)

def twist (b : Bool) (x : Tape) : Tape := fun i => (b ^^ x i)

def relation (K : Set Tape) (x y : Tape) : Prop := diff x y ∈ K

def row (x : Tape) (n : ℕ) : Tape := fun i => x (Nat.pair n i)

def mask (A : Finset ℕ) (n : ℕ) : Bool := decide (n ∈ A)

def turn (A : Finset ℕ) (x : Tape) (n : ℕ) : Tape :=
  twist (mask A n) (row x n)

/-- Only finitely many row tests can request a complement. -/
def combine (K : ℕ → Set Tape) : Set Tape :=
  {x | ∃ A : Finset ℕ, ∀ n, turn A x n ∈ K n}

theorem mask_xor (A B : Finset ℕ) (n : ℕ) :
    mask (symmDiff A B) n = (mask A n ^^ mask B n) := by
  by_cases ha : n ∈ A <;> by_cases hb : n ∈ B <;>
    simp [mask, Finset.mem_symmDiff, ha, hb]

theorem twist_diff (a b : Bool) (x y : Tape) :
    diff (twist a x) (twist b y) = twist (a ^^ b) (diff x y) := by
  funext i
  simp only [diff, twist]
  cases a <;> cases b <;> cases x i <;> cases y i <;> rfl

theorem row_compare (A B : Finset ℕ) (x y : Tape) (n : ℕ) :
    diff (turn A x n) (turn B y n) =
    twist (mask A n ^^ mask B n) (row (diff x y) n) :=
  twist_diff _ _ _ _

theorem measurable_turn (A : Finset ℕ) : Measurable (turn A) := by
  apply measurable_pi_iff.2
  intro n
  apply measurable_pi_iff.2
  intro i
  exact (continuous_of_discreteTopology : Continuous (fun b : Bool => mask A n ^^ b)).measurable.comp
    (measurable_pi_apply (Nat.pair n i))

theorem uniform_stage (L : LadderSystem.{0}) (K : ℕ → Set Tape)
    (η : ℕ → Ordinal.{0}) (hc : ∀ n, η n < ω₁)
    (hr : ∀ n, Chapter1.Reduces (relation (K n)) (FS L (η n)).rel) :
    ∃ a : Ordinal.{0}, a < ω₁ ∧
      Chapter1.Reduces (fun x y : ℕ → Tape => ∀ n, relation (K n) (x n) (y n))
        (FS L a).rel := by
  let a := ⨆ n, η n
  have ha : a < ω₁ := Ordinal.iSup_lt_omega_one hc
  have hca := (Cardinal.countable_Iio_of_lt_omega_one ha).to_subtype
  have h (n : ℕ) : Chapter1.Reduces (relation (K n)) (FS L a).rel :=
    (hr n).trans (fsMono L a hca _ (Ordinal.le_iSup η n))
  choose f hm he using h
  obtain ⟨g, hg, hge⟩ := fsAbsorbs L a
  refine ⟨a, ha, fun x => g (fun n => f n (x n)), hg.comp
    (measurable_pi_iff.2 (fun n => (hm n).comp (measurable_pi_apply n))), ?_⟩
  intro x y
  rw [← hge]
  exact forall_congr' fun n => he n _ _

theorem orbit_jump (K : ℕ → Set Tape) (B : Code)
    (hr : Chapter1.Reduces (fun x y : ℕ → Tape => ∀ n, relation (K n) (x n) (y n))
        B.rel) :
    Chapter1.Reduces (relation (combine K)) (Jump B).rel := by
  obtain ⟨g, hg, hge⟩ := hr
  obtain ⟨e, he⟩ := exists_surjective_nat (Finset ℕ)
  let orbit (x : Tape) (i : ℕ) := g (turn (e i) x)
  refine ⟨orbit, measurable_pi_iff.2 (fun i => hg.comp (measurable_turn (e i))), ?_⟩
  intro x y
  change (∃ D : Finset ℕ, ∀ n, turn D (diff x y) n ∈ K n) ↔ jumpRel B (orbit x) (orbit y)
  constructor
  · rintro ⟨D, hd⟩
    constructor
    · intro i
      obtain ⟨j, hj⟩ := he (symmDiff (e i) D)
      refine ⟨j, (hge _ _).mp (fun n => ?_)⟩
      unfold relation
      rw [row_compare, hj, mask_xor, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
      exact hd n
    · intro j
      obtain ⟨i, hi⟩ := he (symmDiff D (e j))
      refine ⟨i, (hge _ _).mp (fun n => ?_)⟩
      unfold relation
      rw [row_compare, hi, mask_xor, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      exact hd n
  · intro h
    obtain ⟨j, hj⟩ := h.1 0
    refine ⟨symmDiff (e 0) (e j), fun n => ?_⟩
    have hh := (hge (turn (e 0) x) (turn (e j) y)).mpr hj n
    unfold relation at hh
    rw [row_compare, ← mask_xor] at hh
    exact hh

theorem finite_mask (f : ℕ → Bool) (b : Bool) :
    (∃ D : Finset ℕ, ∀ n, (mask D n ^^ b) = f n) ↔ ∀ᶠ n in atTop, f n = b := by
  constructor
  · rintro ⟨D, hD⟩
    obtain ⟨N, hN⟩ := D.finite_toSet.bddAbove
    filter_upwards [eventually_gt_atTop N] with n hn
    have hm : n ∉ D := fun hh => hn.not_ge (hN hh)
    simp [← hD n, mask, hm]
  · intro h
    obtain ⟨N, hN⟩ := eventually_atTop.mp h
    refine ⟨(Finset.range N).filter (fun n => f n ≠ b), fun n => ?_⟩
    by_cases he : f n = b
    · simp [mask, he]
    · have hn : n < N := lt_of_not_ge (fun h' => he (hN n h'))
      have hx : (true ^^ b) = f n := by
        cases b <;> cases h' : f n <;> simp_all
      simpa [mask, hn, he] using hx

def assemble (y : ℕ → Tape) : Tape := fun i => y i.unpair.1 i.unpair.2

theorem assemble_read (K : ℕ → Set Tape) (y : ℕ → Tape) (f : ℕ → Bool)
    (hy : ∀ n b, twist b (y n) ∈ K n ↔ b = f n) (b : Bool) :
    twist b (assemble y) ∈ combine K ↔ ∀ᶠ n in atTop, f n = b := by
  rw [← finite_mask]
  apply exists_congr
  intro D
  apply forall_congr'
  intro n
  have e : turn D (twist b (assemble y)) n = twist (mask D n ^^ b) (y n) := by
    funext i
    simp [turn, twist, row, assemble]
  rw [e, hy]

theorem translation_cont : Continuous (fun p : Tape × Tape => diff p.1 p.2) :=
  PrimeExtension.continuous_codeDifference

def translate (x : Tape) : Tape ≃ₜ Tape :=
  let g : Tape → Tape := diff x
  have gi : Involutive g := by
    intro y
    funext i
    simp [g, diff]
  have gc : Continuous g := translation_cont.comp (continuous_const.prodMk continuous_id)
  ⟨⟨g, g, gi, gi⟩, gc, gc⟩

end LimitTape

open LimitTape

/-- A continuous tape whose two complementary readings are recognized
by a translated equivalence relation at an actual countable FS stage. -/
def LimitCode (L : LadderSystem.{0}) (S : Set X) : Prop :=
  ∃ (η : Ordinal.{0}) (K : Set Tape), η < ω₁ ∧
    Chapter1.Reduces (relation K) (FS L η).rel ∧
    ∃ f : X → Tape, Continuous f ∧
      ∀ x b, twist b (f x) ∈ K ↔ b = decide (x ∉ S)

theorem limitCode_clopen (L : LadderSystem.{0}) {S : Set X} (h : IsClopen S) :
    LimitCode L S := by
  let f (x : X) : Bool := decide (x ∉ S)
  have hf : Continuous f := by
    rw [continuous_bool_rng true, show f ⁻¹' {true} = Sᶜ by ext x; simp [f]]
    exact h.compl
  refine ⟨0, {x | x 0 = false}, zero_lt_one.trans (Ordinal.one_lt_omega0.trans Ordinal.omega0_lt_omega_one), ?_, fun x _ => f x, continuous_pi (fun _ => hf), ?_⟩
  · rw [fs_zero]
    refine ⟨fun x _ => x 0, measurable_pi_iff.2 (fun _ => measurable_pi_apply 0), ?_⟩
    intro x y
    change (x 0 ^^ y 0) = false ↔ (fun _ : ℕ => x 0) = (fun _ : ℕ => y 0)
    cases x 0 <;> cases y 0 <;> simp [funext_iff]
  · intro x b
    change (b ^^ f x) = false ↔ b = f x
    cases b <;> cases f x <;> decide

theorem limitCode_limit (L : LadderSystem.{0}) {S : Set X}
    (s : ℕ → Set X) (hs : ∀ n, LimitCode L (s n))
    (h : ∀ x, ∀ᶠ n in Filter.atTop, (x ∈ s n ↔ x ∈ S)) : LimitCode L S := by
  choose η K hc hr f hf he using hs
  obtain ⟨a, ha, hR⟩ := uniform_stage L K η hc hr
  have hsucc : a + 1 < ω₁ := by
    rw [← Order.succ_eq_add_one]
    exact (Cardinal.isSuccLimit_omega 1).succ_lt ha
  refine ⟨a + 1, combine K, hsucc, ?_, fun x => assemble (fun n => f n x), ?_, ?_⟩
  · rw [fs_add_one]
    exact orbit_jump K _ hR
  · exact continuous_pi (fun i => (continuous_apply i.unpair.2).comp (hf i.unpair.1))
  · intro x b
    rw [assemble_read K (fun n => f n x) (fun n => decide (x ∉ s n)) (fun n => he n x)]
    have hm : ∀ᶠ n in atTop, decide (x ∉ s n) = decide (x ∉ S) := by
      filter_upwards [h x] with n hn
      simp [hn]
    constructor
    · intro hb
      obtain ⟨n, hn, hn'⟩ := (hb.and hm).exists
      exact hn.symm.trans hn'
    · rintro rfl
      exact hm

theorem LimitCode.realize {L : LadderSystem.{0}} {S : Set X} (c : LimitCode L S) :
    ∃ (G : Type) (_t : TopologicalSpace G) (_m : MeasurableSpace G),
      PolishSpace G ∧ BorelSpace G ∧ Nonempty G ∧
      ∃ (R : G → G → Prop) (η : Ordinal.{0}), Countable (Set.Iio η) ∧
        Chapter1.Reduces R (FS L η).rel ∧
        ∃ T : X → G ≃ₜ G, Continuous (fun p : X × G => T p.1 p.2) ∧
          ∀ x t, R t (T x t) ↔ x ∈ S := by
  obtain ⟨η, K, hc, hr, f, hf, he⟩ := c
  let : PolishSpace Bool :=
    ((continuous_of_discreteTopology : Continuous Bool.toNat).isClosedEmbedding
      (show Injective Bool.toNat by decide)).polishSpace
  have ht : PolishSpace Tape := PolishSpace.mk
  refine ⟨Tape, inferInstance, inferInstance, ht, inferInstance, inferInstance,
    relation K, η, (Cardinal.countable_Iio_of_lt_omega_one hc).to_subtype,
    hr, fun x => translate (f x), ?_, ?_⟩
  · exact translation_cont.comp ((hf.comp continuous_fst).prodMk continuous_snd)
  · intro x t
    have e : diff t (translate (f x) t) = twist false (f x) := by
      change diff t (diff (f x) t) = _
      funext i
      simp [diff, twist, Bool.xor_left_comm (t i) (f x i)]
    unfold relation
    rw [e, he]
    simp

end

end InvariantsUniversality.Chapter4.HighSources

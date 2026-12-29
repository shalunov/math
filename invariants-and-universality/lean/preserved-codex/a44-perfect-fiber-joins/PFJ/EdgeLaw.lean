import PFJ.Localization
import PFJ.TuringLocalization
import Martin.Measure.Coin
import PFJ.FiniteLaw
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.Probability.Independence.InfinitePi

/-!
# Probability laws for the cyclic construction

Finite expectation counts give actual normalized counting measures. In particular the
coupled pair law on an edge, after the overlap has been fixed, supplies two pair
marginals with a common right coordinate and independent left coordinates.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace PFJ.Cyclic

section Fair

variable {Ω Y : Type} [Fintype Ω] [Fintype Y] [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass Y]

/-- Uniform probability on a finite nonempty alphabet. -/
noncomputable def fair (Ω : Type) [Fintype Ω] [MeasurableSpace Ω] : Measure Ω :=
  (Fintype.card Ω : ℝ≥0∞)⁻¹ • Measure.count

omit [MeasurableSingletonClass Ω] in
instance fair_prob [Nonempty Ω] : IsProbabilityMeasure (fair Ω) where
  measure_univ := by
    rw [fair, Measure.smul_apply, smul_eq_mul, Measure.count_univ]
    simp only [ENat.card_eq_coe_fintype_card, ENat.toENNReal_coe]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)

theorem fair_apply (p : Ω → Prop) [DecidablePred p] :
    fair Ω {x | p x} = (↑(Finset.univ.filter p).card : ℝ≥0∞) / Fintype.card Ω := by
  have hs : {x | p x} = (↑(Finset.univ.filter p) : Set Ω) := by ext; simp
  rw [hs, fair, Measure.smul_apply, smul_eq_mul, Measure.count_apply_finset,
    div_eq_mul_inv, mul_comm]

theorem fair_singleton (x : Ω) :
    fair Ω {x} = (Fintype.card Ω : ℝ≥0∞)⁻¹ := by
  rw [fair, Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

theorem Uniform.measurePreserving [Nonempty Ω] [Nonempty Y] {f : Ω → Y} (hf : Uniform f) :
    MeasurePreserving f (fair Ω) (fair Y) where
  measurable := measurable_of_countable _
  map_eq := by
    classical
    ext s hs
    rw [Measure.map_apply (measurable_of_countable _) hs,
      show f ⁻¹' s = {x | f x ∈ s} from rfl, fair_apply,
      show s = {x | x ∈ s} from rfl, fair_apply]
    apply (ENNReal.div_eq_div_iff (by exact_mod_cast Fintype.card_ne_zero)
      (by simp) (by exact_mod_cast Fintype.card_ne_zero) (by simp)).mpr
    have he := hf (fun y => if y ∈ s then 1 else 0)
    simp only [Finset.sum_boole, Nat.cast_id] at he
    rw [mul_comm, mul_comm (↑(Fintype.card Ω) : ℝ≥0∞)]
    exact_mod_cast he

theorem fair_equiv [Nonempty Ω] [Nonempty Y] (e : Ω ≃ Y) :
    MeasurePreserving e (fair Ω) (fair Y) := by
  apply Uniform.measurePreserving
  intro g
  rw [Equiv.sum_comp e g, Fintype.card_congr e]

theorem fair_prod [Nonempty Ω] [Nonempty Y] :
    fair (Ω × Y) = (fair Ω).prod (fair Y) := by
  apply Measure.ext_of_singleton
  rintro ⟨x, y⟩
  rw [fair_singleton, ← singleton_prod_singleton, Measure.prod_prod, fair_singleton,
    fair_singleton, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (by simp) (by simp)]

end Fair


section Independent

variable {Ω A B : Type} [Fintype Ω] [Fintype A] [Fintype B]
    [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass A] [MeasurableSingletonClass B]
    [Nonempty Ω] [Nonempty A] [Nonempty B]

theorem Uniform.indep {f : Ω → A} {g : Ω → B} (h : Uniform (fun x => (f x, g x))) :
    IndepFun f g (fair Ω) := by
  have hp := h.measurePreserving
  rw [fair_prod] at hp
  have hf : MeasurePreserving f (fair Ω) (fair A) := measurePreserving_fst.comp hp
  have hg : MeasurePreserving g (fair Ω) (fair B) := measurePreserving_snd.comp hp
  rw [indepFun_iff_map_prod_eq_prod_map_map hf.measurable.aemeasurable
    hg.measurable.aemeasurable, hp.map_eq, hf.map_eq, hg.map_eq]

/-- Coupling used for an edge on which all exposed shares are free. -/
theorem freeCoupling (A B : Type) [Fintype A] [Fintype B]
    [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] [Nonempty A] [Nonempty B] :
    (∀ b : Bool, MeasurePreserving (fun w : (A × A) × B =>
      (if b then w.1.2 else w.1.1, w.2)) (fair _) (fair (A × B))) ∧
    IndepFun (fun w : (A × A) × B => w.1.1) (fun w => w.1.2) (fair _) := by
  let e : (A × A) × B ≃ (A × B) × A :=
    { toFun p := ((p.1.1,p.2),p.1.2)
      invFun p := ((p.1.1,p.2),p.1.2)
      left_inv _ := rfl
      right_inv _ := rfl }
  constructor
  · intro b
    cases b
    · exact (uniform_of_split _ e (fun _ => rfl)).measurePreserving
    · exact (uniform_of_split _
        ((Equiv.prodCongr (Equiv.prodComm A A) (Equiv.refl B)).trans e)
        (fun _ => rfl)).measurePreserving
  · exact (uniform_of_split _ (Equiv.refl ((A × A) × B)) (fun _ => rfl)).indep

end Independent

section Edge

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

instance nonempty_legal [Nonempty ι] {i : Bool} {h : G} : Nonempty (Legal ι i h) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  exact ⟨(recode j i h).symm default⟩

instance nonempty_pair [Nonempty κ] {i : Bool} {h : G} : Nonempty (Pair ι κ i h) := by
  obtain ⟨r⟩ := ‹Nonempty κ›
  exact ⟨(pairCode ι r i h).symm default⟩

/-- The recoding on a complete edge returns a product of uniform free shares
and a uniform two-bit index, independently of the secret. -/
theorem recode_measure (j : ι) (i : Bool) (h : G) :
    MeasurePreserving (recode j i h) (fair _) ((fair (Rest j)).prod (fair (Fin 4))) := by
  let _ : Nonempty ι := ⟨j⟩
  rw [← fair_prod]
  exact fair_equiv _

theorem proper_measure (p : ι → Prop) [DecidablePred p] (j : ι)
    (hj : ¬p j) (i : Bool) (h : G) :
    MeasurePreserving (fun x : Legal ι i h => fun a : Subtype p => x.1 a)
      (fair _) (fair _) := by
  let _ : Nonempty ι := ⟨j⟩
  exact (uniform_proper p j hj i h).measurePreserving

/-- The pair law after fixing the other shares to sum to h. -/
noncomputable def jointLaw (ι κ : Type) [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (i : Bool) (h : G) : Measure ((ι → G) × (κ → G)) :=
  (fair (Pair ι κ i h)).map Subtype.val

instance jointLaw_prob {i : Bool} {h : G} [Nonempty (Pair ι κ i h)] :
    IsProbabilityMeasure (jointLaw ι κ i h) :=
  ⟨by rw [jointLaw, Measure.map_apply measurable_subtype_coe MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

theorem jointLaw_val (i : Bool) (h : G) :
    MeasurePreserving (fun x : Pair ι κ i h => x.1) (fair _) (jointLaw ι κ i h) :=
  ⟨measurable_subtype_coe, rfl⟩

def left (r : κ) (b : Bool) (w : Seed ι r) : ι → G :=
  if b then w.2.1.1 else w.1

/-- Actual measure-valued coupling, with the same right function in the two
pair marginals and independent left functions under the common seed law. -/
theorem coupling (l : ι) (r : κ) (i : Bool) (h : G) :
    (∀ b, MeasurePreserving (fun w : Seed ι r => (left r b w, right r i h w))
      (fair _) (jointLaw ι κ i h)) ∧
    IndepFun (left (ι := ι) r false) (left r true) (fair _) := by
  let _ : Nonempty κ := ⟨r⟩
  constructor
  · intro b
    cases b
    · exact (jointLaw_val i h).comp (first_uniform l r i h).measurePreserving
    · have he : (fun w : Seed ι r => (left r true w, right r i h w)) =
          Subtype.val ∘ second r i h := funext fun w => (second_val r i h w).symm
      rw [he]
      exact (jointLaw_val i h).comp (second_uniform l r i h).measurePreserving
  · exact Uniform.indep (copies_uniform ι r)

end Edge


section Conditioning

variable {α ρ ι κ : Type} [Fintype α] [Fintype ρ] [Fintype ι] [Fintype κ]
  [DecidableEq α] [DecidableEq ρ] [DecidableEq ι] [DecidableEq κ]

/-- A partition of the positions into shared, left-only and right-only lists. -/
def expose (e : α ≃ ρ ⊕ ι ⊕ κ) : (α → G) ≃ (ρ → G) × (ι → G) × (κ → G) :=
  (Equiv.arrowCongr e (Equiv.refl G)).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).trans
      (Equiv.prodCongr (Equiv.refl _) (Equiv.sumArrowEquivProdArrow _ _ _)))

omit [Fintype α] [Fintype ρ] [Fintype ι] [Fintype κ]
  [DecidableEq α] [DecidableEq ρ] [DecidableEq ι] [DecidableEq κ] in
theorem expose_apply (e : α ≃ ρ ⊕ ι ⊕ κ) (x : α → G) :
    expose e x = ((fun t => x (e.symm (.inl t))), (fun t => x (e.symm (.inr (.inl t)))),
      fun t => x (e.symm (.inr (.inr t)))) := rfl

omit [DecidableEq α] [DecidableEq ρ] [DecidableEq ι] [DecidableEq κ] in
theorem expose_total (e : α ≃ ρ ⊕ ι ⊕ κ) (x : α → G) (h : G) :
    h + total x =
      h + total (expose e x).1 + total (expose e x).2.1 + total (expose e x).2.2 := by
  unfold total
  rw [← e.symm.sum_comp x, Fintype.sum_sum_type, Fintype.sum_sum_type, ← add_assoc,
    ← add_assoc]
  rfl

abbrev PairSeed (ι : Type) (r : κ) := (ι → G) × Rest r × Fin 4

abbrev Exposed (ρ ι κ : Type) [Fintype ρ] [Fintype ι] [Fintype κ] (i : Bool) (h : G) :=
  {p : (ρ → G) × (ι → G) × (κ → G) //
    secret (h + total p.1 + total p.2.1 + total p.2.2) = i}

def exposeLegal (e : α ≃ ρ ⊕ ι ⊕ κ) (i : Bool) (h : G) :
    Legal α i h ≃ Exposed ρ ι κ i h :=
  (expose e).subtypeEquiv (fun x => by
    rw [expose_total e])

/-- Separate the shared tuple and recode the remaining pair at its translated total. -/
def separate (ρ ι : Type) [Fintype ρ] [Fintype ι] (r : κ) (i : Bool) (h : G) :
    Exposed ρ ι κ i h ≃ (ρ → G) × PairSeed ι r where
  toFun x := (x.1.1, pairCode ι r i (h + total x.1.1) ⟨x.1.2, x.2⟩)
  invFun p := ⟨(p.1, ((pairCode ι r i (h + total p.1)).symm p.2).1),
      ((pairCode ι r i (h + total p.1)).symm p.2).2⟩
  left_inv x := by
    apply Subtype.ext
    change (x.1.1, ((pairCode ι r i (h + total x.1.1)).symm
       (pairCode ι r i (h + total x.1.1) ⟨x.1.2,x.2⟩)).1) = x.1
    rw [Equiv.symm_apply_apply]
  right_inv p := by
    change (p.1, pairCode ι r i (h + total p.1)
      ((pairCode ι r i (h + total p.1)).symm p.2)) = p
    rw [Equiv.apply_symm_apply]

/-- The complete edge is a bijective function of two independent inputs. -/
def generate (e : α ≃ ρ ⊕ ι ⊕ κ) (r : κ) (i : Bool) (h : G) :
    (ρ → G) × PairSeed ι r ≃ Legal α i h :=
  (separate ρ ι r i h).symm.trans (exposeLegal e i h).symm

omit [DecidableEq α] [DecidableEq ρ] [DecidableEq ι] in
theorem expose_generate (e : α ≃ ρ ⊕ ι ⊕ κ) (r : κ) (i : Bool) (h : G)
    (s : ρ → G) (w : PairSeed ι r) :
    expose e (generate e r i h (s,w)).1 =
      (s, ((pairCode ι r i (h + total s)).symm w).1) := by
  change expose e ((expose e).symm _) = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- The shared entries and the new seed are jointly uniform. -/
theorem generate_measure (e : α ≃ ρ ⊕ ι ⊕ κ) (r : κ) (i : Bool) (h : G) :
    MeasurePreserving (generate e r i h) ((fair (ρ → G)).prod (fair (PairSeed ι r))) (fair _) := by
  let _ : Nonempty α := ⟨e.symm (.inr (.inr r))⟩
  rw [← fair_prod]
  exact fair_equiv _

omit [DecidableEq α] [DecidableEq ρ] in
theorem fixed_measure (e : α ≃ ρ ⊕ ι ⊕ κ) (r : κ) (i : Bool) (h : G) (s : ρ → G) :
    MeasurePreserving (fun w : PairSeed ι r => (expose e (generate e r i h (s,w)).1).2)
      (fair _) (jointLaw ι κ i (h + total s)) := by
  let _ : Nonempty κ := ⟨r⟩
  simp only [expose_generate]
  exact (jointLaw_val i _).comp (fair_equiv (pairCode ι r i _).symm)


/-- Every section at a fixed shared tuple has the indicated pair law. This gives
the disintegration directly on events, including the empty shared list. -/
theorem edge_section (e : α ≃ ρ ⊕ ι ⊕ κ) (r : κ) (i : Bool) (h : G) (s : ρ → G)
    (T : Set ((ι → G) × (κ → G))) :
    fair (Legal α i h) {x | (expose e x.1).1 = s ∧ (expose e x.1).2 ∈ T} =
      fair (ρ → G) {s} * jointLaw ι κ i (h + total s) T := by
  let E : Set (Legal α i h) := {x | (expose e x.1).1 = s ∧ (expose e x.1).2 ∈ T}
  let f (w : PairSeed ι r) := (expose e (generate e r i h (s,w)).1).2
  have he : generate e r i h ⁻¹' E = {s} ×ˢ (f ⁻¹' T) := by
    ext ⟨u,w⟩
    change ((expose e (generate e r i h (u,w)).1).1 = s ∧
      (expose e (generate e r i h (u,w)).1).2 ∈ T) ↔ (u = s ∧ f w ∈ T)
    simp only [f, expose_generate]
    constructor
    · rintro ⟨rfl, hw⟩
      exact ⟨rfl, hw⟩
    · rintro ⟨rfl, hw⟩
      exact ⟨rfl, hw⟩
  have hE : MeasurableSet E := (to_countable E).measurableSet
  have hT : MeasurableSet T := (to_countable T).measurableSet
  change fair _ E = _
  rw [← (generate_measure e r i h).measure_preimage hE.nullMeasurableSet, he, Measure.prod_prod]
  exact congrArg (fun a => fair (ρ → G) {s} * a)
    ((fixed_measure e r i h s).measure_preimage hT.nullMeasurableSet)

end Conditioning

section Bits

/-- Low bit first in each of the three-bit and two-bit fields. -/
def bits (n : ℕ) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  finFunctionFinEquiv.symm.trans (Equiv.arrowCongr (Equiv.refl _) finTwoEquiv)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev BitPositions (j : ι) := ({a // a ≠ j} × Fin 3) ⊕ Fin 2

theorem card_bitPositions (j : ι) : Fintype.card (BitPositions j) = 3 * Fintype.card ι - 1 := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_subtype_compl (· = j), Fintype.card_subtype_eq]
  have h : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨j⟩
  omega

/-- The explicit 3k−1 bit representation of an edge of size k. -/
def encodeBits (j : ι) (i : Bool) (h : G) : Legal ι i h ≃ (BitPositions j → Bool) :=
  let e : Rest j ≃ ({a // a ≠ j} × Fin 3 → Bool) :=
    (Equiv.arrowCongr (Equiv.refl _) (bits 3)).trans (Equiv.curry _ _ _).symm
  (recode j i h).trans ((Equiv.prodCongr e (bits 2)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _).symm)

theorem encodeBits_measure (j : ι) (i : Bool) (h : G) :
    MeasurePreserving (encodeBits j i h) (fair _) (fair _) := by
  let _ : Nonempty ι := ⟨j⟩
  exact fair_equiv _

end Bits

end PFJ.Cyclic

namespace PFJ.Cyclic

/-- The finite uniform law on a bit vector is the actual Martin coin product. -/
theorem fair_coins (D : Type) [Fintype D] [DecidableEq D] :
    fair (D → Bool) = Martin.coinMeasure D := by
  rw [Martin.coinMeasure, Measure.infinitePi_eq_pi]
  apply Measure.ext_of_singleton
  intro x
  rw [fair_singleton, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    ENNReal.inv_pow, Measure.pi_singleton]
  simp [one_div]

/-- A single block, with its coupling and its *left* sampler. The left input is
a tape of independent bits. There is no requirement that those bits expose
the latent randomness of the coupling. -/
structure Block {A B : Type} [MeasurableSpace A] [MeasurableSpace B] (μ : Measure (A × B)) where
  Source : Type
  [space : MeasurableSpace Source]
  P : Measure Source
  [prob : IsProbabilityMeasure P]
  L : Bool → Source → A
  R : Source → B
  pair_law : ∀ b, MeasurePreserving (fun w => (L b w, R w)) P μ
  independent : IndepFun (L false) (L true) P
  Tape : Type
  sample : (Tape → Bool) → A
  sample_law : MeasurePreserving sample (Martin.coinMeasure Tape) (μ.map Prod.fst)

attribute [instance] Block.space Block.prob

namespace Block

section Product

variable {E : Type} {A B : E → Type} [∀ e, MeasurableSpace (A e)] [∀ e, MeasurableSpace (B e)]
  {μ : ∀ e, Measure (A e × B e)} [∀ e, IsProbabilityMeasure (μ e)] (K : ∀ e, Block (μ e))

abbrev Positions := Σ e, (K e).Tape

def read (x : Positions K → Bool) (e : E) : A e :=
  (K e).sample (fun j => x ⟨e,j⟩)

/-- Flattening the disjoint union of the per-edge bit positions into one
fair tape gives the unconditional left law of the whole product. -/
theorem read_measure :
    MeasurePreserving (read K) (Martin.coinMeasure (Positions K))
      ((Measure.infinitePi μ).map (fun x e => (x e).1)) := by
  let X (e : E) (_ : (K e).Tape) := Bool
  let c := (MeasurableEquiv.piCurry X)
  have hh : MeasurePreserving c (Martin.coinMeasure (Positions K))
      (Measure.infinitePi (fun e => Martin.coinMeasure (K e).Tape)) :=
    ⟨c.measurable, Measure.infinitePi_map_piCurry
      (fun (e : E) (_ : (K e).Tape) => Martin.fairBit)⟩
  have h : MeasurePreserving (fun (x : ∀ e, (K e).Tape → Bool) e => (K e).sample (x e))
      (Measure.infinitePi (fun e => Martin.coinMeasure (K e).Tape))
      ((Measure.infinitePi μ).map (fun x e => (x e).1)) := by
    refine ⟨measurable_pi_iff.mpr (fun e =>
      (K e).sample_law.measurable.comp (measurable_pi_apply e)), ?_⟩
    rw [Measure.infinitePi_map_pi _ (f := fun e => (K e).sample)
        (fun e => (K e).sample_law.measurable),
      Measure.infinitePi_map_pi μ (f := fun _ => Prod.fst) (fun _ => measurable_fst)]
    exact congrArg Measure.infinitePi (funext fun e => (K e).sample_law.map_eq)
  exact h.comp hh

/-- Apply the localization theorem to arbitrary varying blocks. The no-atom
condition is tested on a single tape of independent fair bits. -/
theorem ae_product [∀ e, Countable (A e)] {I J O : Type*}
    [Countable I] [Countable J] [MeasurableSpace O] [MeasurableEq O]
    {U : I → (∀ e, A e) → O} {V : J → (∀ e, B e) → O}
    (hU : ∀ i, Measurable (U i)) (hV : ∀ j, Measurable (V j))
    {bad : Set O} (hb : MeasurableSet bad)
    (hatom : ∀ i w, w ∈ bad →
      Martin.coinMeasure (Positions K) {x | U i (read K x) = w} = 0) :
    ∀ᵐ x ∂Measure.infinitePi μ, ∀ i j,
      U i (fun e => (x e).1) = V j (fun e => (x e).2) → U i (fun e => (x e).1) ∉ bad := by
  refine PFJ.Localization.ae_localization (fun e => (K e).pair_law)
    (fun e => (K e).independent) hU hV hb ?_
  intro i w hw
  have hs : MeasurableSet {a | U i a = w} := measurableSet_eq_fun (hU i) measurable_const
  have h := (read_measure K).measure_preimage hs.nullMeasurableSet
  have hm : Measurable (fun (x : ∀ e, A e × B e) e => (x e).1) :=
    measurable_pi_iff.mpr (fun e => measurable_fst.comp (measurable_pi_apply e))
  rw [Measure.map_apply hm hs] at h
  exact h.symm.trans (hatom i w hw)

end Product


section Free

/-- Entirely free blocks include partial edges and private address positions. -/
noncomputable def free {A D : Type} (B : Type) [Fintype A] [Fintype B] [Fintype D]
    [DecidableEq D] [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSingletonClass A] [MeasurableSingletonClass B] [Nonempty A] [Nonempty B]
    (decode : (D → Bool) ≃ A) : Block (fair (A × B)) where
  Source := (A × A) × B
  P := fair _
  L := fun b w => if b then w.1.2 else w.1.1
  R := Prod.snd
  pair_law := (freeCoupling A B).1
  independent := (freeCoupling A B).2
  Tape := D
  sample := decode
  sample_law := by
    rw [← fair_coins, fair_prod, measurePreserving_fst.map_eq]
    exact fair_equiv _

/-- A private fair bit on each side. The one-bit version on just the left
uses the same construction with right type Unit. -/
noncomputable def address (B : Type) [Fintype B] [MeasurableSpace B]
    [MeasurableSingletonClass B] [Nonempty B] : Block (fair (Bool × B)) :=
  free B (D := Unit)
    { toFun := fun x => x ()
      invFun := fun b _ => b
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

def triples (ι : Type) : (ι × Fin 3 → Bool) ≃ (ι → G) :=
  (Equiv.curry _ _ _).trans (Equiv.arrowCongr (Equiv.refl ι) (bits 3).symm)

noncomputable def partialEdge (ι κ : Type) [Fintype ι] [Fintype κ] [DecidableEq ι]
    [DecidableEq κ] : Block (fair ((ι → G) × (κ → G))) :=
  free _ (triples ι)

/-- If the right list is nonempty, the left marginal costs no knowledge
of the coded bit or overlap. -/
theorem joint_fst (ι : Type) [Fintype ι] [DecidableEq ι] (r : κ) (i : Bool) (h : G) :
    (jointLaw ι κ i h).map Prod.fst = fair (ι → G) := by
  let _ : Nonempty κ := ⟨r⟩
  have h1 : MeasurePreserving (fun x : Pair ι κ i h => x.1.1) (fair _) (fair (ι → G)) :=
    (uniform_of_split _ (pairCode ι r i h) (fun _ => rfl)).measurePreserving
  rw [jointLaw, Measure.map_map measurable_fst measurable_subtype_coe]
  exact h1.map_eq

/-- A fully exposed edge with both exclusive lists nonempty. -/
noncomputable def both (l : ι) (r : κ) (i : Bool) (h : G) : Block (jointLaw ι κ i h) where
  Source := Seed ι r
  P := fair _
  L := left r
  R := right r i h
  pair_law := (coupling l r i h).1
  independent := (coupling l r i h).2
  Tape := ι × Fin 3
  sample := triples ι
  sample_law := by
    rw [← fair_coins, joint_fst ι r]
    exact fair_equiv _

/-- A fully exposed edge with an empty left list. -/
noncomputable def rightOnly (ι : Type) [Fintype ι] [DecidableEq ι] [IsEmpty ι]
    (r : κ) (i : Bool) (h : G) : Block (jointLaw ι κ i h) := by
  let _ : Nonempty κ := ⟨r⟩
  refine
    { Source := (ι → G) × (κ → G)
      P := jointLaw ι κ i h
      L := fun _ _ => default
      R := Prod.snd
      pair_law := ?_
      independent := indepFun_const_left _ _
      Tape := ι × Fin 3
      sample := triples ι
      sample_law := ?_ }
  · intro b
    have h1 : (fun w : (ι → G) × (κ → G) => ((default : ι → G), w.2)) = id := by
      funext w
      exact Prod.ext (Subsingleton.elim _ _) rfl
    rw [h1]
    exact MeasurePreserving.id _
  · rw [← fair_coins, joint_fst ι r]
    exact fair_equiv _

end Free

section Complete

variable {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]

/-- If there are no entries on the right, the entire constraint is on the left. -/
def appendEmpty (ι κ : Type) [Fintype ι] [Fintype κ] [IsEmpty κ] (i : Bool) (h : G) :
    Legal ι i h ≃ Pair ι κ i h where
  toFun x := ⟨(x.1,default), by simpa [total] using x.2⟩
  invFun p := ⟨p.1.1, by simpa [total] using p.2⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))

instance nonempty_pair_left [Nonempty ι] [IsEmpty κ] {i : Bool} {h : G} :
    Nonempty (Pair ι κ i h) :=
  Nonempty.map (appendEmpty ι κ i h) (by infer_instance)

def fillLeft (l : ι) (i : Bool) (h : G) (x : BitPositions l → Bool) : ι → G :=
  ((encodeBits l i h).symm x).1

theorem fillLeft_measure [IsEmpty κ] (l : ι) (i : Bool) (h : G) :
    MeasurePreserving (fun x => (fillLeft l i h x, (default : κ → G)))
      (fair _) (jointLaw ι κ i h) := by
  let _ : Nonempty ι := ⟨l⟩
  exact (jointLaw_val i h).comp
    (fair_equiv ((encodeBits l i h).symm.trans (appendEmpty ι κ i h)))

/-- The fully seen edge with no right positions is the only block where the
left sampler needs the secret and shared sum. -/
noncomputable def leftOnly (l : ι) (κ : Type) [Fintype κ] [DecidableEq κ] [IsEmpty κ]
    (i : Bool) (h : G) : Block (jointLaw ι κ i h) := by
  let D := BitPositions l → Bool
  have hpair := fillLeft_measure (κ := κ) l i h
  refine
    { Source := D × D
      P := fair _
      L := fun b w => fillLeft l i h (if b then w.2 else w.1)
      R := fun _ => default
      pair_law := ?_
      independent := ?_
      Tape := BitPositions l
      sample := fillLeft l i h
      sample_law := ?_ }
  · intro b
    rw [fair_prod]
    cases b
    · exact hpair.comp measurePreserving_fst
    · exact hpair.comp measurePreserving_snd
  · have hi : IndepFun (@Prod.fst D D) Prod.snd (fair _) := by
      apply Uniform.indep
      intro g
      rfl
    exact hi.comp (measurable_of_countable (fillLeft l i h)) (measurable_of_countable (fillLeft l i h))
  · rw [← fair_coins, ← hpair.map_eq, Measure.map_map measurable_fst hpair.measurable]
    exact ⟨measurable_of_countable _, rfl⟩

end Complete

end Block
end PFJ.Cyclic

namespace PFJ.Cyclic

/-- Unused tape positions may be dropped by an arbitrary injection. -/
theorem coin_embedding {D T : Type} (p : D ↪ T) :
    MeasurePreserving (fun (r : T → Bool) j => r (p j))
      (Martin.coinMeasure T) (Martin.coinMeasure D) := by
  let e := Equiv.ofInjective p p.injective
  let m := MeasurableEquiv.piCongrLeft (fun _ : range p => Bool) e
  have h1 : MeasurePreserving (fun (r : T → Bool) (j : range p) => r j)
      (Martin.coinMeasure T) (Martin.coinMeasure (range p)) :=
    ⟨measurable_pi_iff.mpr (fun j => measurable_pi_apply j.1),
      Measure.infinitePi_map_restrict' (fun _ : T => Martin.fairBit) (I := range p)⟩
  have h2 : MeasurePreserving m (Martin.coinMeasure D) (Martin.coinMeasure (range p)) :=
    ⟨m.measurable, Measure.infinitePi_map_piCongrLeft (fun _ : range p => Martin.fairBit) e⟩
  apply ((MeasurePreserving.symm m h2).comp h1).congr
    (measurable_pi_iff.mpr fun j => measurable_pi_apply (p j))
  refine Filter.Eventually.of_forall fun r => ?_
  apply m.injective
  rw [Function.comp_apply, MeasurableEquiv.apply_symm_apply]
  funext j
  obtain ⟨i, rfl⟩ := e.surjective j
  exact (MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Bool) e (fun k => r (p k)) i).symm

namespace Block

variable {E : Type} {A B : E → Type} [∀ e, MeasurableSpace (A e)] [∀ e, MeasurableSpace (B e)]
  {μ : ∀ e, Measure (A e × B e)} [∀ e, IsProbabilityMeasure (μ e)] (K : ∀ e, Block (μ e))

/-- A measurable assembly of the left blocks, sampled from Martin's fair coin.
The enumeration of the used positions need only be injective for this law. -/
theorem oracle_measure (p : Positions K ↪ ℕ)
    {D : (∀ e, A e) → Martin.Computability.Oracle} (hD : Measurable D) :
    MeasurePreserving (fun r => D (read K (fun j => r (p j)))) Martin.fairCoin
      ((Measure.infinitePi μ).map fun x => D (fun e => (x e).1)) := by
  have hm : Measurable (fun (x : ∀ e, A e × B e) e => (x e).1) :=
    measurable_pi_iff.mpr (fun e => measurable_fst.comp (measurable_pi_apply e))
  have ha : MeasurePreserving D ((Measure.infinitePi μ).map (fun x e => (x e).1))
      ((Measure.infinitePi μ).map fun x => D (fun e => (x e).1)) :=
    ⟨hD, Measure.map_map hD hm⟩
  exact ha.comp ((read_measure K).comp (coin_embedding p))

end Block
end PFJ.Cyclic

namespace PFJ.Cyclic

/-- A block readout whose exposed bits are jointly unbiased. -/
structure Readout {X : Type} [MeasurableSpace X] (μ : Measure X) where
  Bits : Type
  encode : X → Bits → Bool
  law : MeasurePreserving encode μ (Martin.coinMeasure Bits)

namespace Readout

variable {α : Type} [Fintype α] [DecidableEq α]

/-- For an incomplete edge read the triples in place, with no secret input. -/
noncomputable def proper (p : α → Prop) [DecidablePred p] (j : α) (hj : ¬p j)
    (i : Bool) (h : G) : Readout (fair (Legal α i h)) where
  Bits := Subtype p × Fin 3
  encode x := (Block.triples (Subtype p)).symm (fun a => x.1 a)
  law := by
    rw [← fair_coins]
    exact (fair_equiv (Block.triples (Subtype p)).symm).comp (proper_measure p j hj i h)

/-- For a full edge keep the free triples and the two-bit index of the total. -/
noncomputable def full (j : α) (i : Bool) (h : G) : Readout (fair (Legal α i h)) where
  Bits := BitPositions j
  encode := encodeBits j i h
  law := by
    rw [← fair_coins]
    exact encodeBits_measure j i h

/-- Entire private fair blocks, for instance free address tails. -/
noncomputable def privateBits (T : Type) : Readout (Martin.coinMeasure T) where
  Bits := T
  encode := id
  law := MeasurePreserving.id _

variable {E : Type} {X : E → Type} [∀ e, MeasurableSpace (X e)]
    {μ : ∀ e, Measure (X e)} [∀ e, IsProbabilityMeasure (μ e)] (V : ∀ e, Readout (μ e))

abbrev Positions := Σ e, (V e).Bits

def extract (x : ∀ e, X e) (p : Positions V) : Bool := (V p.1).encode (x p.1) p.2

/-- Across arbitrary mixtures of full edges, partial edges and private tails,
the disjoint union of their readouts has exactly the fair product law. -/
theorem extract_measure :
    MeasurePreserving (extract V) (Measure.infinitePi μ)
      (Martin.coinMeasure (Positions V)) := by
  let c := MeasurableEquiv.piCurry (fun (e : E) (_ : (V e).Bits) => Bool)
  have hh : MeasurePreserving c.symm (Measure.infinitePi fun e => Martin.coinMeasure (V e).Bits)
      (Martin.coinMeasure (Positions V)) :=
    ⟨c.symm.measurable, Measure.infinitePi_map_piCurry_symm
      (fun (e : E) (_ : (V e).Bits) => Martin.fairBit)⟩
  have h : MeasurePreserving (fun (x : ∀ e, X e) e => (V e).encode (x e))
      (Measure.infinitePi μ) (Measure.infinitePi fun e => Martin.coinMeasure (V e).Bits) := by
    refine ⟨measurable_pi_iff.mpr (fun e =>
      (V e).law.measurable.comp (measurable_pi_apply e)), ?_⟩
    rw [Measure.infinitePi_map_pi μ (f := fun e => (V e).encode)
      (fun e => (V e).law.measurable)]
    exact congrArg Measure.infinitePi (funext fun e => (V e).law.map_eq)
  exact hh.comp h

theorem oracle_measure (p : ℕ ↪ Positions V) :
    MeasurePreserving (fun x n => extract V x (p n)) (Measure.infinitePi μ) Martin.fairCoin :=
  (coin_embedding p).comp (extract_measure V)

end Readout

end PFJ.Cyclic

namespace PFJ.Cyclic

section Incomplete

variable {α ρ ι κ : Type} [Fintype α] [Fintype ρ] [Fintype ι] [Fintype κ]
  [DecidableEq α] [DecidableEq ρ] [DecidableEq ι] [DecidableEq κ]

/-- Dropping at least one coordinate permits any injective reindexing of the rest. -/
theorem proper_embedding (f : ρ ↪ α) (j : α) (hj : j ∉ range f)
    (i : Bool) (h : G) :
    MeasurePreserving (fun x : Legal α i h => fun t => x.1 (f t)) (fair _) (fair _) := by
  classical
  let _ : Fintype {t // t ∈ range f} := Subtype.fintype (fun t => t ∈ range f)
  let q : ρ ≃ {t // t ∈ range f} := Equiv.ofInjective f f.injective
  let e := Equiv.arrowCongr q.symm (Equiv.refl G)
  exact (fair_equiv e).comp (proper_measure (fun t => t ∈ range f) j hj i h)

/-- When the two faces together miss a position, the shared and both
exclusive lists are freely sampled, including when some lists are empty. -/
theorem partial_measure (f : ρ ⊕ ι ⊕ κ ↪ α) (j : α) (hj : j ∉ range f)
    (i : Bool) (h : G) :
    MeasurePreserving (fun x : Legal α i h => expose (Equiv.refl (ρ ⊕ ι ⊕ κ)) (x.1 ∘ f))
      (fair _) ((fair (ρ → G)).prod (fair ((ι → G) × (κ → G)))) := by
  rw [← fair_prod]
  exact (fair_equiv (expose (Equiv.refl (ρ ⊕ ι ⊕ κ)))).comp (proper_embedding f j hj i h)

theorem partial_section (f : ρ ⊕ ι ⊕ κ ↪ α) (j : α) (hj : j ∉ range f)
    (i : Bool) (h : G) (s : ρ → G) (T : Set ((ι → G) × (κ → G))) :
    fair (Legal α i h) {x | (expose (Equiv.refl (ρ ⊕ ι ⊕ κ)) (x.1 ∘ f)).1 = s ∧
      (expose (Equiv.refl (ρ ⊕ ι ⊕ κ)) (x.1 ∘ f)).2 ∈ T} =
        fair (ρ → G) {s} * fair ((ι → G) × (κ → G)) T := by
  have hS : MeasurableSet ({s} ×ˢ T) :=
    (measurableSet_singleton s).prod (to_countable T).measurableSet
  have hh := (partial_measure f j hj i h).measure_preimage hS.nullMeasurableSet
  rw [Measure.prod_prod] at hh
  exact hh

end Incomplete

end PFJ.Cyclic

namespace PFJ.Cyclic.Block

open Martin.Computability

variable {E : Type} {A B : E → Type} [∀ e, MeasurableSpace (A e)] [∀ e, MeasurableSpace (B e)]
  {μ : ∀ e, Measure (A e × B e)} [∀ e, IsProbabilityMeasure (μ e)] (K : ∀ e, Block (μ e))

/-- The common-computation conclusion for arbitrary mixtures of the verified
edge and private-address blocks. Only the explicit left readout needs to be
computable relative to the base and its fresh tape. -/
theorem ae_common [∀ e, Countable (A e)] (p : Positions K ↪ ℕ)
    {D : (∀ e, A e) → Oracle} {F : (∀ e, B e) → Oracle}
    (hD : Measurable D) (hF : Measurable F) (z z' : Oracle)
    (hs : ∀ᵐ r ∂Martin.fairCoin, Reduces (D (read K (fun j => r (p j)))) (join z r)) :
    ∀ᵐ x ∂Measure.infinitePi μ, ∀ w,
      Reduces w (join z (D (fun e => (x e).1))) →
      Reduces w (join z' (F (fun e => (x e).2))) → Reduces w z :=
  PFJ.TuringLocalization.ae_common (fun e => (K e).pair_law) (fun e => (K e).independent)
    hD hF z z' (oracle_measure K p hD) hs

end PFJ.Cyclic.Block

import IUGeneric
import IUActualGround

/-!
# From actual ground names to total Borel readouts

Natural numbers are literally the positive cylinder conditions. We can thus
take the Boolean joins of the natural rows of the producer's table. Conversely
a ground sequence of codes defines a single nice name by restricting the
sequence to the positive carrier. Its valuation agrees at every random point.
-/
noncomputable section
namespace IU1082
open IUActualGroundForcing ZFSet MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open scoped Classical

variable {M : ZFSet.{0}}

theorem truth_of_models (P : InternalForcing M) (hM : ModelsGround M) : Truth P where
  eq hg hσ _ hτ _ := ground_atomic_eq P hM hg hσ hτ
  mem hg hσ _ hτ _ := ground_atomic_mem P hM hg hσ hτ
  table hτ _ := (ground_table P hM hτ).1
  read hg hτ _ := (ground_table P hM hτ).2.2 _ hg

def evaluate (c : ℕ → Code) (x : Cantor) : Cantor := fun n => decide (x ∈ (c n).denote)

theorem evaluate_measurable (c : ℕ → Code) : Measurable (evaluate c) := by
  apply Measurable.of_eval
  intro n
  have h : Measurable (fun x : Cantor => if x ∈ (c n).denote then true else false) :=
    Measurable.ite (c n).measurable measurable_const measurable_const
  simpa [evaluate] using h

theorem bit_positive (n : ℕ) : fairHaar (Code.bit n).denote ≠ 0 := by
  let : Measure.IsOpenPosMeasure fairHaar := by unfold fairHaar; infer_instance
  have hop : IsOpen (Code.bit n).denote :=
    (isOpen_discrete ({true} : Set Bool)).preimage (continuous_apply n : Continuous
      (fun x : Cantor => x n))
  exact (hop.measure_pos fairHaar ⟨fun _ => true,rfl⟩).ne'

namespace RandomModel

variable (A : RandomModel M)

theorem nat_condition (n : ℕ) : nat n ∈ A.P.carrier := by
  obtain ⟨p,hp⟩ := A.all (.bit n) (A.nat_mem n) (bit_positive n)
  have e := A.raw p
  rw [hp] at e
  change nat n = p.val at e
  rw [e]
  exact p.property

/-- A literal hereditary name for an arbitrary ground sequence of codes. -/
theorem bits_hn (s : ℕ → ZFSet.{0}) : HereditaryName A.P (bitsName A.P s) := by
  rw [hereditaryName_iff]
  intro e he
  obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp he
  exact ⟨_,⟨_,i.property⟩,rfl,check_hn _ _⟩

theorem bits_val (c : ℕ → Code) (hc : graph (fun n => (c n).raw) ∈ M)
    {x : Cantor} (hx : x ∈ R M) :
    val A.P (A.G x) (bitsName A.P (fun n => (c n).raw)) = real (evaluate c x) := by
  apply ZFSet.ext
  intro z
  rw [mem_val]
  constructor
  · rintro ⟨σ,p,h,hp,rfl⟩
    obtain ⟨i,e⟩ := ZFSet.mem_range.mp h
    obtain ⟨e₁,e₂⟩ := pair_injective e
    have ec : c i.val = A.rep p := Code.raw_injective (e₂.trans (A.raw p).symm)
    rw [← e₁,val_check _ (A.generic hx),mem_real]
    exact decide_eq_true (show x ∈ (c i.val).denote from ec.symm ▸ hp)
  · intro hz
    obtain ⟨i,rfl⟩ := ZFSet.mem_range.mp hz
    have ht : x ∈ (c i.val).denote := of_decide_eq_true i.property
    obtain ⟨p,hp,he⟩ := A.below hx (show (c i.val).raw ∈ M from A.graph_mem hc i.val) ht
    have e : (c i.val).raw = p.val := he ▸ A.raw p
    refine ⟨checkName A.P (nat i.val),p,?_,hp,(val_check _ (A.generic hx) _).symm⟩
    exact ZFSet.mem_range.mpr ⟨⟨i.val,show (c i.val).raw ∈ A.P.carrier by rw [e]; exact p.property⟩,congrArg _ e⟩

theorem eval_mem (c : ℕ → Code) (hc : graph (fun n => (c n).raw) ∈ M)
    {x : Cantor} (hx : x ∈ R M) : real (evaluate c x) ∈ A.ext x :=
  (mem_extension _ _ _).mpr ⟨_,A.restrict_mem hc,A.bits_hn _,(A.bits_val c hc hx).symm⟩

theorem self_mem {x : Cantor} (hx : x ∈ R M) : real x ∈ A.ext x := by
  have e : evaluate Code.bit x = x := by
    funext n
    apply Bool.eq_iff_iff.mpr
    rw [evaluate,decide_eq_true_eq]
    rfl
  simpa only [e] using A.eval_mem Code.bit A.id_mem hx

/-- Uniform interpretation of a name on all inputs on which its value is a
real. Even for other names all the membership bits are still correct. -/
theorem read_name (T : Truth A.P) {τ : ZFSet.{0}} (hτ : τ ∈ M) (hn : HereditaryName A.P τ) :
    ∃ c : ℕ → Code, graph (fun n => (c n).raw) ∈ M ∧
      ∀ x, x ∈ R M → ∀ n, (evaluate c x n = true ↔ nat n ∈ val A.P (A.G x) τ) := by
  obtain ⟨c,hc,h⟩ := A.row_joins (T.table hτ hn)
  refine ⟨c,hc,fun x hx n => ?_⟩
  rw [evaluate,decide_eq_true_eq,(h n).2 x hx]
  exact (T.read (A.generic hx) hτ hn ⟨nat n,A.nat_condition n⟩).symm

theorem read_real (T : Truth A.P) {τ : ZFSet.{0}} (hτ : τ ∈ M) (hn : HereditaryName A.P τ) :
    ∃ c : ℕ → Code, graph (fun n => (c n).raw) ∈ M ∧
      ∀ x, x ∈ R M → ∀ y, real y = val A.P (A.G x) τ → evaluate c x = y := by
  obtain ⟨c,hc,h⟩ := A.read_name T hτ hn
  refine ⟨c,hc,fun x hx y hy => ?_⟩
  funext n
  apply Bool.eq_iff_iff.mpr
  rw [h x hx,← hy,mem_real]

/-- The external enumeration is over actual ground names that have real
values throughout the random domain. -/
abbrev RealName := {τ : ↥M // HereditaryName A.P τ.val ∧
  ∀ x ∈ R M, ∃ y, real y = val A.P (A.G x) τ.val}

def nameOf (c : ℕ → Code) (hc : graph (fun n => (c n).raw) ∈ M) : A.RealName :=
  ⟨⟨_,A.restrict_mem hc⟩,A.bits_hn _,fun _ hx => ⟨_,(A.bits_val c hc hx).symm⟩⟩

theorem normalize (T : Truth A.P) {x y : Cantor} (hx : x ∈ R M) (hy : real y ∈ A.ext x) :
    ∃ τ : A.RealName, real y = val A.P (A.G x) τ.val.val := by
  obtain ⟨τ,hτ,hn,he⟩ := (mem_extension _ _ _).mp hy
  obtain ⟨c,hc,h⟩ := A.read_real T hτ hn
  refine ⟨A.nameOf c hc,?_⟩
  exact (congrArg real (h x hx y he).symm).trans (A.bits_val c hc hx).symm

theorem bank (T : Truth A.P) :
    ∃ θ : ℕ → Cantor → Cantor, (∀ i, Measurable (θ i)) ∧
      (∀ x y, x ∈ R M → (real y ∈ A.ext x ↔ ∃ i, θ i x = y)) ∧
      (∀ i, ∃ c : ℕ → Code, graph (fun n => (c n).raw) ∈ M ∧
        θ i = fun x n => decide (x ∈ (c n).denote)) := by
  let := A.count
  have : Nonempty A.RealName := ⟨A.nameOf Code.bit A.id_mem⟩
  obtain ⟨e,he⟩ := exists_surjective_nat A.RealName
  choose c hc h using fun i => A.read_real T (e i).val.property (e i).property.1
  refine ⟨fun i => evaluate (c i),fun i => evaluate_measurable _,?_,
    fun i => ⟨c i,hc i,rfl⟩⟩
  intro x y hx
  constructor
  · intro hy
    obtain ⟨τ,hτ⟩ := A.normalize T hx hy
    obtain ⟨i,rfl⟩ := he τ
    exact ⟨i,h i x hx y hτ⟩
  · rintro ⟨i,rfl⟩
    exact A.eval_mem (c i) (hc i) hx

/-- Exact identity at every generic in the domain, without exceptional sets. -/
theorem realization (hM : ModelsGround M) {x y : Cantor} (hx : x ∈ R M) :
    A.InExt x y ↔ ∃ c : ℕ → Code, graph (fun n => (c n).raw) ∈ M ∧ evaluate c x = y := by
  constructor
  · intro hy
    obtain ⟨τ,hτ,hn,he⟩ := (mem_extension _ _ _).mp hy
    obtain ⟨c,hc,h⟩ := A.read_real (truth_of_models A.P hM) hτ hn
    exact ⟨c,hc,h x hx y he⟩
  · rintro ⟨c,hc,rfl⟩
    exact A.eval_mem c hc hx

end RandomModel
end IU1082

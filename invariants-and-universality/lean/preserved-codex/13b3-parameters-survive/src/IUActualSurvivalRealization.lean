import IUActualSurvivalTerms
import IUActualSurvivalBlocks
import IUActualSurvivalTransfer

/-!
# Realizations of the candidate diagrams

Both diagrams are evaluated on the very same bounded block from the
certificate. The carrier realized by all functional expressions is a
subset of the actual relative level. It is closed under every definable
selector, and is an elementary substructure when selectors are available.
-/

noncomputable section
namespace IU.CardinalFoundation.Survival
open FirstOrder FirstOrder.Language Relative Mark CutTemplate
open Silver (DiagramSet)
universe u v

variable {A M x s R D : ZFSet.{u}} {θ c b δ : Ordinal.{u}} {I : Type v} {n : ℕ}

def generated (ρ : Letter A c I → ↥(levels A θ)) : ZFSet.{u} :=
  ZFSet.sep (fun x => ∃ t : Expression A θ c I, (t.eval ρ).val = x) (levels A θ)

theorem generated_sub (ρ : Letter A c I → ↥(levels A θ)) : generated ρ ⊆ levels A θ :=
  ZFSet.sep_subset

theorem mem_generated {ρ : Letter A c I → ↥(levels A θ)} :
    x ∈ generated ρ ↔ ∃ t : Expression A θ c I, (t.eval ρ).val = x :=
  ZFSet.mem_sep.trans ⟨And.right, fun h => ⟨by obtain ⟨t,rfl⟩ := h; exact (t.eval ρ).prop,h⟩⟩

theorem letter_mem (ρ : Letter A c I → ↥(levels A θ)) (i : Letter A c I) :
    (ρ i).val ∈ generated ρ := by
  let := structureOn A (levels A θ)
  let φ : language.Formula (Fin (1+1)) := (Term.var 0).equal (.var 1)
  have h : Graph A θ φ (fun v => v 0) := fun _ _ => Formula.realize_equal
  exact mem_generated.mpr ⟨⟨1,fun _ => i,φ,fun v => v 0,h⟩,rfl⟩

section
variable [LinearOrder I]

/-- Equality and membership are read from the proposed diagram. The
quotient by the diagram's equality maps bijectively onto the actual
range, with the given membership relation. -/
def Realized (b : Ordinal.{u}) (R D : ZFSet.{u}) (ρ : Letter A c I → ↥(levels A θ)) : Prop :=
  let X := Expression A θ c I
  let V := fun t : X => (t.eval ρ).val
  (∀ t s : X, (Query b R D t s membershipQuery ↔ V t ∈ V s) ∧
    (Query b R D t s equalityQuery ↔ V t = V s)) ∧
  WellFounded (fun t s : X => V t ∈ V s) ∧
  WellFounded (fun t s : X => Query b R D t s membershipQuery) ∧
  ∃ r : Setoid X, ∃ e : Quotient r ≃ ↥(generated ρ),
    (∀ t, (e (Quotient.mk r t)).val = V t) ∧
    (∀ t s, Quotient.mk r t = Quotient.mk r s ↔ Query b R D t s equalityQuery) ∧
    (∀ t s, (e (Quotient.mk r t)).val ∈ (e (Quotient.mk r s)).val ↔
      Query b R D t s membershipQuery) ∧
    WellFounded (fun t s => (e t).val ∈ (e s).val)

theorem Points.realized {C : ZFSet.{u} → Prop} (cl : Points θ A C)
    (rep : Silver.Representatives C c b R) {e : I → Ordinal.{u}}
    (inc : StrictMono e) (high : ∀ i, c ≤ e i) (pts : ∀ i, C (e i).toZFSet) :
    Realized b R (DiagramSet A (levels A c) R (levels A b)) (letterValue cl rep.1 pts) := by
  let ρ := letterValue cl rep.1 pts
  let V (t : Expression A θ c I) : generated ρ := ⟨_,mem_generated.mpr ⟨t,rfl⟩⟩
  obtain ⟨read,wf,rel⟩ := cl.term_model rep inc high pts (fun t : Expression A θ c I => t)
  let r := Setoid.ker V
  let q : Quotient r → ↥(generated ρ) := Quotient.lift V (fun _ _ h => h)
  have bij : Function.Bijective q := by
    constructor
    · intro x y
      induction x using Quotient.inductionOn with
      | _ x =>
        induction y using Quotient.inductionOn with
        | _ y => exact fun h => Quotient.sound h
    · intro x
      obtain ⟨t,h⟩ := mem_generated.mp x.prop
      exact ⟨Quotient.mk r t,Subtype.ext h⟩
  let f := Equiv.ofBijective q bij
  refine ⟨read,wf,rel,r,f,fun _ => rfl,?_,fun t s => (read t s).1.symm,?_⟩
  · exact fun t s => (f.injective.eq_iff.symm.trans Subtype.ext_iff).trans (read t s).2.symm
  · exact InvImage.wf (fun z => (f z).val) ZFSet.mem_wf

end

/-- The block's two set codes are in the very universe in which the
candidate is being tested. -/
structure Block (p : Certificate M θ x s) (δ : Ordinal.{u}) where
  index : Set.Iio δ → Ordinal.{u}
  increasing : StrictMono index
  graph : blockGraph index ∈ M
  image : blockImage index ∈ M
  high : ∀ i, p.c < index i
  points : ∀ i, p.C (index i).toZFSet
  bound : ∃ t < θ, ∀ i, index i < t

theorem Certificate.block (p : Certificate M θ x s) (hd : δ < θ) : Nonempty (Block p δ) := by
  obtain ⟨f,inc,hg,hr,t,ht,h⟩ := p.blocks p.c (p.good.lt p.reps.1) δ hd
  exact ⟨⟨f,inc,hg,hr,fun i => (h i).1,fun i => (h i).2.2,t,ht,fun i => (h i).2.1⟩⟩

namespace Block
variable {p : Certificate M θ x s} (a : Block p δ)

def letters := letterValue p.decoded p.reps.1 a.points
def coded := letterValue p.good p.reps.1 a.points

theorem realizes : Realized p.b p.R s a.letters ∧
    Realized p.b p.R (DiagramSet p.B (levels p.B p.c) p.R (levels p.B p.b)) a.coded := by
  have hi (i) := (a.high i).le
  have real := p.decoded.realized p.reps a.increasing hi a.points
  rw [← p.signed] at real
  exact ⟨real,p.good.realized p.reps a.increasing hi a.points⟩

end Block

/-- Simultaneous composition. Each input uses its own finite support.
Flatten the disjoint union of the support lists, keeping repetitions. -/
theorem generated_pick (F : Selectors A (levels A θ)) (ρ : Letter A c I → ↥(levels A θ))
    (φ : language.Formula (Fin (n+1))) (v : Fin n → ↥(levels A θ))
    (hv : ∀ j, (v j).val ∈ generated ρ) : (F.pick φ v).val ∈ generated ρ := by
  choose t ht using fun j => mem_generated.mp (hv j)
  let K := Σ j : Fin n, Fin (t j).arity
  let r := Fintype.equivFin K
  let w (k : K) := (t k.fst).slots k.snd
  let slots := w ∘ r.symm
  let arg (j : Fin n) : skolemLanguage.{u}.Term (Fin (Fintype.card K)) :=
    .func ⟨(t j).graph⟩ (fun i => .var (r ⟨j,i⟩))
  let term : skolemLanguage.{u}.Term (Fin (Fintype.card K)) := .func ⟨φ⟩ arg
  let := F.interpret
  have ev (j : Fin n) : (arg j).realize (ρ ∘ slots) = v j := by
    change F.pick (t j).graph (fun i => ρ (slots (r ⟨j,i⟩))) = v j
    have re : (fun i => ρ (slots (r ⟨j,i⟩))) = ρ ∘ (t j).slots := by
      funext i
      simp only [slots,Function.comp_apply,Equiv.symm_apply_apply]
      rfl
    rw [re]
    have g := (t j).valid (ρ ∘ (t j).slots)
    exact ((g _).mp (F.spec _ _ ⟨_,(g _).mpr rfl⟩)).trans (Subtype.ext (ht j))
  refine mem_generated.mpr ⟨Expression.skolem F term slots,?_⟩
  change (F.pick φ (fun j => (arg j).realize (ρ ∘ slots))).val = _
  rw [funext ev]

/-- The range with its actual membership and predicate is elementary.
No transitivity of that range is asserted or required. -/
theorem generated_elementary (F : Selectors A (levels A θ))
    (ρ : Letter A c I → ↥(levels A θ)) :
    Elementary A (generated ρ) A (levels A θ) := by
  let h := generated_sub ρ
  apply elementary_of_witnesses h
  intro J _ φ v x hx
  let := Fintype.ofFinite J
  let e := Fintype.equivFin J
  let u := inclusion h ∘ v
  let args := u ∘ e.symm
  let ψ := φ.relabel (Sum.elim (Fin.succ ∘ e) (fun _ => 0))
  let := structureOn A (levels A θ)
  have spec (y : levels A θ) :
      ψ.Realize (Fin.cons y args) ↔ φ.Realize (Sum.elim u (fun _ => y)) := by
    unfold ψ
    rw [Formula.realize_relabel]
    have eq : Fin.cons (α := fun _ => ↥(levels A θ)) y args ∘
        Sum.elim (Fin.succ ∘ e) (fun _ : Fin 1 => 0) = Sum.elim u (fun _ => y) := by
      funext i
      cases i with
      | inl j => simp [args]
      | inr j => rfl
    rw [eq]
  exact ⟨⟨_,generated_pick F ρ ψ args (fun j => (v (e.symm j)).prop)⟩,
    (spec _).mp (F.spec ψ args ⟨x,(spec x).mpr hx⟩)⟩


/-- The bounds needed for selectors already follow from the blocks and
the infinite bounded representative list of a certificate. -/
theorem Certificate.height (p : Certificate M θ x s) : Height θ := by
  refine ⟨?_,?_,?_⟩
  · rw [Ordinal.isSuccLimit_iff,Order.isSuccPrelimit_iff_succ_lt]
    refine ⟨(lt_of_le_of_lt bot_le p.small).ne',?_⟩
    intro a ha
    obtain ⟨_,hi,t,_⟩ := p.good.2.1 _ ha
    exact (Order.succ_le_of_lt t).trans_lt hi
  · obtain ⟨t,_,mono,bd⟩ := p.good.rep_sequence p.reps
    refine lt_of_le_of_lt (Ordinal.omega0_le.mpr ?_) (p.good.lt p.reps.2.1)
    intro n
    have h : (n : Ordinal.{u}) ≤ t n := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.cast_succ]
        exact Order.succ_le_of_lt (ih.trans_lt (mono (Nat.lt_succ_self n)))
    exact h.trans (bd n).2.2.le
  · intro a ha b hb
    obtain ⟨f,mono,_,_,t,ht,h⟩ := p.blocks a ha b hb
    have step (i : Set.Iio b) : a + i.val ≤ f i := by
      induction i using WellFoundedLT.induction with
      | ind i ih =>
        have eq := Ordinal.add_sub_cancel_of_le (h i).1.le
        by_contra! lt
        have j : f i - a < i.val := (add_lt_add_iff_left a).mp (by rwa [eq])
        let k : Set.Iio b := ⟨_,j.trans i.prop⟩
        have less : k < i := j
        exact (mono less).not_ge (eq.symm.le.trans (ih k less))
    have ad : a ≤ max a t := le_max_left _ _
    have eq := Ordinal.add_sub_cancel_of_le ad
    refine lt_of_le_of_lt ?_ (max_lt ha ht)
    by_contra! lt
    have l : max a t - a < b := (add_lt_add_iff_left a).mp (by rwa [eq])
    let i : Set.Iio b := ⟨_,l⟩
    exact (h i).2.1.not_ge ((le_max_right a t).trans (eq.symm.le.trans (step i)))

theorem Block.coded_elementary {p : Certificate M θ x s} (a : Block p δ) :
    Elementary p.B (generated a.coded) p.B (levels p.B θ) := by
  obtain ⟨F⟩ := (relativeWorld p.height p.good).selectors rfl (predicate_mem p.height p.small p.sub)
  exact generated_elementary F _

/-- An initial range generated by all the fixed objects and just the
indices strictly preceding a. -/
def initialRange (ρ : Letter A c (Set.Iio δ) → ↥(levels A θ)) (a : Ordinal.{u}) : ZFSet.{u} :=
  generated (I := {i : Set.Iio δ // i.val < a}) (ρ ∘ Sum.map id Subtype.val)

def Before (a : Ordinal.{u}) (t : Expression A θ c (Set.Iio δ)) :=
  ∀ j i, t.slots j = .inr i → i.val < a

theorem mem_prefix {ρ : Letter A c (Set.Iio δ) → ↥(levels A θ)} {a : Ordinal.{u}} :
    x ∈ initialRange ρ a ↔ ∃ t : Expression A θ c (Set.Iio δ), (t.eval ρ).val = x ∧ Before a t := by
  rw [initialRange,mem_generated]
  constructor
  · rintro ⟨t,rfl⟩
    let slots : Fin t.arity → Letter A c (Set.Iio δ) := Sum.map id Subtype.val ∘ t.slots
    refine ⟨⟨t.arity,slots,t.graph,t.fn,t.valid⟩,rfl,?_⟩
    intro j i eq
    change slots j = .inr i at eq
    unfold slots at eq
    rw [Function.comp_apply] at eq
    cases h : t.slots j with
    | inl v => rw [h] at eq; contradiction
    | inr v =>
      rw [h] at eq
      exact (Sum.inr.inj eq) ▸ v.prop
  · rintro ⟨t,rfl,low⟩
    have slot (j) : ∃ y : Letter A c {i : Set.Iio δ // i.val < a},
        Sum.map id Subtype.val y = t.slots j := by
      cases h : t.slots j with
      | inl v => exact ⟨.inl v,rfl⟩
      | inr i => exact ⟨.inr ⟨i,low j i h⟩,rfl⟩
    choose y hy using slot
    refine ⟨⟨t.arity,y,t.graph,t.fn,t.valid⟩,?_⟩
    have eq : (ρ ∘ Sum.map id Subtype.val) ∘ y = ρ ∘ t.slots :=
      funext fun j => congrArg ρ (hy j)
    exact congrArg (fun f => (t.fn f).val) eq

theorem prefix_mono (ρ : Letter A c (Set.Iio δ) → ↥(levels A θ)) {a b : Ordinal.{u}} (h : a ≤ b) :
    initialRange ρ a ⊆ initialRange ρ b := by
  intro x hx
  obtain ⟨t,rfl,low⟩ := mem_prefix.mp hx
  exact mem_prefix.mpr ⟨t,rfl,fun j i eq => (low j i eq).trans_le h⟩

theorem prefix_top (ρ : Letter A c (Set.Iio δ) → ↥(levels A θ)) : initialRange ρ δ = generated ρ := by
  apply ZFSet.ext
  intro x
  rw [mem_prefix,mem_generated]
  exact ⟨fun ⟨t,e,_⟩ => ⟨t,e⟩,fun ⟨t,e⟩ => ⟨t,e,fun _ i _ => i.prop⟩⟩

theorem prefix_elementary (F : Selectors A (levels A θ))
    (ρ : Letter A c (Set.Iio δ) → ↥(levels A θ)) {a b : Ordinal.{u}} (h : a ≤ b) :
    Elementary A (initialRange ρ a) A (initialRange ρ b) := by
  have el (d : Ordinal.{u}) : Elementary A (initialRange ρ d) A (levels A θ) :=
    generated_elementary F _
  let s := prefix_mono ρ h
  exact ⟨s,fun _ φ v => ((el b).choose_spec φ (inclusion s ∘ v)).symm.trans
    ((el a).choose_spec φ v)⟩

theorem prefix_limit (ρ : Letter A c (Set.Iio δ) → ↥(levels A θ))
    {a : Ordinal.{u}} (lim : Order.IsSuccLimit a) :
    x ∈ initialRange ρ a ↔ ∃ b < a, x ∈ initialRange ρ b := by
  constructor
  · intro hx
    obtain ⟨t,rfl,low⟩ := mem_prefix.mp hx
    have bounded (S : Finset (Fin t.arity)) : ∃ b < a, ∀ j ∈ S, ∀ i,
        t.slots j = .inr i → i.val < b := by
      induction S using Finset.induction_on with
      | empty => exact ⟨0,lim.pos,by simp⟩
      | @insert j S _ ih =>
        obtain ⟨b,hb,h⟩ := ih
        obtain ⟨d,hd,l⟩ : ∃ d < a, ∀ i, t.slots j = .inr i → i.val < d := by
          cases e : t.slots j with
          | inl v => exact ⟨0,lim.pos,by simp⟩
          | inr i =>
            refine ⟨_,lim.succ_lt (low j i e),?_⟩
            intro k hk
            rw [← Sum.inr.inj hk]
            exact Order.lt_succ _
        refine ⟨_,max_lt hb hd,?_⟩
        intro k hk i hi
        rcases Finset.mem_insert.mp hk with rfl | u
        · exact (l i hi).trans_le (le_max_right _ _)
        · exact (h k u i hi).trans_le (le_max_left _ _)
    obtain ⟨b,hb,h⟩ := bounded Finset.univ
    exact ⟨b,hb,mem_prefix.mpr ⟨t,rfl,fun j => h j (Finset.mem_univ j)⟩⟩
  · exact fun ⟨_,h,t⟩ => prefix_mono ρ h.le t

theorem Points.initial_bound {C : ZFSet.{u} → Prop} (cl : Points θ A C)
    (hc : C c.toZFSet) {f : Set.Iio δ → Ordinal.{u}}
    (inc : StrictMono f) (high : ∀ j, c < f j) (pts : ∀ j, C (f j).toZFSet)
    (i : Set.Iio δ) :
    initialRange (letterValue cl hc pts) i.val ⊆ levels A (f i) := by
  intro z hz
  obtain ⟨t,rfl,low⟩ := mem_prefix.mp hz
  apply cl.closed_graph (pts i) t.valid
  intro j
  change (letterValue cl hc pts (t.slots j)).val ∈ levels A (f i)
  cases eq : t.slots j with
  | inl v => exact observed.monotone _ (high i).le v.prop
  | inr k => exact (observed.toZFSet_mem_iff _).mpr (inc (show k < i from low j k eq))

namespace Block
variable {p : Certificate M θ x s} (a : Block p δ)

theorem initial_bounds (i : Set.Iio δ) :
    initialRange a.letters i.val ⊆ levels x (a.index i) ∧
    initialRange a.coded i.val ⊆ levels p.B (a.index i) :=
  ⟨p.decoded.initial_bound p.reps.1 a.increasing a.high a.points i,
   p.good.initial_bound p.reps.1 a.increasing a.high a.points i⟩

/-- All earlier fixed objects are really present, including the distinguished
set on the ordinal recoding side. -/
theorem fixed (d : Ordinal.{u}) :
    levels x p.c ⊆ initialRange a.letters d ∧
    levels p.B p.c ⊆ initialRange a.coded d ∧ x ∈ initialRange a.coded d := by
  have sub : levels p.B p.c ⊆ initialRange a.coded d := by
    intro z hz
    unfold initialRange
    exact letter_mem _ (.inl ⟨z,hz⟩)
  refine ⟨?_,sub,sub p.early⟩
  intro z hz
  unfold initialRange
  exact letter_mem _ (.inl ⟨z,hz⟩)

theorem named {j : Ordinal.{u}} (hj : j < p.c) (d : Ordinal.{u}) :
    j.toZFSet ∈ initialRange a.letters d ∧ j.toZFSet ∈ initialRange a.coded d :=
  ⟨(a.fixed d).1 ((observed.toZFSet_mem_iff _).mpr hj),
   (a.fixed d).2.1 ((observed.toZFSet_mem_iff _).mpr hj)⟩

theorem generator (i : Set.Iio δ) :
    (a.index i).toZFSet ∈ generated a.letters ∧ (a.index i).toZFSet ∈ generated a.coded :=
  ⟨letter_mem a.letters (.inr i),letter_mem a.coded (.inr i)⟩

theorem ordinal_before (i : Set.Iio δ) (t : Expression x θ p.c (Set.Iio δ))
    (before : Before i.val t) (ho : (t.eval a.letters).val.IsOrdinal) :
    (t.eval a.letters).val ∈ (a.index i).toZFSet := by
  have h := ZFSet.rank_lt_of_mem ((a.initial_bounds i).1 (mem_prefix.mpr ⟨t,rfl,before⟩))
  rw [observed.rank_eq] at h
  simpa only [ho.toZFSet_rank_eq] using Ordinal.toZFSet_mem_toZFSet_iff.mpr h

/-- The comparison of the earlier and later supports uses the same
predicate and the same selector interpretation. -/
theorem initial_elementary {d e : Ordinal.{u}} (de : d ≤ e) :
    Elementary p.B (initialRange a.coded d) p.B (initialRange a.coded e) := by
  obtain ⟨F⟩ := (relativeWorld p.height p.good).selectors rfl (predicate_mem p.height p.small p.sub)
  exact prefix_elementary F _ de

theorem at_limit (lim : Order.IsSuccLimit δ) (z : ZFSet.{u}) :
    (z ∈ generated a.letters ↔ ∃ d < δ, z ∈ initialRange a.letters d) ∧
    (z ∈ generated a.coded ↔ ∃ d < δ, z ∈ initialRange a.coded d) := by
  rw [← prefix_top a.letters,← prefix_top a.coded]
  exact ⟨prefix_limit _ lim,prefix_limit _ lim⟩

theorem remarkable (i : Set.Iio δ) (t : Expression x θ p.c (Set.Iio δ))
    (w : Fin t.arity → ↥(levels x θ))
    (pat : Silver.Align p.C (levels x (a.index i))
      (Subtype.val ∘ (a.letters ∘ t.slots)) (Subtype.val ∘ w))
    (low : (t.eval a.letters).val ∈ (a.index i).toZFSet) :
    t.eval a.letters = t.fn w :=
  p.decoded.remarkable_graph (a.points i) t.valid _ w pat
    (observed.toZFSet_subset _ _ low)

end Block

/-- The same candidate and signed diagram work for every internal
ordinal. Each block has its graph and image in M. Selector existence
on the ordinal recoding is derived from this certificate. -/
theorem Candidate.realizations (h : Candidate M θ x s) :
    ∃ p : Certificate M θ x s, Uniform M θ p.C ∧
      ∀ δ < θ, ∃ a : Block p δ,
        Realized p.b p.R s a.letters ∧
        Realized p.b p.R (DiagramSet p.B (levels p.B p.c) p.R (levels p.B p.b)) a.coded ∧
        Elementary p.B (generated a.coded) p.B (levels p.B θ) ∧
        (∀ d e, d ≤ e → Elementary p.B (initialRange a.coded d) p.B (initialRange a.coded e)) ∧
        (∀ j < p.c, j.toZFSet ∈ generated a.letters ∧ j.toZFSet ∈ generated a.coded) ∧
        (∀ i, initialRange a.letters i.val ⊆ levels x (a.index i) ∧
          initialRange a.coded i.val ⊆ levels p.B (a.index i)) ∧
        (Order.IsSuccLimit δ → ∀ z,
          (z ∈ generated a.letters ↔ ∃ d < δ, z ∈ initialRange a.letters d) ∧
          (z ∈ generated a.coded ↔ ∃ d < δ, z ∈ initialRange a.coded d)) := by
  obtain ⟨p,u⟩ := h
  refine ⟨p,u,fun δ hd => ?_⟩
  obtain ⟨a⟩ := p.block hd
  refine ⟨a,a.realizes.1,a.realizes.2,a.coded_elementary,fun _ _ => a.initial_elementary,
    ?_,a.initial_bounds,a.at_limit⟩
  intro j hj
  simpa only [prefix_top] using a.named hj δ

end IU.CardinalFoundation.Survival

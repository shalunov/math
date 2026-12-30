import FirstJump.Shifted.Game
import RR.Binary
import RR.Pullback
import RR.Atoms

/-! Shifted presentations. A rational is indexed by a difference of naturals
over a positive natural. The first tape in a name is the shift and its second
tape records the comparison answers. Equality permits either bit. -/

open Set MeasureTheory
open scoped Classical Topology ENNReal
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.Chapter8.MissingMass (join join_continuous)
open InvariantsUniversality.Chapter8.OrdinaryAD
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open RR RR.Enum RR.Transport
namespace FirstJump.Shifted
noncomputable section
set_option maxHeartbeats 250000
set_option maxRecDepth 1400
open RR.Cube (Point cuts code ii dd uu vv side bound_low bound_high)
open RR.Binary (number num bounds num_eq num_num)
open RR.Universal (proj proj_op columns_op)
open InvariantsUniversality.Chapter8.MissingMass (split split_join split_continuous)
open InvariantsUniversality.Chapter8.ClassHitTests (fairHaar_atomless)

def slot (i d u v : ℕ) := Nat.pair i (Nat.pair (d-1) (Nat.pair u v))
def D (k : ℕ) := k.unpair.2.unpair.1 + 1
def U (k : ℕ) := k.unpair.2.unpair.2.unpair.1
def V (k : ℕ) := k.unpair.2.unpair.2.unpair.2

def scalar (t : Tape) := (number t).val

theorem continuous_scalar : Continuous scalar :=
  Real.continuous_ofDigits.comp (continuous_pi fun j =>
    (continuous_of_discreteTopology (f:=RR.Binary.bit)).comp (continuous_apply j))

def lhs (t : Tape) (k : ℕ) : ℝ := D k * scalar t + U k
def rhs (p : Point) (k : ℕ) : ℝ := D k * (p (ii k)).val + V k

def Regular (p : Point) (t : Tape) := ∀ k, lhs t k ≠ rhs p k
def Answer (p : Point) (t r : Tape) :=
  ∀ k, (r k = true → lhs t k ≤ rhs p k) ∧ (r k = false → rhs p k ≤ lhs t k)
def Names (p : Point) (c : Tape) := Answer p (split c).1 (split c).2
def answer (p : Point) (t : Tape) : Tape := fun k => decide (lhs t k < rhs p k)
def nameTape (p : Point) (t : Tape) : Tape := join (t,answer p t)
def Y (b : Tape) (p : Point) (t : Tape) : Tape := join (b,nameTape p t)

theorem answer_correct (p : Point) (t : Tape) : Answer p t (answer p t) := by
  intro k
  simp only [answer,decide_eq_true_eq,decide_eq_false_iff_not]
  exact ⟨le_of_lt,le_of_not_gt⟩

theorem nameTape_correct (p : Point) (t : Tape) : Names p (nameTape p t) := by
  rw [Names,nameTape,split_join]
  exact answer_correct _ _

theorem Names.unique_at_regular {p : Point} {c : Tape} (h : Names p c)
    (r : Regular p (split c).1) : c = nameTape p (split c).1 := by
  have e : (split c).2 = answer p (split c).1 := by
    funext k
    apply Bool.eq_iff_iff.mpr
    rw [answer,decide_eq_true_eq]
    exact ⟨fun e => lt_of_le_of_ne ((h k).1 e) (r k),
      fun a => Bool.eq_true_of_not_eq_false (fun e => (not_le.mpr a) ((h k).2 e))⟩
  unfold nameTape
  rw [← e]
  exact (InvariantsUniversality.Chapter8.MissingMass.join_split c).symm

theorem Y_above (b p t) : ActualTuringLe b (Y b p t) := (join_projects _ _).1

theorem continuous_lhs (k) : Continuous fun t => lhs t k :=
  (continuous_const.mul continuous_scalar).add continuous_const

theorem continuous_rhs (k) : Continuous fun p => rhs p k :=
  (continuous_const.mul (continuous_subtype_val.comp (continuous_apply _))).add continuous_const

theorem regular_borel {α : Type} [MeasurableSpace α] {p : α → Point} {t : α → Tape}
    (hp : Measurable p) (ht : Measurable t) : MeasurableSet {x | Regular (p x) (t x)} := by
  simp only [Regular, Set.ofPred_forall]
  exact MeasurableSet.iInter fun k => (measurableSet_eq_fun
    ((continuous_lhs k).measurable.comp ht) ((continuous_rhs k).measurable.comp hp)).compl

theorem name_borel {α : Type} [MeasurableSpace α] {p : α → Point} {t : α → Tape}
    (hp : Measurable p) (ht : Measurable t) : Measurable fun x => nameTape (p x) (t x) := by
  apply join_continuous.measurable.comp
  apply ht.prodMk
  apply Measurable.of_eval
  intro k
  have m := measurableSet_lt ((continuous_lhs k).measurable.comp ht) ((continuous_rhs k).measurable.comp hp)
  apply measurable_to_countable'
  intro v
  change MeasurableSet {x | decide (lhs (t x) k < rhs (p x) k) = v}
  cases v with
  | true => simpa using m
  | false => simpa only [decide_eq_false_iff_not,Set.compl_ofPred, Function.comp_def] using m.compl

theorem Y_borel {α : Type} [MeasurableSpace α] {b : α → Tape} {p : α → Point} {t : α → Tape}
    (hb : Measurable b) (hp : Measurable p) (ht : Measurable t) :
    Measurable fun x => Y (b x) (p x) (t x) :=
  join_continuous.measurable.comp (hb.prodMk (name_borel hp ht))

theorem names_closed {α : Type} [TopologicalSpace α] {p : α → Point} {c : α → Tape}
    (hp : Continuous p) (hc : Continuous c) : IsClosed {x | Names (p x) (c x)} := by
  have t : Continuous (fun x => (split (c x)).1) := (split_continuous.comp hc).fst
  have r : Continuous (fun x => (split (c x)).2) := (split_continuous.comp hc).snd
  simp only [Names,Answer,Set.ofPred_forall]
  apply isClosed_iInter
  intro k
  have hc' (b : Bool) : IsClosed {x | (split (c x)).2 k ≠ b} :=
    (isClosed_discrete ({b}ᶜ : Set Bool)).preimage ((continuous_apply k).comp r)
  have l := (continuous_lhs k).comp t
  have u := (continuous_rhs k).comp hp
  simp only [imp_iff_not_or]
  exact ((hc' true).union (isClosed_le l u)).inter ((hc' false).union (isClosed_le u l))

private theorem num_inj {t r : Tape} {n : ℕ} (e : num t n = num r n) :
    ∀ i < n, t i = r i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have d : num t n = num r n ∧ t n = r n := by
      rw [num,num,tapeNat,tapeNat] at e
      cases a : t n <;> cases b : r n <;> simp [a,b] at e ⊢ <;> omega
    intro i hi
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl|l
    · exact d.2
    exact ih d.1 _ l

private theorem num_separate {t r : Tape} (h : t ≠ r) :
    ∃ i, ∀ n > i, num t n ≠ num r n := by
  obtain ⟨i,d⟩ := Function.ne_iff.mp h
  exact ⟨i, fun _ hn he => d (num_inj he i hn)⟩

theorem scalar_null (x : ℝ) : fairHaar {t | scalar t = x} = 0 := by
  let _ : NullSingletonClass fairHaar := fairHaar_atomless
  by_cases h : ∃ t, scalar t = x
  · obtain ⟨t,ht⟩ := h
    by_cases u : ∃ r, scalar r = x ∧ r ≠ t
    · obtain ⟨r,hr,dr⟩ := u
      apply measure_mono_null (t:={t,r}) _ ((Set.toFinite _).countable.measure_zero _)
      intro s hs
      by_contra z
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] at z
      obtain ⟨i,hi⟩ := num_separate dr
      obtain ⟨j,hj⟩ := num_separate z.1
      obtain ⟨k,hk⟩ := num_separate z.2
      let n := i+j+k+1
      have lim (v) (e : scalar v = x) : (num v n : ℝ) ≤ x*2^n ∧ x*2^n ≤ (num v n : ℝ)+1 :=
        e ▸ bounds v n
      have bd (v w) (a : scalar v = x) (b : scalar w = x) : num v n ≤ num w n + 1 := by
        have lt := (lim v a).1.trans (lim w b).2
        exact_mod_cast lt
      have h₁ := hi n (by unfold n;omega)
      have h₂ := hj n (by unfold n;omega)
      have h₃ := hk n (by unfold n;omega)
      have a := bd t r ht hr
      have b := bd r t hr ht
      have c := bd t s ht hs
      have d := bd s t hs ht
      have e := bd r s hr hs
      have f := bd s r hs hr
      omega
    exact measure_mono_null (t:={t}) (fun s hs => by_contra fun a => u ⟨s,hs,a⟩)
      (measure_singleton t)
  exact measure_mono_null (t:=∅) (fun s hs => False.elim (h ⟨s,hs⟩)) (measure_empty)

theorem regular_ae (p : Point) : ∀ᵐ t ∂fairHaar, Regular p t := by
  apply ae_all_iff.mpr
  intro k
  have d : 0 < (D k : ℝ) := by unfold D; positivity
  apply measure_mono_null _ (scalar_null ((rhs p k - U k) / D k))
  intro t h
  apply (eq_div_iff d.ne').mpr
  have e : lhs t k = rhs p k := not_not.mp h
  unfold lhs at e
  linarith

/-- Strict evidence for a comparison, witnessed by a finite prefix. -/
def probe (b k n a : ℕ) : ℕ :=
  code (ii k) (D k * 2^n) (U k * 2^n + D k * (a + (1-b))) (V k * 2^n) b

def evidence (b : ℕ) (X : Record) (k : ℕ) :=
  ∃ n m : ℕ, RR.Cube.bits X m n ∧ Nat.pair 0 (probe b k n (num m.testBit n)) ∈ X

theorem evidence_test (b : ℕ) : Test (evidence b) := by
  unfold evidence
  apply test_ex
  apply test_ex
  apply Test.and
  · unfold RR.Cube.bits
    apply test_all (fun _ => projR .left)
    exact test_mem fun _ => .pair (.const 1) (.pair .right (digit_r (projR .left) .right))
  have d : Num (fun k => D k.unpair.1.unpair.1) :=
    fun _ => .sum (projL (projR (projL .left))) (.const 1)
  have u : Num (fun k => U k.unpair.1.unpair.1) :=
    fun _ => projL (projR (projR (projL .left)))
  have v : Num (fun k => V k.unpair.1.unpair.1) :=
    fun _ => projR (projR (projR (projL .left)))
  have a := num_num (fun _ => .right) (fun _ => projR .left)
  have w : Num (fun k => 2^k.unpair.1.unpair.2) := fun _ => twoPow (projR .left)
  exact test_mem fun O => .pair (.const 0) (.pair (projL (projL .left))
    (.pair (product (d O) (w O)) (.pair (.sum (product (u O) (w O))
      (product (d O) (.sum (a O) (.const _)))) (.pair (product (v O) (w O)) (.const b)))) )


theorem evidence_iff (b : ℕ) (p : Point) (t : Tape) (k : ℕ) :
    evidence b (columns (cuts p) (graph t)) k ↔
      ∃ n, probe b k n (num t n) ∈ cuts p := by
  constructor
  · rintro ⟨n,m,h,u⟩
    have e : num m.testBit n = num t n :=
      num_eq fun i hi => RR.Prediction.same_bit
        ((graph_pair _ _ _).mp ((col_one _ _ _).mp (h i hi)))
    rw [e] at u
    exact ⟨n,(col_zero _ _ _).mp u⟩
  rintro ⟨n,h⟩
  obtain ⟨m,_,u⟩ := bit_cover t n
  refine ⟨n,m,fun i hi => (col_one _ _ _).mpr ((graph_pair _ _ _).mpr
      (congrArg Bool.toNat (u i hi))),(col_zero _ _ _).mpr ?_⟩
  rwa [num_eq u]

theorem evidence_yes (p : Point) (t : Tape) (k : ℕ) :
    evidence 0 (columns (cuts p) (graph t)) k ↔ lhs t k < rhs p k := by
  rw [evidence_iff]
  simp only [probe,bound_low,Nat.cast_add,Nat.cast_mul,show 1-0=1 from rfl,Nat.cast_one,
    Nat.cast_pow,Nat.cast_ofNat,lhs,rhs,scalar]
  constructor
  · rintro ⟨n,h⟩
    apply (mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < 2^n)).mp
    linarith [mul_le_mul_of_nonneg_left (bounds t n).2 (Nat.cast_nonneg (α:=ℝ) (D k))]
  intro h
  obtain ⟨n,a⟩ := RR.Separation.Mesh.fine (D k) h
  exact ⟨n, by linarith [mul_le_mul_of_nonneg_left (bounds t n).1 (Nat.cast_nonneg (α:=ℝ) (D k)),
    Nat.cast_nonneg (α:=ℝ) (D k)]⟩

theorem evidence_no (p : Point) (t : Tape) (k : ℕ) :
    evidence 1 (columns (cuts p) (graph t)) k ↔ rhs p k < lhs t k := by
  rw [evidence_iff]
  simp only [probe,bound_high,Nat.sub_self,add_zero,Nat.cast_add,Nat.cast_mul,
    Nat.cast_pow,Nat.cast_ofNat,lhs,rhs,scalar]
  constructor
  · rintro ⟨n,h⟩
    apply (mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < 2^n)).mp
    linarith [mul_le_mul_of_nonneg_left (bounds t n).1 (Nat.cast_nonneg (α:=ℝ) (D k))]
  intro h
  obtain ⟨n,a⟩ := RR.Separation.Mesh.fine (D k) h
  exact ⟨n, by linarith [mul_le_mul_of_nonneg_left (bounds t n).2 (Nat.cast_nonneg (α:=ℝ) (D k)),
    Nat.cast_nonneg (α:=ℝ) (D k)]⟩

def strictGraph (X : Record) : Record := {k |
    (k.unpair.2 = 1 ∧ evidence 0 X k.unpair.1) ∨
    (k.unpair.2 = 0 ∧ evidence 1 X k.unpair.1)}

theorem strictGraph_op : Operator strictGraph :=
  ((test_check fun _ => Check.eq .right (.const 1)).and
    ((evidence_test 0).sub fun _ => .left)).or
  ((test_check fun _ => Check.eq .right (.const 0)).and
    ((evidence_test 1).sub fun _ => .left))

theorem strictGraph_eq {p : Point} {t : Tape} (h : Regular p t) :
    strictGraph (columns (cuts p) (graph t)) = graph (answer p t) := by
  ext k
  change k ∈ strictGraph _ ↔ k.unpair.2 = tapeNat (answer p t) k.unpair.1
  simp only [strictGraph, Set.mem_ofPred_eq, evidence_yes, evidence_no, tapeNat,answer]
  rcases (h k.unpair.1).lt_or_gt with h|h
  · simp [h,h.not_gt]
  · simp [h,h.not_gt]

/-- A lower bound on p is certified by a positive comparison just above the
bound shifted by the *lower* dyadic endpoint. Upper bounds use the other end.
The unit margin permits arbitrary choices at ties. -/
def cutSlot (k n a : ℕ) :=
  slot (ii k) (dd k * 2^n)
    (uu k * 2^n + if side k = 0 then 1 else 0)
    (vv k * 2^n + dd k * (a + if side k = 0 then 0 else 1) +
      if side k = 0 then 0 else 1)

def readCuts (X : Record) (k : ℕ) :=
  (dd k = 0 ∧ ((side k = 0 ∧ uu k < vv k) ∨ (side k ≠ 0 ∧ vv k < uu k))) ∨
  (dd k ≠ 0 ∧ ∃ n m : ℕ, RR.Cube.bits X m n ∧
    Nat.pair 0 (Nat.pair (cutSlot k n (num m.testBit n)) (if side k = 0 then 1 else 0)) ∈ X)

set_option maxHeartbeats 750000 in
theorem readCuts_test : Test readCuts := by
  have d : Num dd := fun _ => projL .right
  have u : Num uu := fun _ => projL (projR .right)
  have v : Num vv := fun _ => projL (projR (projR .right))
  have s : Num side := fun _ => projR (projR (projR .right))
  unfold readCuts
  apply Test.or
  · exact test_check fun O => (Check.eq (d O) (.const 0)).and
      (((Check.eq (s O) (.const 0)).and (Check.lt (u O) (v O))).or
        ((Check.eq (s O) (.const 0)).not.and (Check.lt (v O) (u O))))
  apply Test.and (test_check fun O => (Check.eq (d O) (.const 0)).not)
  apply test_ex
  apply test_ex
  apply Test.and
  · unfold RR.Cube.bits
    apply test_all (fun _ => projR .left)
    exact test_mem fun _ => .pair (.const 1) (.pair .right (digit_r (projR .left) .right))
  have a := num_num (fun _ => .right) (fun _ => projR .left)
  unfold cutSlot slot
  apply test_mem
  intro O
  have l : ActualTotalRecursiveIn O (fun k => dd k.unpair.1.unpair.1) := projL (projR (projL .left))
  have f : ActualTotalRecursiveIn O (fun k => side k.unpair.1.unpair.1) := projR (projR (projR (projR (projL .left))))
  have w : ActualTotalRecursiveIn O (fun k => 2^k.unpair.1.unpair.2) := twoPow (projR .left)
  have y := f.branchZero (.const 1) (.const 0)
  have z := f.branchZero (.const 0) (.const 1)
  exact .pair (.const 0) (.pair
    (.pair (projL (projL .left)) (.pair (.diff (product l w) (.const 1))
      (.pair (.sum (product ((u O).comp (projL .left)) w) y)
        (.sum (.sum (product ((v O).comp (projL .left)) w)
          (product l (.sum (a O) z))) z)))) y)

theorem cutSlot_pos (k n a : ℕ) (hd : dd k ≠ 0) :
    D (cutSlot k n a) = dd k * 2^n := by
  simp only [cutSlot,D,slot,Nat.unpair_pair]
  exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hd (by positivity)))

theorem readCuts_iff {p : Point} {t r : Tape} (h : Answer p t r) (k : ℕ) :
    readCuts (columns (graph r) (graph t)) k ↔ k ∈ cuts p := by
  let l : ℝ := dd k * (p (ii k)).val + vv k
  let q : ℝ := uu k
  have eq : k ∈ cuts p ↔ if side k = 0 then q < l else l < q := by
    by_cases z : side k = 0 <;> simp [cuts,RR.Cube.gap,z,l,q]
  rw [eq]
  by_cases d : dd k = 0
  · by_cases z : side k = 0 <;> simp [readCuts,d,z,l,q]
  have e : readCuts (columns (graph r) (graph t)) k ↔
      ∃ n, (if side k = 0 then 1 else 0) = tapeNat r (cutSlot k n (num t n)) := by
    simp only [readCuts,d,false_and,ne_eq,not_false_eq_true,true_and,false_or,col_zero,graph_pair]
    constructor
    · rintro ⟨n,m,u,w⟩
      have t' := num_eq (r:=m.testBit) (s:=t) (j:=n) fun i hi =>
        RR.Prediction.same_bit ((graph_pair _ _ _).mp ((col_one _ _ _).mp (u i hi)))
      exact ⟨n,by rwa [t'] at w⟩
    rintro ⟨n,g⟩
    obtain ⟨m,_,a⟩ := bit_cover t n
    exact ⟨n,m,fun i hi => (col_one _ _ _).mpr
      ((graph_pair _ _ _).mpr (congrArg Bool.toNat (a i hi))),by rwa [num_eq a]⟩
  rw [e]
  have err (n) := And.intro
    (mul_le_mul_of_nonneg_left (bounds t n).1 (Nat.cast_nonneg (α:=ℝ) (dd k)))
    (mul_le_mul_of_nonneg_left (bounds t n).2 (Nat.cast_nonneg (α:=ℝ) (dd k)))
  have A (n) := h (cutSlot k n (num t n))
  unfold lhs rhs at A
  simp only [cutSlot_pos _ _ _ d] at A
  have B (n) : (0 : ℝ) < 2^n := by positivity
  have G : (1 : ℝ) ≤ dd k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr d
  by_cases z : side k = 0
  · simp only [z,ite_true] 
    simp only [cutSlot,slot,U,V,ii,Nat.unpair_pair,z,ite_true,add_zero,
      Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,scalar] at A
    constructor
    · rintro ⟨n,g⟩
      have b : r (cutSlot k n (num t n)) = true := RR.Prediction.same_bit (a:=true) g |>.symm
      simp only [cutSlot,slot,z,ite_true,add_zero] at b
      apply (mul_lt_mul_iff_left₀ (B n)).mp
      unfold q l ii
      linarith [(A n).1 b,(err n).1]
    intro u
    obtain ⟨n,a⟩ := RR.Separation.Mesh.fine (dd k) u
    refine ⟨n,?_⟩
    unfold q l ii at a
    cases g : r (cutSlot k n (num t n)) with
    | true => simp [tapeNat,g]
    | false =>
      simp only [cutSlot,slot,z,ite_true,add_zero] at g
      exfalso
      linarith [(A n).2 g,(err n).2]
  · simp only [z,ite_false]
    simp only [cutSlot,slot,U,V,ii,Nat.unpair_pair,z,ite_false,add_zero,
      Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,scalar] at A
    constructor
    · rintro ⟨n,g⟩
      have b : r (cutSlot k n (num t n)) = false := RR.Prediction.same_bit (a:=false) g |>.symm
      simp only [cutSlot,slot,z,ite_false,add_zero] at b
      apply (mul_lt_mul_iff_left₀ (B n)).mp
      unfold q l ii
      linarith [(A n).2 b,(err n).2]
    intro u
    obtain ⟨n,a⟩ := RR.Separation.Mesh.fine (dd k) u
    refine ⟨n,?_⟩
    unfold q l ii at a
    cases g : r (cutSlot k n (num t n)) with
    | false => simp [tapeNat,g]
    | true =>
      simp only [cutSlot,slot,z,ite_false,add_zero] at g
      exfalso
      linarith [(A n).1 g,(err n).1]

theorem names_injective {p q : Point} {c : Tape} (hp : Names p c) (hq : Names q c) : p = q :=
  RR.Cube.cuts_order fun k h => (readCuts_iff hq k).mp ((readCuts_iff hp k).mpr h)

theorem names_cuts {p : Point} {c : Tape} (h : Names p c) :
    Reduces (cuts p) (graph c) := by
  have a := join_projects (split c).1 (split c).2
  rw [show join ((split c).1,(split c).2) = c from
    InvariantsUniversality.Chapter8.MissingMass.join_split c] at a
  refine Reduces.trans ⟨_,readCuts_test,Set.ext (readCuts_iff h)⟩
    (col_pair ((graph_iff _ _).mpr a.2) ((graph_iff _ _).mpr a.1))

theorem read_regular {p : Point} {c t : Tape} (h : Names p c) (ht : Regular p t) :
    ActualTuringLe (nameTape p t) (join (c,t)) := by
  apply join_upper (join_projects _ _).2
  apply (graph_iff _ _).mp
  exact Reduces.trans ⟨_,strictGraph_op,strictGraph_eq ht⟩ (col_pair
    ((names_cuts h).trans ((graph_iff _ _).mpr (join_projects _ _).1))
    ((graph_iff _ _).mpr (join_projects _ _).2))

theorem read_Y {p : Point} {b c t : Tape} (h : Names p c) (ht : Regular p t) :
    ActualTuringLe (Y b p t) (join (join (b,c),t)) := by
  obtain ⟨a,d⟩ := join_projects (join (b,c)) t
  exact join_upper (ActualTuringLe.trans (join_projects _ _).1 a)
    (ActualTuringLe.trans (read_regular h ht)
      (join_upper (ActualTuringLe.trans (join_projects _ _).2 a) d))

theorem joined_shift {b : Tape} {p : Point} {s t : Tape} (hs : Regular p s) (ht : Regular p t) :
    actualDegree (join (Y b p s,t)) = actualDegree (join (Y b p t,s)) := by
  have move {u v} (hu : Regular p u) : ActualTuringLe (join (Y b p u,v)) (join (Y b p v,u)) :=
    join_upper (read_Y (nameTape_correct p v) hu)
      (ActualTuringLe.trans (join_projects _ _).1 (ActualTuringLe.trans
        (join_projects _ _).2 (join_projects _ _).1))
  exact (actualDegree_eq_iff _ _).mpr ⟨move hs, move ht⟩

end
end FirstJump.Shifted

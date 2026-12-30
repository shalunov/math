import RR.Cone
import RR.Tests

/-! Cofinal selection for the two determinacy regimes. -/

open Set MeasureTheory Filter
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
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR RR.Enum RR.Transport
namespace FirstJump.Shifted
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

def Cofinal (P : Tape → Prop) : Prop := ∀ b, ∃ y, ActualTuringLe b y ∧ P y

theorem cone_dichotomy {P : Tape → Prop}
    (upgrade : Cofinal P → Cone P) : Cone P ∨ Cone (fun y => ¬ P y) := by
  by_cases h : Cofinal P
  · exact .inl (upgrade h)
  unfold Cofinal at h
  push Not at h
  exact .inr h

theorem cofinal_countable {ι : Type} [Countable ι] {P : ι → Tape → Prop}
    (h : Cofinal (fun y => ∃ i, P i y)) : ∃ i, Cofinal (P i) := by
  let _ : Encodable ι := Encodable.ofCountable ι
  by_contra! bad
  unfold Cofinal at bad
  push Not at bad
  choose b hb using bad
  let c : Tape := fun n => ((Encodable.decode (α := ι) n.unpair.1).map
    (fun i => b i n.unpair.2)).getD false
  obtain ⟨y, hy, i, p⟩ := h c
  apply hb i y _ p
  refine ActualTuringLe.trans ?_ hy
  have e : tapeNat (b i) = tapeNat c ∘ Nat.pair (Encodable.encode i) := by
    funext k
    simp [Function.comp, tapeNat, c]
  change ActualTotalRecursiveIn (tapeOracle c) (tapeNat (b i))
  rw [e]
  exact .comp (ActualTuringLe.refl c) (.pair (.const _) .id)

def Selected (P : Tape → Prop) (y : Tape → Tape) :=
  Continuous y ∧ (∀ v, P (y v) ∧ ActualTuringLe v (y v)) ∧
    Cone (fun v => actualDegree v = actualDegree (y v))

def Causal (g : Tape → Tape) :=
  ∀ n x y, (∀ i < n + 1, x i = y i) → g x n = g y n

theorem Causal.continuous {g : Tape → Tape} (h : Causal g) : Continuous g := by
  refine continuous_pi fun n => continuous_iff_continuousAt.mpr fun x => ?_
  have a : ∀ᶠ y in 𝓝 x, g y n = g x n := by
    filter_upwards [(PiNat.isOpen_cylinder (fun _ => Bool) x (n+1)).mem_nhds
      (PiNat.mem_cylinder_iff.mpr (fun _ _ => rfl))] with y hy
    exact h n y x (PiNat.mem_cylinder_iff.mp hy)
  exact (continuousAt_const (y:=g x n)).congr_of_eventuallyEq a

private def table (g : Tape → Tape) : Tape :=
  fun k => g k.unpair.2.testBit k.unpair.1

/-- Both players' bit responses can be read above one code. -/
theorem Causal.coded {g : Tape → Tape} (h : Causal g) :
    ∃ c, ∀ v, ActualTuringLe c v → ActualTuringLe (g v) v := by
  refine ⟨table g, fun v hv => (graph_iff _ _).mp ?_⟩
  -- Keep the two source graphs in different columns.
  let P (X : Record) (k : ℕ) :=
    ∃ m : ℕ, Nat.pair 0 (Nat.pair (Nat.pair k.unpair.1 m) k.unpair.2) ∈ X ∧
      ∀ i < k.unpair.1 + 1, Nat.pair 1 (Nat.pair i (tapeNat m.testBit i)) ∈ X
  have ht : Test P := by
    unfold P
    apply test_ex
    apply Test.and
    · exact test_mem fun _ => .pair (.const 0) (.pair (.pair (projL .left) .right) (projR .left))
    apply test_all (fun _ => .sum (projL .left) (.const 1))
    exact test_mem fun _ => .pair (.const 1) (.pair .right (digit_r (projR .left) .right))
  refine Reduces.trans ⟨_, ht, ?_⟩
    (col_pair ((graph_iff _ _).mpr hv) (Reduces.refl _))
  ext k
  change P _ k ↔ k.unpair.2 = tapeNat (g v) k.unpair.1
  simp only [P, col_zero, col_one, graph_pair, tapeNat, table, Nat.unpair_pair]
  constructor
  · rintro ⟨m, hm, eq⟩
    have e : ∀ i < k.unpair.1 + 1, m.testBit i = v i := by
      intro i hi
      have q := eq i hi
      cases a : m.testBit i <;> cases b : v i <;> simp_all
    rwa [h _ _ _ e] at hm
  intro a
  obtain ⟨m, _, he⟩ := bit_cover v (k.unpair.1 + 1)
  exact ⟨m, by rwa [h _ _ _ he], fun i hi => congrArg Bool.toNat (he i hi)⟩

theorem select_ad (ad : NaturalAD) {P : Tape → Prop} (hc : Cofinal P) :
    ∃ y, Selected P y := by
  let lose (r : ℕ → Bool × Bool) :=
    ¬ (P (fun n => (r n).2) ∧ ActualTuringLe (fun n => (r n).1) (fun n => (r n).2))
  rcases determined_encodable ad false false lose with ⟨s,w⟩ | ⟨s,w⟩
  · let v : Tape → Tape := fun y n => s n (fun i => y i)
    have h : Causal v := fun n _ _ e => congrArg (s n)
      (funext fun i => e _ (Nat.lt_succ_of_lt i.isLt))
    obtain ⟨c, hc'⟩ := h.coded
    obtain ⟨y,hy,p⟩ := hc c
    exact False.elim (w y ⟨p, hc' y hy⟩)
  let y : Tape → Tape := fun v n => s n (fun i => v i)
  have h : Causal y := fun n _ _ e => congrArg (s n) (funext fun i => e _ i.isLt)
  have g (v) : P (y v) ∧ ActualTuringLe v (y v) := not_not.mp (w v)
  obtain ⟨c, u⟩ := h.coded
  exact ⟨y, h.continuous, g, c, fun v hv => (actualDegree_eq_iff _ _).mpr ⟨(g v).2,u v hv⟩⟩

theorem cone_of_cofinal_ad (ad : NaturalAD) {P : Tape → Prop}
    (inv : ∀ {x y}, actualDegree x = actualDegree y → P x → P y) (hc : Cofinal P) :
    Cone P := by
  obtain ⟨_, _, q, c, h⟩ := select_ad ad hc
  exact ⟨c, fun v hv => inv (h v hv).symm (q v).1⟩

open scoped Stream'.Discrete
open Descriptive GaleStewartGame
open InvariantsUniversality.Chapter8.ConeGame8111
open InvariantsUniversality.Chapter8.ClassHitTests (ClopenCode)

private def selectGame (P : Tape → Prop) : Game ℕ where
  tree := board (3/4) (1/8)
  payoff := {r | P (z r.val) ∧ ActualTuringLe (x r.val) (z r.val)}

theorem le_borel {α : Type} [MeasurableSpace α] {f g : α → Tape}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {u | ActualTuringLe (f u) (g u)} := by
  simp only [← tape_compiler]
  exact compilesTape_measurable _ _ hf hg

theorem degree_borel {α : Type} [MeasurableSpace α] {f g : α → Tape}
    (hf : Measurable f) (hg : Measurable g) :
    MeasurableSet {u | actualDegree (f u) = actualDegree (g u)} := by
  simp only [actualDegree_eq_iff]
  exact (le_borel hf hg).inter (le_borel hg hf)

private theorem selectGame_borel {P : Tape → Prop} (hm : MeasurableSet {x | P x}) :
    MeasurableSet[borel _] (selectGame P).payoff := by
  let _ : MeasurableSpace (Tree.body (board (3/4) (1/8))) := borel _
  let _ : BorelSpace (Tree.body (board (3/4) (1/8))) := ⟨rfl⟩
  have hx : Measurable x := Measurable.of_eval fun n =>
    (measurable_of_countable bit).comp (readAt_measurable (2*n+1))
  have hz : Measurable z := Measurable.of_eval fun n =>
    (measurable_of_countable bit).comp (readAt_measurable (2*(n+1)))
  let f : Tree.body (board (3/4) (1/8)) → Run := fun r => r.val
  have hc : Continuous f :=
    continuous_subtype_val
  exact ((hm.preimage hz).inter (le_borel hx hz)).preimage hc.measurable

private theorem answer_causal (S : Strategy (board (3/4) (1/8)) .zero) :
    Causal fun v => z (playZero S v).val := by
  intro n a b e
  let r := playZero S a
  let s := playZero S b
  have agree (k : ℕ) (hk : k ≤ 2*(n+1)) :
      r.val.take k = s.val.take k ∧ r.val.get k = s.val.get k := by
    induction k with
    | zero =>
      refine ⟨rfl,?_⟩
      rw [(records r).1, (records s).1,playZero_ban S 0 (by simp)]
    | succ k ih =>
      have a' := ih (by omega)
      have u : r.val.take (k+1) = s.val.take (k+1) := by
        rw [Stream'.take_succ', Stream'.take_succ', a'.1, a'.2]
      refine ⟨u,?_⟩
      by_cases he : (k+1)%2 = 0
      · let t : board (3/4) (1/8) := ⟨r.val.take (k+1),Tree.take_mem_body r.prop _⟩
        have p : IsPosition t.val .zero := by
          simpa only [IsPosition,t,Stream'.length_take,Player.zero_toNat] using he
        have w (v : Tape) (h : t.val = (playZero S v).val.take (k+1)) :
            (playZero S v).val.get (k+1) = (S t p).val := by
          apply playZero_follows S v t _ _ p
          rw [Stream'.Discrete.principalOpen_iff_restrict,h]
          simp only [List.length_append,Stream'.length_take,List.length_singleton,
            Stream'.take_succ']
        exact (w a rfl).trans (w b u).symm
      obtain ⟨i,hi⟩ : ∃ i, k+1 = 2*i+1 := ⟨k/2,by omega⟩
      rw [hi, (records r).2.1, (records s).2.1, playZero_x,playZero_x,e _ (by omega)]
  exact congrArg InvariantsUniversality.Chapter8.ConeGame8111.bit (by
    change readAt r.val _ = readAt s.val _
    erw [readAt_eq,readAt_eq]
    exact (agree _ le_rfl).2)

theorem select_borel {P : Tape → Prop} (hm : MeasurableSet {x | P x}) (hc : Cofinal P) :
    ∃ y, Selected P y := by
  obtain ⟨p,S,hw⟩ := GaleStewartGame.borel_determinacy
    (G := selectGame P) (selectGame_borel hm) pruned
  cases p with
  | zero =>
    let y := fun v => z (playZero S v).val
    have g (v) : P (y v) ∧ ActualTuringLe v (y v) := by
      obtain ⟨w,hw',he⟩ := hw ((follows_iff S _).mp (playZero_follows S v))
      change P (z w.val) ∧ ActualTuringLe (x w.val) (z w.val) at hw'
      rw [he,playZero_x S v] at hw'
      exact hw'
    exact ⟨y,(answer_causal S).continuous,g,strategyCode S,fun v hv =>
      (actualDegree_eq_iff _ _).mpr ⟨(g v).2,(playZero_code S v hv).2⟩⟩
  | one =>
    obtain ⟨t,ht,hp⟩ := hc (strategyCode S)
    obtain ⟨r,hr,hz,_,_,hx⟩ := playOne_code S t ht (fun _ => ∅)
      (by intro n; simp [ClopenCode.carrier]) (.const _)
    obtain ⟨w,hw',he⟩ := hw ((follows_iff S _).mp hr)
    change ¬ (P (z w.val) ∧ ActualTuringLe (x w.val) (z w.val)) at hw'
    rw [he,hz] at hw'
    exact False.elim (hw' ⟨hp,hx⟩)

end
end FirstJump.Shifted

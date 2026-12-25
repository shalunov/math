import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.Data.Set.Countable
import Mathlib.Data.Nat.Pairing
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.Image
import Mathlib.Data.Part

namespace InvariantsUniversality.SmoothFiber9416.JumpCode

abbrev Tape := ℕ → Bool

end InvariantsUniversality.SmoothFiber9416.JumpCode

namespace InvariantsUniversality.CompactIncompatibility.TreeLower
abbrev Baire := ℕ → ℕ
end InvariantsUniversality.CompactIncompatibility.TreeLower

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function

/-- Syntax for one fixed numerical oracle, pairing, composition,
primitive recursion, and partial minimization. The clocked evaluator
below is a new explicit arithmetic intermediate language; it is not
identified with the earlier register-machine bank. -/
inductive Expr where
  | zero | succ | left | right | oracle
  | pair : Expr → Expr → Expr
  | comp : Expr → Expr → Expr
  | prim : Expr → Expr → Expr
  | mu : Expr → Expr
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function

def parse : ℕ → List ℕ → Option (Expr×List ℕ)
  | 0,_ | _,[] => none
  | N+1,k::xs =>
    let binary (f : Expr→Expr→Expr) :=
      (parse N xs).bind fun (a,ys) =>
        (parse N ys).map fun (b,zs) => (f a b,zs)
    match k with
    | 0 => Option.some (.zero,xs)
    | 1 => Option.some (.succ,xs)
    | 2 => Option.some (.left,xs)
    | 3 => Option.some (.right,xs)
    | 4 => Option.some (.oracle,xs)
    | 5 => binary .pair
    | 6 => binary .comp
    | 7 => binary .prim
    | 8 => (parse N xs).map fun (a,ys) => (.mu a,ys)
    | _ => none

def exprAt (n : ℕ) : Expr :=
  let w := (Encodable.decode (α:=List ℕ) n).getD []
  match parse w.length w with
  | Option.some (c,[]) => c
  | _ => .zero

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

/-! Only the exact nested numeric expression address from strict #17198.
This declaration is provided by that semantic module in the whole fusion. -/
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
namespace InvariantsUniversality.Chapter8.FixedBorelCounterexample
def traceExprAddress : Expr → ℕ
  | .zero => 0
  | .succ => 1
  | .left => 2
  | .right => 3
  | .oracle => 4
  | .pair a b => 9 * Nat.pair (traceExprAddress a) (traceExprAddress b) + 5
  | .comp a b => 9 * Nat.pair (traceExprAddress a) (traceExprAddress b) + 6
  | .prim a b => 9 * Nat.pair (traceExprAddress a) (traceExprAddress b) + 7
  | .mu a => 9 * traceExprAddress a + 8
end InvariantsUniversality.Chapter8.FixedBorelCounterexample

open Set Function
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function
def SuccessExtends {A : Type} (u v : Option A) : Prop :=
  ∀ a, u=Option.some a → v=Option.some a

theorem extends_refl {A : Type} (a : Option A) : SuccessExtends a a := fun _ h => h

theorem extends_bind {A B : Type} {u v : Option A} (h : SuccessExtends u v)
    {f g : A → Option B} (h' : ∀ a, SuccessExtends (f a) (g a)) :
    SuccessExtends (u.bind f) (v.bind g) := by
  intro b hb
  cases hu : u with
  | none => rw [hu] at hb; contradiction
  | some a =>
    rw [h a hu]
    rw [hu] at hb
    exact h' a b hb

/-- A known positive result permits continuing. An undefined earlier
test cannot be skipped when certifying a later zero. -/
def boundedSearch (f : ℕ → Option ℕ) : ℕ → ℕ → Option ℕ
  | 0,_ => Option.none
  | N+1,i =>
    match f i with
    | Option.none => Option.none
    | Option.some 0 => Option.some i
    | Option.some (_+1) => boundedSearch f N (i+1)

theorem boundedSearch_extends {f g : ℕ → Option ℕ}
    (h : ∀ i, SuccessExtends (f i) (g i)) {m N : ℕ} (hN : m≤N) (i : ℕ) :
    SuccessExtends (boundedSearch f m i) (boundedSearch g N i) := by
  induction m generalizing N i with
  | zero => intro a ha; contradiction
  | succ m ih =>
    cases N with
    | zero => omega
    | succ N =>
      intro a ha
      cases hf : f i with
      | none => rw [boundedSearch,hf] at ha; contradiction
      | some z =>
        have hg := h i z hf
        cases z with
        | zero => simpa only [boundedSearch,hf,hg] using ha
        | succ z =>
          rw [boundedSearch,hf] at ha
          rw [boundedSearch,hg]
          exact ih (Nat.le_of_succ_le_succ hN) (i+1) a ha

def evalFuel (p : Baire) : ℕ → Expr → ℕ → Option ℕ
  | 0,_,_ => Option.none
  | F+1,c,i =>
    match c with
    | .zero => Option.some 0
    | .succ => Option.some (i+1)
    | .left => Option.some (Nat.unpair i).1
    | .right => Option.some (Nat.unpair i).2
    | .oracle => Option.some (p i)
    | .pair a b => (evalFuel p F a i).bind fun m =>
      (evalFuel p F b i).bind fun n => Option.some (Nat.pair m n)
    | .comp a b => (evalFuel p F b i).bind (evalFuel p F a)
    | .prim a b =>
      let (x,n) := Nat.unpair i
      match n with
      | 0 => evalFuel p F a x
      | n+1 => (evalFuel p F (.prim a b) (Nat.pair x n)).bind fun r =>
        evalFuel p F b (Nat.pair x (Nat.pair n r))
    | .mu a => boundedSearch (fun n => evalFuel p F a (Nat.pair i n)) (F+1) 0

theorem evalFuel_succ_extends (p : Baire) (F : ℕ) :
    ∀ c i, SuccessExtends (evalFuel p F c i) (evalFuel p (F+1) c i) := by
  induction F with
  | zero => intro c i a ha; contradiction
  | succ F ih =>
    intro c i
    cases c with
    | zero | succ | left | right | oracle => exact extends_refl _
    | pair a b =>
      exact extends_bind (ih a i) (fun _ => extends_bind (ih b i) (fun _ => extends_refl _))
    | comp a b =>
      exact extends_bind (ih b i) (ih a)
    | prim a b =>
      simp only [evalFuel]
      rcases Nat.unpair i with ⟨x,n⟩
      cases n with
      | zero => exact ih a x
      | succ n => exact extends_bind (ih (.prim a b) (Nat.pair x n)) (fun r => ih b _)
    | mu a =>
      exact boundedSearch_extends (fun n => ih a (Nat.pair i n)) (Nat.le_succ _) 0

theorem evalFuel_extends (p : Baire) {F G : ℕ} (h : F≤G) (c : Expr) (i : ℕ) :
    SuccessExtends (evalFuel p F c i) (evalFuel p G c i) := by
  induction G,h using Nat.le_induction with
  | base => exact extends_refl _
  | succ G h ih =>
    intro a ha
    exact evalFuel_succ_extends p G c i a (ih a ha)

def Evaluates (p : Baire) (c : Expr) (i a : ℕ) : Prop := ∃ F, evalFuel p F c i=Option.some a

theorem evaluates_comp {p : Baire} {a b : Expr} {i z : ℕ} :
    Evaluates p (.comp a b) i z ↔ ∃ y, Evaluates p b i y ∧ Evaluates p a y z := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · cases he : evalFuel p F b i with
      | none => rw [evalFuel,he] at h; contradiction
      | some y =>
        rw [evalFuel,he] at h
        exact ⟨y,⟨F,he⟩,⟨F,h⟩⟩
  · rintro ⟨y,⟨F,hF⟩,⟨G,hG⟩⟩
    refine ⟨max F G+1,?_⟩
    rw [evalFuel,evalFuel_extends p (le_max_left F G) b i y hF]
    exact evalFuel_extends p (le_max_right F G) a y z hG

theorem evaluates_prim_zero {p : Baire} {a b : Expr} {x z : ℕ} :
    Evaluates p (.prim a b) (Nat.pair x 0) z ↔ Evaluates p a x z := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · exact ⟨F,by simpa only [evalFuel,Nat.unpair_pair] using h⟩
  · rintro ⟨F,h⟩
    exact ⟨F+1,by simpa only [evalFuel,Nat.unpair_pair] using h⟩

theorem evaluates_prim_succ {p : Baire} {a b : Expr} {x n z : ℕ} :
    Evaluates p (.prim a b) (Nat.pair x (n+1)) z ↔
      ∃ y, Evaluates p (.prim a b) (Nat.pair x n) y ∧ Evaluates p b (Nat.pair x (Nat.pair n y)) z := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · simp only [evalFuel,Nat.unpair_pair] at h
      cases he : evalFuel p F (.prim a b) (Nat.pair x n) with
      | none => rw [he] at h; contradiction
      | some y => rw [he] at h; exact ⟨y,⟨F,he⟩,⟨F,h⟩⟩
  · rintro ⟨y,⟨F,hF⟩,⟨G,hG⟩⟩
    refine ⟨max F G+1,?_⟩
    simp only [evalFuel,Nat.unpair_pair]
    rw [evalFuel_extends p (le_max_left F G) (.prim a b) (Nat.pair x n) y hF]
    exact evalFuel_extends p (le_max_right F G) b (Nat.pair x (Nat.pair n y)) z hG

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function
open scoped Classical

theorem boundedSearch_exact (f : ℕ → Option ℕ) (N i a : ℕ) :
    boundedSearch f N i=Option.some a ↔ i ≤ a ∧ a < i + N ∧ f a=Option.some 0 ∧
      ∀ j, i≤j → j<a → ∃ n, 0<n ∧ f j=Option.some n := by
  induction N generalizing i with
  | zero => simp [boundedSearch]; omega
  | succ N ih =>
    cases he : f i with
    | none =>
      rw [boundedSearch,he]
      constructor
      · intro h; contradiction
      · rintro ⟨hia,_,h0,hPrev⟩
        rcases eq_or_lt_of_le hia with h | h
        · subst a; rw [he] at h0; contradiction
        · obtain ⟨n,_,hn⟩ := hPrev i le_rfl h
          rw [he] at hn
          contradiction
    | some b =>
      cases b with
      | zero =>
        rw [boundedSearch,he]
        constructor
        · intro h
          have h' : i=a := Option.some.inj h
          subst a
          exact ⟨le_rfl,by omega,he,fun j h₁ h₂ => False.elim (h₂.not_ge h₁)⟩
        · rintro ⟨hia,_,_,hPrev⟩
          rcases eq_or_lt_of_le hia with h | h
          · rw [h]
          · obtain ⟨k,hk,hh⟩ := hPrev i le_rfl h
            exact False.elim (by rw [he] at hh; have := Option.some.inj hh; omega)
      | succ b =>
        rw [boundedSearch,he,ih]
        constructor
        · rintro ⟨h₁,h₂,hz,hp⟩
          refine ⟨by omega,by omega,hz,fun j hj hja => ?_⟩
          by_cases hh : j=i
          · subst j; exact ⟨b+1,by omega,he⟩
          · exact hp j (by omega) hja
        · rintro ⟨h₁,h₂,hz,hp⟩
          have hn : i≠a := by
            intro hh
            subst a
            rw [he] at hz
            have h := Option.some.inj hz
            omega
          exact ⟨by omega,by omega,hz,fun j hj hj' => hp j (by omega) hj'⟩

theorem evaluates_mu {p : Baire} {c : Expr} {i a : ℕ} :
    Evaluates p (.mu c) i a ↔ Evaluates p c (Nat.pair i a) 0 ∧
      ∀ j<a, ∃ n, 0<n ∧ Evaluates p c (Nat.pair i j) n := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · obtain ⟨_,_,h0,hp⟩ := (boundedSearch_exact _ _ _ _).mp h
      refine ⟨⟨F,h0⟩,fun j hj => ?_⟩
      obtain ⟨n,hn,he⟩ := hp j (Nat.zero_le _) hj
      exact ⟨n,hn,F,he⟩
  · rintro ⟨⟨F,hF⟩,h⟩
    have cover (m : ℕ) (hm : m ≤ a) :
        ∃ K, ∀ j < m, ∃ n, 0 < n ∧ evalFuel p K c (Nat.pair i j) = Option.some n := by
      induction m with
      | zero => exact ⟨0, fun j hj => (Nat.not_lt_zero j hj).elim⟩
      | succ m ih =>
        obtain ⟨K, hK⟩ := ih ((Nat.le_succ m).trans hm)
        obtain ⟨v, hv, L, hL⟩ := h m (by omega)
        refine ⟨max K L, fun j hj => ?_⟩
        by_cases hjm : j < m
        · obtain ⟨n, hn, he⟩ := hK j hjm
          exact ⟨n, hn, evalFuel_extends p (le_max_left K L) c _ _ he⟩
        · have he : j = m := by omega
          subst j
          exact ⟨v, hv, evalFuel_extends p (le_max_right K L) c _ _ hL⟩
    obtain ⟨K, hK⟩ := cover a le_rfl
    let N := max (max a F) K
    refine ⟨N+1,(boundedSearch_exact _ _ _ _).mpr ⟨Nat.zero_le _,?_,?_,?_⟩⟩
    · have hh : a≤N := (le_max_left _ _).trans (le_max_left _ _)
      omega
    · exact evalFuel_extends p ((le_max_right a F).trans (le_max_left _ _)) c _ _ hF
    · intro j _ hj
      obtain ⟨n, hn, he⟩ := hK j hj
      exact ⟨n, hn, evalFuel_extends p (le_max_right _ _) c _ _ he⟩


end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function

theorem evaluates_pair_iff {p : Baire} {f g : Expr} {i a : ℕ} :
    Evaluates p (.pair f g) i a ↔ ∃ u v, Evaluates p f i u ∧ Evaluates p g i v ∧ Nat.pair u v=a := by
  constructor
  · rintro ⟨(_ | F),h⟩
    · contradiction
    · rw [evalFuel] at h
      cases hu : evalFuel p F f i with
      | none => rw [hu] at h; contradiction
      | some u =>
        rw [hu] at h
        cases hv : evalFuel p F g i with
        | none => rw [Option.bind, hv] at h; contradiction
        | some v =>
          change (evalFuel p F g i).bind (fun n => Option.some (Nat.pair u n))=Option.some a at h
          rw [hv] at h
          exact ⟨u,v,⟨F,hu⟩,⟨F,hv⟩,Option.some.inj h⟩
  · rintro ⟨u,v,⟨F,hF⟩,⟨G,hG⟩,rfl⟩
    refine ⟨max F G+1,?_⟩
    rw [evalFuel,evalFuel_extends p (le_max_left F G) f i u hF]
    change (evalFuel p (max F G) g i).bind (fun y => Option.some (Nat.pair u y))=_
    rw [evalFuel_extends p (le_max_right F G) g i v hG]
    rfl

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

theorem evaluates_left_exact (p : Baire) (i a : ℕ) :
    Evaluates p .left i a ↔ i.unpair.1=a := by
  constructor
  · rintro ⟨(_|F),h⟩
    · contradiction
    · exact Option.some.inj h
  · rintro rfl
    exact ⟨1,rfl⟩

theorem evaluates_right_exact (p : Baire) (i a : ℕ) :
    Evaluates p .right i a ↔ i.unpair.2=a := by
  constructor
  · rintro ⟨(_|F),h⟩
    · contradiction
    · exact Option.some.inj h
  · rintro rfl
    exact ⟨1,rfl⟩

theorem evaluates_succ_exact (p : Baire) (i a : ℕ) :
    Evaluates p .succ i a ↔ i+1=a := by
  constructor
  · rintro ⟨(_|F),h⟩
    · contradiction
    · exact Option.some.inj h
  · rintro rfl
    exact ⟨1,rfl⟩

theorem evaluates_zero_exact (p : Baire) (i a : ℕ) :
    Evaluates p .zero i a ↔ 0=a := by
  constructor
  · rintro ⟨(_|F),h⟩
    · contradiction
    · exact Option.some.inj h
  · rintro rfl
    exact ⟨1,rfl⟩

theorem evaluates_oracle_exact (p : Baire) (i a : ℕ) :
    Evaluates p .oracle i a ↔ p i=a := by
  constructor
  · rintro ⟨(_|F),h⟩
    · contradiction
    · exact Option.some.inj h
  · rintro rfl
    exact ⟨1,rfl⟩

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

-- Actual strict relational certificates
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.Chapter8.FixedBorelCounterexample

/-- A proof row contains only the actual program address, input and value.
Witnesses to computations are positions earlier in a finite literal trace.
No row is treated as a given valid computation. -/
abbrev NumericEvalRow := ℕ × ℕ × ℕ


private theorem addressNext_left_lt (n : ℕ) (hn : 0<n) :
    (n/9).unpair.1<n :=
  lt_of_le_of_lt (Nat.unpair_left_le _) (by omega)

private theorem addressNext_right_lt (n : ℕ) (hn : 0<n) :
    (n/9).unpair.2<n :=
  lt_of_le_of_lt (Nat.unpair_right_le _) (by omega)

/-- A total decoder assigns zero to noncanonical atoms.
For composite tags every child address is literally smaller. -/
def traceExprAt (n : ℕ) : Expr :=
  if _hn : n=0 then .zero else
    let q := n/9
    match n%9 with
    | 1 => if q=0 then .succ else .zero
    | 2 => if q=0 then .left else .zero
    | 3 => if q=0 then .right else .zero
    | 4 => if q=0 then .oracle else .zero
    | 5 => .pair
        (traceExprAt q.unpair.1)
        (traceExprAt q.unpair.2)
    | 6 => .comp
        (traceExprAt q.unpair.1)
        (traceExprAt q.unpair.2)
    | 7 => .prim
        (traceExprAt q.unpair.1)
        (traceExprAt q.unpair.2)
    | 8 => .mu (traceExprAt q)
    | _ => .zero
termination_by n
decreasing_by
  all_goals first
    | exact addressNext_left_lt n (Nat.pos_of_ne_zero _hn)
    | exact addressNext_right_lt n (Nat.pos_of_ne_zero _hn)
    | exact (show n/9<n by omega)

theorem traceExprAt_address (c : Expr) : traceExprAt (traceExprAddress c) = c := by
  have hm (p t : ℕ) (ht : t<9) : (9*p+t)%9=t := by omega
  have hd (p t : ℕ) (ht : t<9) : (9*p+t)/9=p := by omega
  induction c with
  | zero | succ | left | right | oracle =>
    rw [traceExprAddress,traceExprAt]
    rfl
  | pair a b ha hb | comp a b ha hb | prim a b ha hb =>
    rw [traceExprAddress,traceExprAt]
    simp [hm,hd,Nat.unpair_pair,ha,hb]
  | mu a ha =>
    rw [traceExprAddress,traceExprAt]
    simp [hm,hd,ha]

def rowAppearsBefore (T : List NumericEvalRow) (b e i a : ℕ) : Prop :=
  (e,i,a) ∈ T.take b

def rowValueBefore (T : List NumericEvalRow) (b e i : ℕ) (P : ℕ → Prop) : Prop :=
  ∃ r ∈ T.take b, r.1 = e ∧ r.2.1 = i ∧ P r.2.2

/-- Each clause is built exclusively from primitive numerical operations, bounded
earlier-row reads, and the specified finite input word. In particular minimization
checks every earlier trial, not just the first observed zero. -/
def allowedNumericEvalRow (answer : ℕ → Option ℕ) (T : List NumericEvalRow)
    (b : ℕ) (r : NumericEvalRow) : Prop :=
  let e := r.1
  let i := r.2.1
  let a := r.2.2
  let t := e % 9
  let p := e / 9
  let g := p.unpair.1
  let h := p.unpair.2
  let x := i.unpair.1
  let n := i.unpair.2
  match t with
  | 0 => a = 0
  | 1 => a = (if p=0 then i + 1 else 0)
  | 2 => a = (if p=0 then x else 0)
  | 3 => a = (if p=0 then n else 0)
  | 4 => if p=0 then answer i=Option.some a else a=0
  | 5 => rowAppearsBefore T b g i a.unpair.1 ∧
      rowAppearsBefore T b h i a.unpair.2
  | 6 => rowValueBefore T b h i (fun y => rowAppearsBefore T b g y a)
  | 7 => if n=0 then rowAppearsBefore T b g x a
      else rowValueBefore T b e (Nat.pair x (n-1)) (fun y =>
        rowAppearsBefore T b h (Nat.pair x (Nat.pair (n-1) y)) a)
  | 8 => rowAppearsBefore T b p (Nat.pair i a) 0 ∧
      ∀ j : Fin a, rowValueBefore T b p (Nat.pair i j.val) (0 < ·)
  | _ => False

def validNumericEvalTrace (answer : ℕ → Option ℕ) (T : List NumericEvalRow) : Prop :=
  ∀ j : Fin T.length, allowedNumericEvalRow answer T j.val T[j.val]

def certifiesNumericEval (answer : ℕ → Option ℕ) (T : List NumericEvalRow) (e i a : ℕ) : Prop :=
  validNumericEvalTrace answer T ∧ rowAppearsBefore T T.length e i a

/-- Recover the exact predecessor references extractively, with no
unbounded search for intermediate values. -/
theorem rowValueBefore_iff (T : List NumericEvalRow) (b e i : ℕ) (P : ℕ → Prop) :
    rowValueBefore T b e i P ↔
      ∃ y, rowAppearsBefore T b e i y ∧ P y := by
  constructor
  · rintro ⟨⟨g,k,y⟩,hr,rfl,rfl,hy⟩
    exact ⟨y,hr,hy⟩
  · rintro ⟨y,hy,hP⟩
    exact ⟨(e,i,y),hy,rfl,rfl,hP⟩

end InvariantsUniversality.Chapter8.FixedBorelCounterexample




open Set
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.Chapter8.FixedBorelCounterexample


private theorem numericTraceRow_index_before {T : List NumericEvalRow} {k e i a : ℕ}
    (h : rowAppearsBefore T k e i a) :
    ∃ j < k, T[j]? = Option.some (e,i,a) := by
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp h
  have hs : j.val < min k T.length := by
    simpa only [List.length_take] using j.isLt
  have hjk : j.val < k := lt_of_lt_of_le hs (Nat.min_le_left _ _)
  refine ⟨j.val,hjk,?_⟩
  have hrow : (T.take k)[j.val]? = Option.some (e,i,a) := by
    rw [List.getElem?_eq_getElem j.isLt]
    exact congrArg Option.some hj
  exact (List.getElem?_take_of_lt hjk).symm.trans hrow

end InvariantsUniversality.Chapter8.FixedBorelCounterexample



open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.Chapter8.FixedBorelCounterexample

/-- Soundness at every numerical program address. A malformed atomic address
executes the actual zero fallback, not an absent oracle answer. -/
theorem allowedNumericEvalRow_soundAt (answer : ℕ → Option ℕ) (T : List NumericEvalRow)
    (p : ℕ → ℕ) (agrees : ∀ i v, answer i = Option.some v → p i = v) (b : ℕ)
    (before : ∀ e i a, rowAppearsBefore T b e i a →
      Evaluates p (traceExprAt e) i a)
    (e i a : ℕ) (h : allowedNumericEvalRow answer T b (e,i,a)) :
    Evaluates p (traceExprAt e) i a := by
  by_cases he0 : e=0
  · subst e
    change a=0 at h
    rw [traceExprAt]
    exact (evaluates_zero_exact p i a).mpr h.symm
  have htag : e%9<9 := Nat.mod_lt _ (by decide)
  have hNine : e%9=0 ∨ e%9=1 ∨ e%9=2 ∨ e%9=3 ∨ e%9=4 ∨
      e%9=5 ∨ e%9=6 ∨ e%9=7 ∨ e%9=8 := by omega
  rcases hNine with ht|ht|ht|ht|ht|ht|ht|ht|ht
  · have hh : a=0 := by simpa only [allowedNumericEvalRow,ht] using h
    rw [traceExprAt]
    rw [dite_eq_right he0,ht]
    exact (evaluates_zero_exact p i a).mpr hh.symm
  · have hh : a=(if e/9=0 then i+1 else 0) := by
      simpa only [allowedNumericEvalRow,ht] using h
    rw [traceExprAt]
    rw [dite_eq_right he0,ht]
    change Evaluates p (if e/9=0 then Expr.succ else Expr.zero) i a
    by_cases hq : e/9=0
    · rw [ite_eq_left hq] at hh ⊢
      exact (evaluates_succ_exact p i a).mpr hh.symm
    · rw [ite_eq_right hq] at hh ⊢
      exact (evaluates_zero_exact p i a).mpr hh.symm
  · have hh : a=(if e/9=0 then i.unpair.1 else 0) := by
      simpa only [allowedNumericEvalRow,ht] using h
    rw [traceExprAt]
    rw [dite_eq_right he0,ht]
    change Evaluates p (if e/9=0 then Expr.left else Expr.zero) i a
    by_cases hq : e/9=0
    · rw [ite_eq_left hq] at hh ⊢
      exact (evaluates_left_exact p i a).mpr hh.symm
    · rw [ite_eq_right hq] at hh ⊢
      exact (evaluates_zero_exact p i a).mpr hh.symm
  · have hh : a=(if e/9=0 then i.unpair.2 else 0) := by
      simpa only [allowedNumericEvalRow,ht] using h
    rw [traceExprAt]
    rw [dite_eq_right he0,ht]
    change Evaluates p (if e/9=0 then Expr.right else Expr.zero) i a
    by_cases hq : e/9=0
    · rw [ite_eq_left hq] at hh ⊢
      exact (evaluates_right_exact p i a).mpr hh.symm
    · rw [ite_eq_right hq] at hh ⊢
      exact (evaluates_zero_exact p i a).mpr hh.symm
  · have hh : (if e/9=0 then answer i=Option.some a else a=0) := by
      simpa only [allowedNumericEvalRow,ht] using h
    rw [traceExprAt]
    rw [dite_eq_right he0,ht]
    change Evaluates p (if e/9=0 then Expr.oracle else Expr.zero) i a
    by_cases hq : e/9=0
    · rw [ite_eq_left hq] at hh ⊢
      exact (evaluates_oracle_exact p i a).mpr (agrees i a hh)
    · rw [ite_eq_right hq] at hh ⊢
      exact (evaluates_zero_exact p i a).mpr hh.symm
  · have hh : rowAppearsBefore T b (e/9).unpair.1 i a.unpair.1 ∧
        rowAppearsBefore T b (e/9).unpair.2 i a.unpair.2 := by
      simpa only [allowedNumericEvalRow,ht] using h
    rw [traceExprAt]
    rw [dite_eq_right he0,ht]
    exact evaluates_pair_iff.mpr ⟨a.unpair.1,a.unpair.2,before _ _ _ hh.1,
      before _ _ _ hh.2,Nat.pair_unpair a⟩
  · have hh : rowValueBefore T b (e/9).unpair.2 i
        (fun y => rowAppearsBefore T b (e/9).unpair.1 y a) := by
      simpa only [allowedNumericEvalRow,ht] using h
    rw [traceExprAt]
    rw [dite_eq_right he0,ht]
    obtain ⟨y,hg,hf⟩ := (rowValueBefore_iff T b _ _ _).mp hh
    exact evaluates_comp.mpr ⟨y,before _ _ _ hg,before _ _ _ hf⟩
  · rcases hi : i.unpair with ⟨j,k⟩
    have he : i=Nat.pair j k := by simpa only [hi] using (Nat.pair_unpair i).symm
    subst i
    have hExpr : traceExprAt e =
        Expr.prim (traceExprAt (e/9).unpair.1) (traceExprAt (e/9).unpair.2) := by
      rw [traceExprAt]
      rw [dite_eq_right he0,ht]
      rfl
    rw [hExpr]
    cases k with
    | zero =>
      have hf : rowAppearsBefore T b (e/9).unpair.1 j a := by
        simpa only [allowedNumericEvalRow,ht,Nat.unpair_pair,ite_true] using h
      exact evaluates_prim_zero.mpr (before _ _ _ hf)
    | succ k =>
      have hh : rowValueBefore T b e (Nat.pair j k)
          (fun y => rowAppearsBefore T b (e/9).unpair.2 (Nat.pair j (Nat.pair k y)) a) := by
        simpa only [allowedNumericEvalRow,ht,Nat.unpair_pair,Nat.succ_ne_zero,
          ite_false,Nat.succ_sub_one] using h
      obtain ⟨y,hy,hg⟩ := (rowValueBefore_iff T b _ _ _).mp hh
      exact evaluates_prim_succ.mpr ⟨y,hExpr ▸ (before _ _ _ hy),before _ _ _ hg⟩
  · have hh : rowAppearsBefore T b (e/9) (Nat.pair i a) 0 ∧
        ∀ j : Fin a,rowValueBefore T b (e/9) (Nat.pair i j.val) (0 < ·) := by
      simpa only [allowedNumericEvalRow,ht] using h
    rw [traceExprAt]
    rw [dite_eq_right he0,ht]
    refine evaluates_mu.mpr ⟨before _ _ _ hh.1,?_⟩
    intro j hj
    obtain ⟨v,hv,hpos⟩ := (rowValueBefore_iff T b _ _ _).mp (hh.2 ⟨j,hj⟩)
    exact ⟨v,hpos,before _ _ _ hv⟩

theorem nativeEval_of_numericTraceAt_row (answer : ℕ → Option ℕ) (T : List NumericEvalRow)
    (p : ℕ → ℕ) (agrees : ∀ i v, answer i = Option.some v → p i = v)
    (hT : validNumericEvalTrace answer T) :
    ∀ k e i a : ℕ, T[k]? = Option.some (e,i,a) → Evaluates p (traceExprAt e) i a := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro e i a hr
    have hk : k<T.length := by
      by_contra hn
      rw [List.getElem?_eq_none (Nat.le_of_not_gt hn)] at hr
      contradiction
    have hrow : T[k] = (e,i,a) := by
      rw [List.getElem?_eq_getElem hk] at hr
      exact Option.some.inj hr
    have hg : allowedNumericEvalRow answer T k (e,i,a) := by
      have H := hT ⟨k,hk⟩
      change allowedNumericEvalRow answer T k T[k] at H
      exact hrow ▸ H
    refine allowedNumericEvalRow_soundAt answer T p agrees k ?_ e i a hg
    intro e' i' a' hv
    obtain ⟨k',hlt,hat⟩ := numericTraceRow_index_before hv
    exact ih k' hlt e' i' a' hat

theorem nativeEval_of_numericTraceAt (answer : ℕ → Option ℕ) (T : List NumericEvalRow)
    (p : ℕ → ℕ) (agrees : ∀ i v, answer i = Option.some v → p i = v) (e i a : ℕ)
    (h : certifiesNumericEval answer T e i a) : Evaluates p (traceExprAt e) i a := by
  obtain ⟨k,_,hr⟩ := numericTraceRow_index_before h.2
  exact nativeEval_of_numericTraceAt_row answer T p agrees h.1 k e i a hr

end InvariantsUniversality.Chapter8.FixedBorelCounterexample




open Set
namespace InvariantsUniversality.Chapter8.FixedBorelCounterexample

/-- A local certificate survives a new history containing every earlier row it used. -/
theorem allowedNumericEvalRow_transport {answer : ℕ → Option ℕ} {T S : List NumericEvalRow} {b c : ℕ}
    {r : NumericEvalRow}
    (hbefore : ∀ e i a, rowAppearsBefore T b e i a → rowAppearsBefore S c e i a)
    (h : allowedNumericEvalRow answer T b r) : allowedNumericEvalRow answer S c r := by
  rcases r with ⟨e,i,a⟩
  have pull (g j : ℕ) (P Q : ℕ → Prop) (hp : ∀ x, P x → Q x) :
      rowValueBefore T b g j P → rowValueBefore S c g j Q := by
    intro old
    obtain ⟨x,hx,hP⟩ := (rowValueBefore_iff T b g j P).mp old
    exact (rowValueBefore_iff S c g j Q).mpr ⟨x,hbefore _ _ _ hx,hp x hP⟩
  unfold allowedNumericEvalRow at h ⊢
  dsimp only at h ⊢
  have htag : e % 9 < 9 := Nat.mod_lt _ (by decide)
  have hNine : e%9=0 ∨ e%9=1 ∨ e%9=2 ∨ e%9=3 ∨ e%9=4 ∨
      e%9=5 ∨ e%9=6 ∨ e%9=7 ∨ e%9=8 := by omega
  rcases hNine with ht|ht|ht|ht|ht|ht|ht|ht|ht
  all_goals simp only [ht] at h ⊢
  · exact h
  · exact h
  · exact h
  · exact h
  · exact h
  · exact ⟨hbefore _ _ _ h.1,hbefore _ _ _ h.2⟩
  · exact pull _ _ _ _ (fun _ hx => hbefore _ _ _ hx) h
  · by_cases hn : i.unpair.2 = 0
    · simp only [ite_eq_left hn] at h ⊢
      exact hbefore _ _ _ h
    · simp only [ite_eq_right hn] at h ⊢
      exact pull _ _ _ _ (fun _ hx => hbefore _ _ _ hx) h
  · refine ⟨hbefore _ _ _ h.1,?_⟩
    intro j
    exact pull _ _ _ _ (fun _ hx => hx) (h.2 j)

theorem rowAppearsBefore_appendLeft {T S : List NumericEvalRow} {b e i a : ℕ}
    (hb : b ≤ T.length) (h : rowAppearsBefore T b e i a) :
    rowAppearsBefore (T ++ S) b e i a := by
  unfold rowAppearsBefore at *
  rwa [List.take_append_of_le_length hb]

theorem rowAppearsBefore_appendRight {T S : List NumericEvalRow} {b e i a : ℕ}
    (h : rowAppearsBefore S b e i a) :
    rowAppearsBefore (T ++ S) (T.length + b) e i a := by
  unfold rowAppearsBefore at *
  rw [List.take_append]
  have hd : T.length + b - T.length = b := by omega
  rw [hd]
  exact List.mem_append_right _ h

/-- Actual trace packet concatenation: second-packet references shift by the
first packet's length, and first-packet references retain the same address. -/
theorem validNumericEvalTrace_append {answer : ℕ → Option ℕ} {T S : List NumericEvalRow}
    (hT : validNumericEvalTrace answer T) (hS : validNumericEvalTrace answer S) :
    validNumericEvalTrace answer (T ++ S) := by
  intro j
  by_cases hleft : j.val < T.length
  · rw [List.getElem_append_left hleft]
    exact allowedNumericEvalRow_transport
      (fun _ _ _ h => rowAppearsBefore_appendLeft (Nat.le_of_lt hleft) h)
      (hT ⟨j.val,hleft⟩)
  · have hj : j.val - T.length < S.length := by
      have hbound : j.val < T.length + S.length := by
        simpa only [List.length_append] using j.isLt
      omega
    have he : j.val = T.length + (j.val - T.length) := by omega
    rw [List.getElem_append_right (Nat.le_of_not_gt hleft)]
    have h := allowedNumericEvalRow_transport

      (fun _ _ _ h => rowAppearsBefore_appendRight (T := T) h)
      (hS ⟨j.val - T.length,hj⟩)
    simpa only [← he] using h

theorem validNumericEvalTrace_push {answer : ℕ → Option ℕ} {T : List NumericEvalRow} {r : NumericEvalRow}
    (hT : validNumericEvalTrace answer T) (hr : allowedNumericEvalRow answer T T.length r) :
    validNumericEvalTrace answer (T ++ [r]) := by
  intro j
  by_cases hleft : j.val < T.length
  · rw [List.getElem_append_left hleft]
    exact allowedNumericEvalRow_transport
      (fun _ _ _ h => rowAppearsBefore_appendLeft (Nat.le_of_lt hleft) h)
      (hT ⟨j.val,hleft⟩)
  · have hj : j.val = T.length := by
      have hb : j.val < T.length + 1 := by
        simpa only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] using j.isLt
      omega
    have h := allowedNumericEvalRow_transport (S := T ++ [r]) (c := T.length)

      (fun _ _ _ h => rowAppearsBefore_appendLeft (T := T) (S := [r]) le_rfl h) hr
    rw [List.getElem_append_right (Nat.le_of_not_gt hleft)]
    simpa only [hj,Nat.sub_self,List.getElem_cons_zero] using h

end InvariantsUniversality.Chapter8.FixedBorelCounterexample


namespace InvariantsUniversality.Chapter8.FixedBorelCounterexample

def transcriptRealized (answer : ℕ → Option ℕ) (D : Finset NumericEvalRow) : Prop :=
  ∃ T, validNumericEvalTrace answer T ∧ ∀ r ∈ D,r ∈ T

theorem transcriptRealized_union (answer : ℕ → Option ℕ) {D E : Finset NumericEvalRow}
    (hD : transcriptRealized answer D) (hE : transcriptRealized answer E) :
    transcriptRealized answer (D ∪ E) := by
  obtain ⟨T,hT,hD⟩ := hD
  obtain ⟨S,hS,hE⟩ := hE
  refine ⟨T ++ S,validNumericEvalTrace_append hT hS,?_⟩
  intro r hr
  rcases Finset.mem_union.mp hr with hr | hr
  · exact List.mem_append_left _ (hD r hr)
  · exact List.mem_append_right _ (hE r hr)

theorem transcriptRealized_empty (answer : ℕ → Option ℕ) : transcriptRealized answer ∅ := by
  refine ⟨[],?_,?_⟩
  · exact fun i => Fin.elim0 i
  · simp

theorem transcriptRealized_of_singletons (answer : ℕ → Option ℕ) (D : Finset NumericEvalRow)
    (h : ∀ r ∈ D,transcriptRealized answer {r}) : transcriptRealized answer D := by
  induction D using Finset.induction_on with
  | empty => exact transcriptRealized_empty answer
  | @insert r D hr ih =>
    rw [Finset.insert_eq]
    exact transcriptRealized_union answer
      (h r (Finset.mem_insert_self _ _))
      (ih fun s hs => h s (Finset.mem_insert_of_mem hs))

theorem appears_before_length_iff (T : List NumericEvalRow) (e i a : ℕ) :
    rowAppearsBefore T T.length e i a ↔ (e,i,a) ∈ T := by
  simp only [rowAppearsBefore,List.take_length]

theorem transcriptRealized_rule (answer : ℕ → Option ℕ) {D : Finset NumericEvalRow}
    (hD : transcriptRealized answer D) (r : NumericEvalRow)
    (step : ∀ T, (∀ q ∈ D,q ∈ T) → allowedNumericEvalRow answer T T.length r) :
    transcriptRealized answer {r} := by
  obtain ⟨T,hT,hRows⟩ := hD
  refine ⟨T ++ [r],validNumericEvalTrace_push hT (step T hRows),?_⟩
  intro q hq
  rw [Finset.mem_singleton] at hq
  exact List.mem_append_right _ (List.mem_singleton.mpr hq)

/-- Actual completed certificates only consult the answer at each row's own
input address if its tag requests the oracle. -/
theorem validNumericEvalTrace_congrAnswer {q v : ℕ → Option ℕ} {T : List NumericEvalRow}
    (h : ∀ r ∈ T,q r.2.1=v r.2.1) :
    validNumericEvalTrace q T ↔ validNumericEvalTrace v T := by
  unfold validNumericEvalTrace
  have eq (j : Fin T.length) :
      allowedNumericEvalRow q T j.val T[j.val] ↔
        allowedNumericEvalRow v T j.val T[j.val] := by
    have hr : T[j.val] ∈ T := List.getElem_mem j.isLt
    unfold allowedNumericEvalRow
    dsimp only
    rw [h _ hr]
  exact forall_congr' eq

end InvariantsUniversality.Chapter8.FixedBorelCounterexample


open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.Chapter8.FixedBorelCounterexample

/-- Every finite-fuel success at any numerical program address gives a verified
list of actual computation rows. All recursive calls consume less fuel. -/
theorem transcriptRealized_of_evalFuelAt (p : ℕ → ℕ) :
    ∀ F e i a,evalFuel p F (traceExprAt e) i = Option.some a →
      transcriptRealized (fun z => Option.some (p z)) {(e,i,a)} := by
  intro F
  induction F with
  | zero => intro e i a h; contradiction
  | succ F ih =>
    intro e i a ha
    let answer := fun z => Option.some (p z)
    have leaf (r : NumericEvalRow)
        (step : ∀ T, allowedNumericEvalRow answer T T.length r) :
        transcriptRealized answer {r} :=
      transcriptRealized_rule answer (transcriptRealized_empty answer) r (fun T _ => step T)
    have memberBefore {T : List NumericEvalRow} {e i a : ℕ}
        (h : (e,i,a) ∈ T) : rowAppearsBefore T T.length e i a :=
      (appears_before_length_iff T e i a).mpr h
    by_cases he0 : e=0
    · subst e
      have h0 : traceExprAt 0=Expr.zero := by rw [traceExprAt]; rfl
      rw [h0] at ha
      have h : a=0 := (Option.some.inj ha).symm
      exact leaf (0,i,a) (fun _ => h)
    have htag : e%9<9 := Nat.mod_lt _ (by decide)
    have hNine : e%9=0 ∨ e%9=1 ∨ e%9=2 ∨ e%9=3 ∨ e%9=4 ∨
        e%9=5 ∨ e%9=6 ∨ e%9=7 ∨ e%9=8 := by omega
    rcases hNine with ht|ht|ht|ht|ht|ht|ht|ht|ht
    · rw [traceExprAt,dite_eq_right he0,ht] at ha
      have hz : a=0 := (Option.some.inj ha).symm
      refine leaf (e,i,a) (fun T => ?_)
      simpa only [allowedNumericEvalRow,ht] using hz
    · rw [traceExprAt,dite_eq_right he0,ht] at ha
      change evalFuel p (F+1) (if e/9=0 then Expr.succ else Expr.zero) i=Option.some a at ha
      refine leaf (e,i,a) (fun T => ?_)
      simp only [allowedNumericEvalRow,ht]
      by_cases hq : e/9=0
      · rw [ite_eq_left hq] at ha ⊢
        exact (Option.some.inj ha).symm
      · rw [ite_eq_right hq] at ha ⊢
        exact (Option.some.inj ha).symm
    · rw [traceExprAt,dite_eq_right he0,ht] at ha
      change evalFuel p (F+1) (if e/9=0 then Expr.left else Expr.zero) i=Option.some a at ha
      refine leaf (e,i,a) (fun T => ?_)
      simp only [allowedNumericEvalRow,ht]
      by_cases hq : e/9=0
      · rw [ite_eq_left hq] at ha ⊢
        exact (Option.some.inj ha).symm
      · rw [ite_eq_right hq] at ha ⊢
        exact (Option.some.inj ha).symm
    · rw [traceExprAt,dite_eq_right he0,ht] at ha
      change evalFuel p (F+1) (if e/9=0 then Expr.right else Expr.zero) i=Option.some a at ha
      refine leaf (e,i,a) (fun T => ?_)
      simp only [allowedNumericEvalRow,ht]
      by_cases hq : e/9=0
      · rw [ite_eq_left hq] at ha ⊢
        exact (Option.some.inj ha).symm
      · rw [ite_eq_right hq] at ha ⊢
        exact (Option.some.inj ha).symm
    · rw [traceExprAt,dite_eq_right he0,ht] at ha
      change evalFuel p (F+1) (if e/9=0 then Expr.oracle else Expr.zero) i=Option.some a at ha
      refine leaf (e,i,a) (fun T => ?_)
      simp only [allowedNumericEvalRow,ht]
      by_cases hq : e/9=0
      · rw [ite_eq_left hq] at ha ⊢
        exact ha
      · rw [ite_eq_right hq] at ha ⊢
        exact (Option.some.inj ha).symm
    · rw [traceExprAt,dite_eq_right he0,ht] at ha
      change (evalFuel p F (traceExprAt (e/9).unpair.1) i).bind (fun x =>
        (evalFuel p F (traceExprAt (e/9).unpair.2) i).bind
          (fun y => Option.some (Nat.pair x y)))=Option.some a at ha
      obtain ⟨x,hx,rest⟩ := Option.bind_eq_some_iff.mp ha
      obtain ⟨y,hy,hxy⟩ := Option.bind_eq_some_iff.mp rest
      have he : Nat.pair x y=a := Option.some.inj hxy
      subst a
      refine transcriptRealized_rule answer (transcriptRealized_union answer
        (ih (e/9).unpair.1 i x hx) (ih (e/9).unpair.2 i y hy)) (e,i,Nat.pair x y) ?_
      intro T hRows
      simp only [allowedNumericEvalRow,ht,Nat.unpair_pair]
      exact ⟨memberBefore (hRows _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))),
        memberBefore (hRows _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))⟩
    · rw [traceExprAt,dite_eq_right he0,ht] at ha
      change (evalFuel p F (traceExprAt (e/9).unpair.2) i).bind
        (evalFuel p F (traceExprAt (e/9).unpair.1))=Option.some a at ha
      obtain ⟨y,hy,hf⟩ := Option.bind_eq_some_iff.mp ha
      refine transcriptRealized_rule answer (transcriptRealized_union answer
        (ih (e/9).unpair.2 i y hy) (ih (e/9).unpair.1 y a hf)) (e,i,a) ?_
      intro T hRows
      simp only [allowedNumericEvalRow,ht]
      exact (rowValueBefore_iff T T.length _ _ _).mpr ⟨y,
        memberBefore (hRows _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))),
        memberBefore (hRows _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))⟩
    · have hExpr : traceExprAt e =
          Expr.prim (traceExprAt (e/9).unpair.1) (traceExprAt (e/9).unpair.2) := by
        rw [traceExprAt,dite_eq_right he0,ht]
        rfl
      rw [hExpr] at ha
      rcases hi : i.unpair with ⟨j,k⟩
      have he : i=Nat.pair j k := by simpa only [hi] using (Nat.pair_unpair i).symm
      subst i
      cases k with
      | zero =>
        have hf : evalFuel p F (traceExprAt (e/9).unpair.1) j=Option.some a := by
          simpa only [evalFuel,Nat.unpair_pair] using ha
        refine transcriptRealized_rule answer (ih (e/9).unpair.1 j a hf) (e,Nat.pair j 0,a) ?_
        intro T hRows
        simp only [allowedNumericEvalRow,ht,Nat.unpair_pair,ite_true]
        exact memberBefore (hRows _ (Finset.mem_singleton_self _))
      | succ k =>
        have hrec : (evalFuel p F (traceExprAt e) (Nat.pair j k)).bind (fun y =>
            evalFuel p F (traceExprAt (e/9).unpair.2) (Nat.pair j (Nat.pair k y)))=Option.some a := by
          rw [hExpr]
          simpa only [evalFuel,Nat.unpair_pair] using ha
        obtain ⟨y,hy,hg⟩ := Option.bind_eq_some_iff.mp hrec
        refine transcriptRealized_rule answer (transcriptRealized_union answer
          (ih e (Nat.pair j k) y hy)
          (ih (e/9).unpair.2 (Nat.pair j (Nat.pair k y)) a hg)) (e,Nat.pair j (k+1),a) ?_
        intro T hRows
        simp only [allowedNumericEvalRow,ht,Nat.unpair_pair,
          Nat.succ_ne_zero,ite_false,Nat.succ_sub_one]
        apply (rowValueBefore_iff T T.length _ _ _).mpr
        exact ⟨y,
          memberBefore (hRows _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))),
          memberBefore (hRows _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))⟩
    · rw [traceExprAt,dite_eq_right he0,ht] at ha
      change boundedSearch (fun k => evalFuel p F (traceExprAt (e/9)) (Nat.pair i k))
        (F+1) 0=Option.some a at ha
      obtain ⟨_,_,h0,hPrior⟩ := (boundedSearch_exact _ _ _ _).mp ha
      let V (j : ℕ) := (evalFuel p F (traceExprAt (e/9)) (Nat.pair i j)).getD 0
      have known (j : ℕ) (hj : j<a) :
          0 < V j ∧ evalFuel p F (traceExprAt (e/9)) (Nat.pair i j) = Option.some (V j) := by
        obtain ⟨v,hv,he⟩ := hPrior j (Nat.zero_le _) hj
        have hv' : V j=v := by simp only [V,he,Option.getD_some]
        exact ⟨hv'.symm ▸ hv,hv'.symm ▸ he⟩
      let priorRow (j : ℕ) : NumericEvalRow := (e/9,Nat.pair i j,V j)
      let D := (Finset.range a).image priorRow
      have hd : transcriptRealized answer D := by
        apply transcriptRealized_of_singletons
        intro r hr
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hr
        exact ih (e/9) (Nat.pair i j) (V j) (known j (Finset.mem_range.mp hj)).2
      refine transcriptRealized_rule answer
        (transcriptRealized_union answer (ih (e/9) (Nat.pair i a) 0 h0) hd) (e,i,a) ?_
      intro T hRows
      simp only [allowedNumericEvalRow,ht]
      refine ⟨memberBefore (hRows _ (Finset.mem_union_left _ (Finset.mem_singleton_self _))),?_⟩
      intro j
      have hm : priorRow j.val ∈ D := Finset.mem_image.mpr ⟨j.val,Finset.mem_range.mpr j.isLt,rfl⟩
      exact (rowValueBefore_iff T T.length _ _ _).mpr
        ⟨V j.val,memberBefore (hRows _ (Finset.mem_union_right _ hm)),(known j.val j.isLt).1⟩

theorem evaluates_traceExprAt_iff_hasTrace (p : ℕ → ℕ) (e i a : ℕ) :
    Evaluates p (traceExprAt e) i a ↔ ∃ T,certifiesNumericEval (fun j => Option.some (p j)) T e i a := by
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨T,hValid,hRow⟩ := transcriptRealized_of_evalFuelAt p F e i a hF
    exact ⟨T,hValid,(appears_before_length_iff T _ _ _).mpr
      (hRow _ (Finset.mem_singleton_self _))⟩
  · rintro ⟨T,h⟩
    exact nativeEval_of_numericTraceAt _ T p
      (fun _ _ hv => Option.some.inj hv) e i a h

end InvariantsUniversality.Chapter8.FixedBorelCounterexample

open Set Function
open InvariantsUniversality.SmoothFiber9416.JumpCode
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.SmoothFiber9416

/-- The ordinary halting jump on the actual singleton bit oracle, with
literal pairing of program code and input. This is a characteristic tape,
not a relative computation pretending to decide its own halting. -/
noncomputable def exactNativeJump (x : Tape) (k : ℕ) : Bool := by
  classical
  exact decide (∃ out, Evaluates (fun n => (x n).toNat) (exprAt k.unpair.1) k.unpair.2 out)

end InvariantsUniversality.SmoothFiber9416

open Set Function MeasureTheory
open scoped Classical
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.Chapter8.FixedBorelCounterexample
open InvariantsUniversality.SmoothFiber9416.JumpCode

namespace InvariantsUniversality.SmoothFiber9416.SharpUpper

def transcriptReadCylinder (T : List NumericEvalRow) (v : Fin T.length → ℕ) : Set Baire :=
  {p | ∀ i : Fin T.length, p (T[i.val]'i.isLt).2.1 = v i}

theorem transcriptReadCylinder_measurable (T : List NumericEvalRow) (v : Fin T.length → ℕ) :
    MeasurableSet (transcriptReadCylinder T v) := by
  have h : transcriptReadCylinder T v =
      ⋂ i : Fin T.length, (fun p : Baire => p (T[i.val]'i.isLt).2.1) ⁻¹' {v i} := by
    ext p
    simp only [transcriptReadCylinder, mem_ofPred_eq, mem_iInter, mem_preimage, mem_singleton_iff]
  rw [h]
  exact MeasurableSet.iInter (fun i =>
    (measurableSet_singleton (v i)).preimage (measurable_pi_apply ((T[i.val]'i.isLt).2.1)))

theorem certifiesActualNumericTrace_measurable (T : List NumericEvalRow) (e i a : ℕ) :
    MeasurableSet {p : Baire | certifiesNumericEval (fun j => Option.some (p j)) T e i a} := by
  let G : Set (Fin T.length → ℕ) := {v | ∃ p ∈ transcriptReadCylinder T v,
    certifiesNumericEval (fun j => Option.some (p j)) T e i a}
  have h : {p : Baire | certifiesNumericEval (fun j => Option.some (p j)) T e i a} =
      ⋃ v : G, transcriptReadCylinder T v.val := by
    ext p
    constructor
    · intro hp
      let v (i : Fin T.length) := p (T[i.val]'i.isLt).2.1
      have hr : p ∈ transcriptReadCylinder T v := by intro i; rfl
      exact mem_iUnion.mpr ⟨⟨v, p, hr, hp⟩, hr⟩
    · intro hp
      obtain ⟨v, hv⟩ := mem_iUnion.mp hp
      obtain ⟨q, hq, hQ⟩ := v.property
      have agree (r : NumericEvalRow) (hr : r ∈ T) :
          Option.some (q r.2.1) = Option.some (p r.2.1) := by
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
        let k : Fin T.length := ⟨j, hj⟩
        exact congrArg Option.some ((hq k).trans (hv k).symm)
      exact ⟨(validNumericEvalTrace_congrAnswer agree).mp hQ.1, hQ.2⟩
  rw [h]
  exact MeasurableSet.iUnion (fun v : G => transcriptReadCylinder_measurable T v.val)

theorem evaluates_borel_from_actualFiniteTrace (c : Expr) (i a : ℕ) :
    MeasurableSet {p : Baire | Evaluates p c i a} := by
  have h : {p : Baire | Evaluates p c i a} =
      ⋃ T : List NumericEvalRow,
        {p : Baire | certifiesNumericEval (fun j => Option.some (p j)) T (traceExprAddress c) i a} := by
    ext p
    simpa only [mem_ofPred_eq, mem_iUnion, traceExprAt_address] using
      evaluates_traceExprAt_iff_hasTrace p (traceExprAddress c) i a
  rw [h]
  exact MeasurableSet.iUnion (fun T => certifiesActualNumericTrace_measurable T (traceExprAddress c) i a)

def physicalTapeNumericValues (x : Tape) : ℕ → ℕ := fun i => (x i).toNat

theorem physicalTapeNumericValues_measurable : Measurable physicalTapeNumericValues := by
  apply measurable_pi_iff.mpr
  intro i
  exact (measurable_of_countable Bool.toNat).comp (measurable_pi_apply i)

theorem exactNativeJump_measurable : Measurable exactNativeJump := by
  apply measurable_pi_iff.mpr
  intro k
  apply measurable_to_bool
  have h :
      {x : Tape | exactNativeJump x k = true} =
        ⋃ v : ℕ, physicalTapeNumericValues ⁻¹'
          {p | Evaluates p (exprAt k.unpair.1) k.unpair.2 v} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, mem_preimage, exactNativeJump, decide_eq_true_eq]
    exact Iff.rfl
  change MeasurableSet {x : Tape | exactNativeJump x k = true}
  rw [h]
  exact MeasurableSet.iUnion (fun v =>
    (evaluates_borel_from_actualFiniteTrace (exprAt k.unpair.1) k.unpair.2 v).preimage
      physicalTapeNumericValues_measurable)

end InvariantsUniversality.SmoothFiber9416.SharpUpper


section
open Part
def PFun (α β : Type*) :=
  α → Part β

/-- `α →. β` is notation for the type `PFun α β` of partial functions from `α` to `β`. -/
infixr:25 " →. " => PFun


namespace PFun
variable {α β : Type*}
@[coe]
protected def lift (f : α → β) : α →. β := fun a => Part.some (f a)
instance coe : Coe (α → β) (α →. β) := ⟨PFun.lift⟩
end PFun

namespace Nat

section Rfind

variable (p : ℕ →. Bool)

private def lbp (m n : ℕ) : Prop :=
  m = n + 1 ∧ ∀ k ≤ n, false ∈ p k

private theorem wf_lbp (H : ∃ n, true ∈ p n ∧ ∀ k < n, (p k).Dom) : WellFounded (lbp p) :=
  ⟨by
    let ⟨n, pn⟩ := H
    suffices ∀ m k, n ≤ k + m → Acc (lbp p) k by exact fun a => this _ _ (Nat.le_add_left _ _)
    intro m k kn
    induction m generalizing k with (refine ⟨_, fun y r => ?_⟩; rcases r with ⟨rfl, a⟩)
    | zero => injection mem_unique pn.1 (a _ kn)
    | succ m IH => exact IH _ (by rw [Nat.add_right_comm]; exact kn)⟩

variable (H : ∃ n, true ∈ p n ∧ ∀ k < n, (p k).Dom)

/-- Find the smallest `n` satisfying `p n`, where all `p k` for `k < n` are defined as false.
Returns a subtype. -/
def rfindX : { n // true ∈ p n ∧ ∀ m < n, false ∈ p m } :=
  suffices ∀ k, (∀ n < k, false ∈ p n) → { n // true ∈ p n ∧ ∀ m < n, false ∈ p m } from
    this 0 fun _ => (Nat.not_lt_zero _).elim
  @WellFounded.fix _ _ (lbp p) (wf_lbp p H)
    (by
      intro m IH al
      have pm : (p m).Dom := by
        rcases H with ⟨n, h₁, h₂⟩
        rcases lt_trichotomy m n with (h₃ | h₃ | h₃)
        · exact h₂ _ h₃
        · rw [h₃]
          exact h₁.fst
        · injection mem_unique h₁ (al _ h₃)
      cases e : (p m).get pm
      · suffices ∀ᵉ k ≤ m, false ∈ p k from IH _ ⟨rfl, this⟩ fun n h => this _ (le_of_lt_succ h)
        intro n h
        rcases h.lt_or_eq_dec with h | h
        · exact al _ h
        · rw [h]
          exact ⟨_, e⟩
      · exact ⟨m, ⟨_, e⟩, al⟩)

end Rfind

/-- Find the smallest `n` satisfying `p n`, where all `p k` for `k < n` are defined as false.
Returns a `Part`. -/
def rfind (p : ℕ →. Bool) : Part ℕ :=
  ⟨_, fun h => (rfindX p h).1⟩

theorem rfind_spec {p : ℕ →. Bool} {n : ℕ} (h : n ∈ rfind p) : true ∈ p n :=
  h.snd ▸ (rfindX p h.fst).2.1

theorem rfind_min {p : ℕ →. Bool} {n : ℕ} (h : n ∈ rfind p) : ∀ {m : ℕ}, m < n → false ∈ p m :=
  @(h.snd ▸ @((rfindX p h.fst).2.2))

@[simp]
theorem rfind_dom {p : ℕ →. Bool} :
    (rfind p).Dom ↔ ∃ n, true ∈ p n ∧ ∀ {m : ℕ}, m < n → (p m).Dom :=
  Iff.rfl

theorem rfind_dom' {p : ℕ →. Bool} :
    (rfind p).Dom ↔ ∃ n, true ∈ p n ∧ ∀ {m : ℕ}, m ≤ n → (p m).Dom :=
  exists_congr fun _ =>
    and_congr_right fun pn =>
      ⟨fun H _ h => (Decidable.eq_or_lt_of_le h).elim (fun e => e.symm ▸ pn.fst) (H _), fun H _ h =>
        H (le_of_lt h)⟩

@[simp]
theorem mem_rfind {p : ℕ →. Bool} {n : ℕ} :
    n ∈ rfind p ↔ true ∈ p n ∧ ∀ {m : ℕ}, m < n → false ∈ p m :=
  ⟨fun h => ⟨rfind_spec h, @rfind_min _ _ h⟩, fun ⟨h₁, h₂⟩ => by
    let ⟨m, hm⟩ := dom_iff_mem.1 <| (@rfind_dom p).2 ⟨_, h₁, fun {m} mn => (h₂ mn).fst⟩
    rcases lt_trichotomy m n with (h | h | h)
    · injection mem_unique (h₂ h) (rfind_spec hm)
    · rwa [← h]
    · injection mem_unique h₁ (rfind_min hm h)⟩

end Nat

namespace Nat

/--
The type of partial functions recursive in a set of oracles `O` is the smallest type containing
the constant zero, the successor, left and right projections, each oracle `g ∈ O`,
and is closed under pairing, composition, primitive recursion, and μ-recursion.
-/
protected inductive RecursiveIn (O : Set (ℕ →. ℕ)) : (ℕ →. ℕ) → Prop
  | zero : Nat.RecursiveIn O fun _ => 0
  | succ : Nat.RecursiveIn O Nat.succ
  | left : Nat.RecursiveIn O fun n => (Nat.unpair n).1
  | right : Nat.RecursiveIn O fun n => (Nat.unpair n).2
  | oracle : ∀ g ∈ O, Nat.RecursiveIn O g
  | pair {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun n => (Nat.pair <$> f n <*> h n)
  | comp {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun n => h n >>= f
  | prec {f h : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) (hh : Nat.RecursiveIn O h) :
      Nat.RecursiveIn O fun p =>
        let (a, n) := Nat.unpair p
        n.rec (f a) fun y IH => do
          let i ← IH
          h (Nat.pair a (Nat.pair y i))
  | rfind {f : ℕ →. ℕ} (hf : Nat.RecursiveIn O f) :
      Nat.RecursiveIn O fun a =>
        Nat.rfind fun n => (fun m => m = 0) <$> f (Nat.pair a n)

end Nat

end

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set
def oracleSet (p : Baire) : Set (ℕ →. ℕ) := {fun i => Part.some (p i)}
end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function

def codeWord : Expr → List ℕ
  | .zero => [0]
  | .succ => [1]
  | .left => [2]
  | .right => [3]
  | .oracle => [4]
  | .pair a b => 5 :: (codeWord a ++ codeWord b)
  | .comp a b => 6 :: (codeWord a ++ codeWord b)
  | .prim a b => 7 :: (codeWord a ++ codeWord b)
  | .mu a => 8 :: codeWord a

def codeHeight : Expr → ℕ
  | .zero | .succ | .left | .right | .oracle => 1
  | .pair a b | .comp a b | .prim a b => max (codeHeight a) (codeHeight b)+1
  | .mu a => codeHeight a+1

theorem codeHeight_pos (c : Expr) : 0<codeHeight c := by cases c <;> simp [codeHeight]

theorem codeHeight_le_length (c : Expr) : codeHeight c≤(codeWord c).length := by
  induction c <;> simp only [codeHeight,codeWord,List.length_cons,List.length_nil,List.length_append]
  all_goals omega

theorem parse_codeWord (c : Expr) (suffix : List ℕ) (N : ℕ) (h : codeHeight c≤N) :
    parse N (codeWord c ++ suffix)=Option.some (c,suffix) := by
  induction c generalizing suffix N with
  | zero | succ | left | right | oracle =>
    cases N with
    | zero => simp [codeHeight] at h
    | succ N => rfl
  | pair a b iha ihb | comp a b iha ihb | prim a b iha ihb =>
    cases N with
    | zero => simp [codeHeight] at h
    | succ N =>
      have hA : codeHeight a≤N := by simp only [codeHeight] at h; omega
      have hB : codeHeight b≤N := by simp only [codeHeight] at h; omega
      simp only [codeWord,List.cons_append,List.append_assoc,parse,
        iha (codeWord b++suffix) N hA]
      change (parse N (codeWord b++suffix)).map _=_
      rw [ihb suffix N hB]
      rfl
  | mu a ih =>
    cases N with
    | zero => simp [codeHeight] at h
    | succ N =>
      have hA : codeHeight a≤N := by simpa only [codeHeight,Nat.succ_le_succ_iff] using h
      simp only [codeWord,List.cons_append,parse,ih suffix N hA]
      rfl

def exprIndex (c : Expr) : ℕ := Encodable.encode (codeWord c)

@[simp] theorem exprAt_index (c : Expr) : exprAt (exprIndex c)=c := by
  have h := parse_codeWord c [] (codeWord c).length (codeHeight_le_length c)
  rw [List.append_nil] at h
  simp [exprAt,exprIndex,h]

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

open Set Function Part

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function
def denote (p : Baire) : Expr → ℕ →. ℕ
  | .zero => fun _ => Part.some 0
  | .succ => fun i => Part.some (i+1)
  | .left => fun i => Part.some (Nat.unpair i).1
  | .right => fun i => Part.some (Nat.unpair i).2
  | .oracle => fun i => Part.some (p i)
  | .pair f g => fun i => Nat.pair <$> denote p f i <*> denote p g i
  | .comp f g => fun i => denote p g i >>= denote p f
  | .prim f g => fun i =>
    let (x,n) := Nat.unpair i
    n.rec (denote p f x) fun j prev => prev >>= fun r => denote p g (Nat.pair x (Nat.pair j r))
  | .mu f => fun i => Nat.rfind fun n => (fun m => decide (m=0)) <$> denote p f (Nat.pair i n)

theorem denote_recursiveIn (p : Baire) (c : Expr) : Nat.RecursiveIn (oracleSet p) (denote p c) := by
  induction c with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle => exact .oracle _ (mem_singleton _)
  | pair _ _ hf hg => exact .pair hf hg
  | comp _ _ hf hg => exact .comp hf hg
  | prim _ _ hf hg => exact .prec hf hg
  | mu _ hf => exact .rfind hf

theorem recursiveIn_denoted (p : Baire) {f : ℕ →. ℕ} (h : Nat.RecursiveIn (oracleSet p) f) :
    ∃ c : Expr, denote p c=f := by
  induction h with
  | zero => exact ⟨.zero,rfl⟩
  | succ => exact ⟨.succ,rfl⟩
  | left => exact ⟨.left,rfl⟩
  | right => exact ⟨.right,rfl⟩
  | oracle g hg =>
    have hG : g=(fun i => Part.some (p i)) := hg
    exact ⟨.oracle,hG.symm⟩
  | pair _ _ hA hB =>
    obtain ⟨a,rfl⟩ := hA
    obtain ⟨b,rfl⟩ := hB
    exact ⟨.pair a b,rfl⟩
  | comp _ _ hA hB =>
    obtain ⟨a,rfl⟩ := hA
    obtain ⟨b,rfl⟩ := hB
    exact ⟨.comp a b,rfl⟩
  | prec _ _ hA hB =>
    obtain ⟨a,rfl⟩ := hA
    obtain ⟨b,rfl⟩ := hB
    exact ⟨.prim a b,rfl⟩
  | rfind _ hA =>
    obtain ⟨a,rfl⟩ := hA
    exact ⟨.mu a,rfl⟩


theorem evaluates_denote (p : Baire) (c : Expr) :
    ∀ i a, Evaluates p c i a ↔ a∈denote p c i := by
  induction c with
  | zero | succ | left | right | oracle =>
    intro i a
    simp only [Evaluates,denote,Part.mem_some_iff]
    constructor
    · rintro ⟨(_ | F),h⟩
      · contradiction
      · exact (Option.some.inj h).symm
    · intro h
      exact ⟨1,congrArg Option.some h.symm⟩
  | pair f g hf hg =>
    intro i a
    rw [evaluates_pair_iff]
    change (∃ u v, Evaluates p f i u ∧ Evaluates p g i v ∧ Nat.pair u v=a) ↔
      a ∈ (Part.map Nat.pair (denote p f i)).bind (fun f' => Part.map f' (denote p g i))
    simp only [Part.mem_bind_iff,Part.mem_map_iff,hf,hg]
    constructor
    · rintro ⟨u,v,hu,hv,rfl⟩
      exact ⟨Nat.pair u,⟨u,hu,rfl⟩,v,hv,rfl⟩
    · rintro ⟨_,⟨u,hu,rfl⟩,v,hv,he⟩
      exact ⟨u,v,hu,hv,he⟩
  | comp f g hf hg =>
    intro i a
    rw [evaluates_comp]
    change (∃ y, Evaluates p g i y ∧ Evaluates p f y a) ↔ a ∈ (denote p g i).bind (denote p f)
    exact (exists_congr fun y => and_congr (hg i y) (hf y a)).trans
      (Part.mem_bind_iff (f:=denote p g i) (g:=denote p f) (b:=a)).symm
  | prim f g hf hg =>
    intro i
    have hAux (x n a : ℕ) : Evaluates p (.prim f g) (Nat.pair x n) a ↔
        a ∈ denote p (.prim f g) (Nat.pair x n) := by
      induction n generalizing a with
      | zero =>
        rw [evaluates_prim_zero]
        have hD : denote p (.prim f g) (Nat.pair x 0)=denote p f x := by
          simp only [denote,Nat.unpair_pair]
          rfl
        rw [hD]
        exact hf x a
      | succ n ih =>
        rw [evaluates_prim_succ]
        have hD : denote p (.prim f g) (Nat.pair x (n+1)) =
          (denote p (.prim f g) (Nat.pair x n)).bind (fun y =>
            denote p g (Nat.pair x (Nat.pair n y))) := by simp only [denote,Nat.unpair_pair]; rfl
        rw [hD,Part.mem_bind_iff]
        exact exists_congr fun y => and_congr (ih y) (hg _ a)
    simpa only [Nat.pair_unpair] using hAux (Nat.unpair i).1 (Nat.unpair i).2
  | mu f hf =>
    intro i a
    rw [evaluates_mu]
    change (Evaluates p f (Nat.pair i a) 0 ∧
      ∀ j<a, ∃ n, 0<n ∧ Evaluates p f (Nat.pair i j) n) ↔
      a ∈ Nat.rfind (fun n => Part.map (fun m => decide (m=0)) (denote p f (Nat.pair i n)))
    constructor
    · rintro ⟨hz,hh⟩
      refine Nat.mem_rfind.mpr ⟨(Part.mem_map_iff _).mpr ⟨0,(hf _ _).mp hz,rfl⟩,fun {j} hj => ?_⟩
      obtain ⟨n,hn,h⟩ := hh j hj
      exact (Part.mem_map_iff _).mpr ⟨n,(hf _ _).mp h,decide_eq_false (Nat.ne_of_gt hn)⟩
    · intro h
      obtain ⟨h0,hPrev⟩ := Nat.mem_rfind.mp h
      obtain ⟨n,hn,hnEq⟩ := (Part.mem_map_iff _).mp h0
      have h0' : n=0 := of_decide_eq_true hnEq
      refine ⟨(hf _ _).mpr (h0' ▸ hn),fun j hj => ?_⟩
      obtain ⟨d,hd,hdNe⟩ := (Part.mem_map_iff _).mp (hPrev hj)
      have hNe : d≠0 := fun he => by subst d; contradiction
      exact ⟨d,Nat.pos_of_ne_zero hNe,(hf _ _).mpr hd⟩


end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

open Set Function Part
open InvariantsUniversality.SmoothFiber9416.JumpCode

-- physical tape syntax
/-! Stock-only literal copies of the ordinary physical tape definitions
and native singleton substitution from the published §8.5.5 proof.
Tape is the exact earlier alias ℕ → Bool. -/
open Part
open InvariantsUniversality.SmoothFiber9416.JumpCode
namespace InvariantsUniversality.InvariantChoice.FiniteSlices
def physicalTapeOracle (x : Tape) : ℕ→.ℕ := fun i=>Part.some (x i).toNat
def physicalTapeReducesTo (x y : Tape) : Prop :=
  Nat.RecursiveIn ({physicalTapeOracle y} : Set (ℕ→.ℕ)) (physicalTapeOracle x)

end InvariantsUniversality.InvariantChoice.FiniteSlices

/-! The actual native cone tape relation is definitionally the
physical tape relation just checked in the arithmetic-degree block. -/
open Part
open InvariantsUniversality.InvariantChoice.FiniteSlices
namespace InvariantsUniversality.SmoothFiber9416
abbrev ConeTape := ℕ → Bool

abbrev boolTapeOracle (x : ConeTape) : Set (ℕ →. ℕ) :=
  {fun n => Part.some ((x n).toNat)}

def nativeTapeLe (x y : ConeTape) : Prop :=
  Nat.RecursiveIn (boolTapeOracle y) (fun n => Part.some ((x n).toNat))


end InvariantsUniversality.SmoothFiber9416

open Set Function

namespace InvariantsUniversality.SmoothFiber9416

/-- Arithmetic reducibility is finite iteration of the asserted jump
operator, followed by literal ordinary Turing reducibility. Until J is
bound to the accepted native halting jump this is an explicit seam. -/
def finiteJumpLe (J : ConeTape → ConeTape) (x y : ConeTape) : Prop :=
  ∃ n : ℕ, nativeTapeLe x ((J^[n]) y)

def finiteJumpEq (J : ConeTape → ConeTape) (x y : ConeTape) : Prop :=
  finiteJumpLe J x y ∧ finiteJumpLe J y x

end InvariantsUniversality.SmoothFiber9416

open InvariantsUniversality.Chapter8.FixedBorelCounterexample
open InvariantsUniversality.SmoothFiber9416.JumpCode

namespace InvariantsUniversality.SmoothFiber9416.SharpUpper

theorem actualTapeReducesTo_iff_literalCode (x y : Tape) :
    physicalTapeReducesTo x y ↔
      ∃ n, ∀ i, Evaluates (physicalTapeNumericValues y) (exprAt n) i ((x i).toNat) := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := recursiveIn_denoted (physicalTapeNumericValues y) h
    refine ⟨exprIndex c, fun i => ?_⟩
    rw [exprAt_index]
    apply (evaluates_denote (physicalTapeNumericValues y) c i ((x i).toNat)).mpr
    rw [hc]
    exact Part.mem_some _
  · rintro ⟨n, hn⟩
    have he : denote (physicalTapeNumericValues y) (exprAt n) = physicalTapeOracle x := by
      funext i
      apply Part.eq_some_iff.mpr
      exact (evaluates_denote (physicalTapeNumericValues y) (exprAt n) i ((x i).toNat)).mp (hn i)
    change Nat.RecursiveIn (oracleSet (physicalTapeNumericValues y)) (physicalTapeOracle x)
    rw [← he]
    exact denote_recursiveIn (physicalTapeNumericValues y) (exprAt n)

theorem actualPhysicalTapeReducibility_borel :
    MeasurableSet {p : Tape × Tape | physicalTapeReducesTo p.1 p.2} := by
  let slice (n i : ℕ) (v : Bool) : Set (Tape × Tape) :=
    {p | p.1 i = v} ∩ {p | Evaluates (physicalTapeNumericValues p.2) (exprAt n) i v.toNat}
  have hS (n i : ℕ) (v : Bool) : MeasurableSet (slice n i v) := by
    exact ((measurableSet_singleton v).preimage ((measurable_pi_apply i).comp measurable_fst)).inter
      ((evaluates_borel_from_actualFiniteTrace (exprAt n) i v.toNat).preimage
        (physicalTapeNumericValues_measurable.comp measurable_snd))
  have h : {p : Tape × Tape | physicalTapeReducesTo p.1 p.2} =
      ⋃ n : ℕ, ⋂ i : ℕ, ⋃ v : Bool, slice n i v := by
    ext p
    constructor
    · intro hp
      obtain ⟨n, hn⟩ := (actualTapeReducesTo_iff_literalCode p.1 p.2).mp hp
      exact mem_iUnion.mpr ⟨n, mem_iInter.mpr fun i => mem_iUnion.mpr ⟨p.1 i, rfl, hn i⟩⟩
    · intro hp
      obtain ⟨n, hn⟩ := mem_iUnion.mp hp
      apply (actualTapeReducesTo_iff_literalCode p.1 p.2).mpr
      refine ⟨n, fun i => ?_⟩
      obtain ⟨v, hvi, hC⟩ := mem_iUnion.mp (mem_iInter.mp hn i)
      exact hvi.symm ▸ hC
  rw [h]
  exact MeasurableSet.iUnion (fun n => MeasurableSet.iInter (fun i => MeasurableSet.iUnion (hS n i)))

theorem actualFiniteJumpLe_borel :
    MeasurableSet {p : Tape × Tape | finiteJumpLe exactNativeJump p.1 p.2} := by
  let f (n : ℕ) (p : Tape × Tape) := (p.1,(exactNativeJump^[n]) p.2)
  have hf (n : ℕ) : Measurable (f n) :=
    measurable_fst.prodMk ((exactNativeJump_measurable.iterate n).comp measurable_snd)
  have he : {p : Tape × Tape | finiteJumpLe exactNativeJump p.1 p.2} =
      ⋃ n, f n ⁻¹' {p : Tape × Tape | physicalTapeReducesTo p.1 p.2} := by
    ext p
    change (∃ n, physicalTapeReducesTo p.1 ((exactNativeJump^[n]) p.2)) ↔ _
    simp only [mem_iUnion,mem_preimage,mem_ofPred_eq,f]
  rw [he]
  exact MeasurableSet.iUnion fun n => actualPhysicalTapeReducibility_borel.preimage (hf n)

theorem actualArithmeticEquivalence_borel :
    MeasurableSet {p : Tape × Tape | finiteJumpEq exactNativeJump p.1 p.2} := by
  have hSwap : Measurable (fun p : Tape × Tape => (p.2,p.1)) := measurable_snd.prodMk measurable_fst
  exact actualFiniteJumpLe_borel.inter (actualFiniteJumpLe_borel.preimage hSwap)

end InvariantsUniversality.SmoothFiber9416.SharpUpper


open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices


private theorem recursiveIn_pointwise_eq {O : Set (ℕ →. ℕ)} {f g : ℕ→.ℕ}
    (h : Nat.RecursiveIn O f) (he : ∀ n, f n=g n) : Nat.RecursiveIn O g :=
  (funext he : f=g) ▸ h

private theorem recursiveIn_id {O : Set (ℕ →. ℕ)} :
    Nat.RecursiveIn O (fun n=>Part.some n) := by
  apply recursiveIn_pointwise_eq (Nat.RecursiveIn.pair (O:=O) Nat.RecursiveIn.left Nat.RecursiveIn.right)
  intro n
  simp [Seq.seq,Functor.map,Nat.pair_unpair]

/-- Compiles an actual numerical clock register of the form
`n ↦ (input,time)`, whose infinite repetitions are never certified
by a totality test. -/
theorem recursiveIn_iterated_step {O : Set (ℕ →. ℕ)} {step : ℕ→ℕ}
    (hstep : Nat.RecursiveIn O (fun n=>Part.some (step n))) :
    Nat.RecursiveIn O (fun n=>Part.some ((step^[n.unpair.2]) n.unpair.1)) := by
  let h : ℕ→.ℕ := fun n=>Part.some (step n.unpair.2.unpair.2)
  have hr : Nat.RecursiveIn O h := by
    exact recursiveIn_pointwise_eq
      (Nat.RecursiveIn.comp hstep (Nat.RecursiveIn.comp Nat.RecursiveIn.right Nat.RecursiveIn.right)) (fun n=>by simp [h,Bind.bind,Part.bind_some])
  have he (a n : ℕ) :
      Nat.rec (motive:=fun _=>Part ℕ) (Part.some a)
        (fun y IH=>IH.bind (fun i=>h (Nat.pair a (Nat.pair y i)))) n =
        Part.some ((step^[n]) a) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (Nat.rec (motive:=fun _=>Part ℕ) (Part.some a)
        (fun y IH=>IH.bind (fun i=>h (Nat.pair a (Nat.pair y i)))) n).bind
        (fun i=>h (Nat.pair a (Nat.pair n i))) = _
      rw [ih]
      simp [h,Function.iterate_succ_apply']
  apply recursiveIn_pointwise_eq (Nat.RecursiveIn.prec recursiveIn_id hr)
  intro p
  rcases p.unpair with ⟨a,n⟩
  exact he a n

end InvariantsUniversality.InvariantChoice.FiniteSlices

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices

abbrev ActualTotalRecursiveIn (O : Set (ℕ→.ℕ)) (f : ℕ→ℕ) : Prop :=
  Nat.RecursiveIn O (fun n=>Part.some (f n))

namespace ActualTotalRecursiveIn

variable {O : Set (ℕ→.ℕ)}

theorem id : ActualTotalRecursiveIn O (fun n=>n) := recursiveIn_id
theorem left : ActualTotalRecursiveIn O (fun a=>a.unpair.1) := Nat.RecursiveIn.left
theorem right : ActualTotalRecursiveIn O (fun a=>a.unpair.2) := Nat.RecursiveIn.right
theorem zero : ActualTotalRecursiveIn O (fun _=>0) := Nat.RecursiveIn.zero
theorem succ : ActualTotalRecursiveIn O Nat.succ := Nat.RecursiveIn.succ

theorem comp {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (f ∘ g) :=
  recursiveIn_pointwise_eq (Nat.RecursiveIn.comp hf hg) (fun x=>by simp [Bind.bind])

theorem pair {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>Nat.pair (f n) (g n)) :=
  recursiveIn_pointwise_eq (Nat.RecursiveIn.pair hf hg) (fun x=>by simp [Seq.seq,Functor.map])

theorem const (a : ℕ) : ActualTotalRecursiveIn O (fun _=>a) := by
  induction a with
  | zero => exact zero
  | succ a ih =>
    change ActualTotalRecursiveIn O (Nat.succ ∘ (fun _ : ℕ=>a))
    exact comp succ ih

theorem pred : ActualTotalRecursiveIn O Nat.pred := by
  have hJ : ActualTotalRecursiveIn O (fun n=>Nat.pair 0 n) := pair zero id
  have hStep : ActualTotalRecursiveIn O (fun n=>n.unpair.2.unpair.1) := comp left right
  apply recursiveIn_pointwise_eq (Nat.RecursiveIn.comp (Nat.RecursiveIn.prec zero hStep) hJ)
  intro n
  have he (a n : ℕ) :
      Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
        (fun y IH=>IH.bind (fun i=>Part.some (Nat.pair a (Nat.pair y i)).unpair.2.unpair.1)) n =
      Part.some n.pred := by
    cases n with
    | zero => rfl
    | succ n =>
      change (Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
        (fun y IH=>IH.bind (fun i=>Part.some (Nat.pair a (Nat.pair y i)).unpair.2.unpair.1)) n).bind
        (fun i=>Part.some (Nat.pair a (Nat.pair n i)).unpair.2.unpair.1) = _
      have hd (n : ℕ) : (Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
          (fun y IH=>IH.bind (fun i=>Part.some (Nat.pair a (Nat.pair y i)).unpair.2.unpair.1)) n).Dom := by
        induction n with
        | zero => trivial
        | succ n ih => exact ⟨ih,trivial⟩
      have h : (Nat.rec (motive:=fun _=>Part ℕ) (Part.some 0)
        (fun y IH=>IH.bind (fun i=>Part.some (Nat.pair a (Nat.pair y i)).unpair.2.unpair.1)) n).bind
          (fun _=>Part.some n) = Part.some n := by
        apply Part.eq_some_iff.mpr
        obtain ⟨i,hi⟩ := Part.dom_iff_mem.mp (hd n)
        exact Part.mem_bind_iff.mpr ⟨i,hi,Part.mem_some _⟩
      simpa only [Nat.unpair_pair,Nat.pred_succ] using h
  simpa [Bind.bind] using he 0 n

theorem sub : ActualTotalRecursiveIn O (fun a=>a.unpair.1-a.unpair.2) := by
  apply recursiveIn_pointwise_eq (recursiveIn_iterated_step pred)
  intro a
  have he (first second : ℕ) : (Nat.pred^[second]) first=first-second := by
    induction second with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih]
      change (first-n)-1=first-(n+1)
      omega
  exact congrArg Part.some (he a.unpair.1 a.unpair.2)

end ActualTotalRecursiveIn
end InvariantsUniversality.InvariantChoice.FiniteSlices

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn

variable {O : Set (ℕ→.ℕ)}

/-- Total arithmetic branch, choosing the first of two numeric
registers iff the independent test register is zero. -/
theorem chooseZero : ActualTotalRecursiveIn O
    (fun n=>if n.unpair.2=0 then n.unpair.1.unpair.1 else n.unpair.1.unpair.2) := by
  have hStep : ActualTotalRecursiveIn O (fun n=>n.unpair.1.unpair.2) := comp right left
  have hPrec := Nat.RecursiveIn.prec (show ActualTotalRecursiveIn O _ from left) hStep
  have he (a n : ℕ) :
      Nat.rec (motive:=fun _=>Part ℕ) (Part.some a.unpair.1)
          (fun _ IH=>IH.bind (fun _=>Part.some a.unpair.2)) n =
        Part.some (if n=0 then a.unpair.1 else a.unpair.2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      change (Nat.rec (motive:=fun _=>Part ℕ) (Part.some a.unpair.1)
          (fun _ IH=>IH.bind (fun _=>Part.some a.unpair.2)) n).bind
          (fun _=>Part.some a.unpair.2) = _
      simp [ih]
  apply recursiveIn_pointwise_eq hPrec
  intro z
  cases hz : z.unpair with
  | mk a n =>
    simp only [hz]
    simpa only [Bind.bind,Nat.unpair_pair] using he a n

theorem branchZero {test f g : ℕ→ℕ} (ht : ActualTotalRecursiveIn O test)
    (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>if test n=0 then f n else g n) := by
  apply recursiveIn_pointwise_eq (comp chooseZero (pair (pair hf hg) ht))
  intro n
  simp

end InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn

open Part
namespace InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn
variable {O : Set (ℕ→.ℕ)}

theorem add : ActualTotalRecursiveIn O (fun n=>n.unpair.1+n.unpair.2) := by
  apply recursiveIn_pointwise_eq (recursiveIn_iterated_step succ)
  intro n
  have hh (a k : ℕ) : (Nat.succ^[k]) a=a+k := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply',ih]; rfl
  exact congrArg Part.some (hh _ _)

theorem sum {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>f n+g n) := by
  apply recursiveIn_pointwise_eq (comp add (pair hf hg))
  intro n
  simp

theorem diff {f g : ℕ→ℕ} (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>f n-g n) := by
  apply recursiveIn_pointwise_eq (comp sub (pair hf hg))
  intro n
  simp


theorem branchEqConst {test f g : ℕ→ℕ} (a : ℕ) (ht : ActualTotalRecursiveIn O test)
    (hf : ActualTotalRecursiveIn O f) (hg : ActualTotalRecursiveIn O g) :
    ActualTotalRecursiveIn O (fun n=>if test n=a then f n else g n) := by
  apply recursiveIn_pointwise_eq
    (branchZero (sum (diff ht (const a)) (diff (const a) ht)) hf hg)
  intro n
  by_cases h : test n=a
  · simp [h]
  · have hh : test n-a+(a-test n)≠0 := by omega
    change Part.some (if test n-a+(a-test n)=0 then f n else g n)=
      Part.some (if test n=a then f n else g n)
    rw [ite_eq_right hh,ite_eq_right h]

end InvariantsUniversality.InvariantChoice.FiniteSlices.ActualTotalRecursiveIn


/-! Minimal native pointwise equality transport after the one public
historical `Nat.RecursiveIn` owner. This is not a runtime evaluator or
a second declaration of the historical private helper. -/

namespace InvariantsUniversality.SmoothFiber9416

theorem nativeRecursiveIn_pointwise_eq {O : Set (ℕ → Part ℕ)} {f g : ℕ → Part ℕ}
    (hf : Nat.RecursiveIn O f) (h : ∀ i, f i = g i) : Nat.RecursiveIn O g :=
  (funext h : f = g) ▸ hf

end InvariantsUniversality.SmoothFiber9416

/-!
Source tail after checked §8.3.1 ActualTotalRecursiveIn arithmetic and
recursiveIn_iterated_step (L10648). This is an actual native compilation
of serial past-output recursion, not a meta-level assertion of finite
computability.
-/

open Set Function Part
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.SmoothFiber9416.JumpCode

def pastRegisterTail (p : ℕ) : ℕ := p.unpair.2

def serialPastRegister (step : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => Nat.pair (step (Nat.pair n (serialPastRegister step n))) (serialPastRegister step n)

def serialRegisterOutput (step : ℕ → ℕ) (n : ℕ) : ℕ :=
  step (Nat.pair n (serialPastRegister step n))

/-- Oldest relative index j is read from a stack of length n by n-j-1
actual tail operations. The semantic equality only uses j<n. -/
def serialPastRead (n j p : ℕ) : ℕ :=
  ((pastRegisterTail^[n-j-1]) p).unpair.1

theorem serialPastRead_actual (step : ℕ → ℕ) (n j : ℕ) (hj : j < n) :
    serialPastRead n j (serialPastRegister step n) = serialRegisterOutput step j := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ n ih =>
    by_cases h : j = n
    · subst j
      simp only [serialPastRead, serialPastRegister, serialRegisterOutput]
      have h₀ : n+1-n-1 = 0 := by omega
      rw [h₀]
      simp only [Function.iterate_zero_apply, Nat.unpair_pair]
    · have hj' : j < n := by omega
      have h₁ : n+1-j-1 = (n-j-1)+1 := by omega
      rw [serialPastRead, h₁, Function.iterate_succ_apply, serialPastRegister]
      simp only [pastRegisterTail, Nat.unpair_pair]
      change serialPastRead n j (serialPastRegister step n) = _
      exact ih hj'

def serialPastMachineStep (step : ℕ → ℕ) (p : ℕ) : ℕ :=
  Nat.pair p.unpair.1.succ (Nat.pair (step p) p.unpair.2)

theorem serialPastMachine_state (step : ℕ → ℕ) (n : ℕ) :
    ((serialPastMachineStep step)^[n]) (Nat.pair 0 0) =
      Nat.pair n (serialPastRegister step n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [serialPastMachineStep, Nat.unpair_pair, serialPastRegister, Nat.succ_eq_add_one]

theorem serialPastMachineStep_native {O : Set (ℕ →. ℕ)} {step : ℕ → ℕ}
    (hStep : ActualTotalRecursiveIn O step) :
    ActualTotalRecursiveIn O (serialPastMachineStep step) :=
  ActualTotalRecursiveIn.pair
    (ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.succ ActualTotalRecursiveIn.left)
    (ActualTotalRecursiveIn.pair hStep ActualTotalRecursiveIn.right)

theorem serialPastRegister_native {O : Set (ℕ →. ℕ)} {step : ℕ → ℕ}
    (hStep : ActualTotalRecursiveIn O step) :
    ActualTotalRecursiveIn O (serialPastRegister step) := by
  have hInitial : ActualTotalRecursiveIn O (fun n => Nat.pair (Nat.pair 0 0) n) :=
    ActualTotalRecursiveIn.pair (ActualTotalRecursiveIn.const _) ActualTotalRecursiveIn.id
  have hPacked := ActualTotalRecursiveIn.comp (recursiveIn_iterated_step (serialPastMachineStep_native hStep)) hInitial
  have hRead := ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.right hPacked
  simpa only [Function.comp_def, Nat.unpair_pair, serialPastMachine_state] using hRead

theorem serialRegisterOutput_native {O : Set (ℕ →. ℕ)} {step : ℕ → ℕ}
    (hStep : ActualTotalRecursiveIn O step) :
    ActualTotalRecursiveIn O (serialRegisterOutput step) :=
  ActualTotalRecursiveIn.comp hStep
    (ActualTotalRecursiveIn.pair ActualTotalRecursiveIn.id (serialPastRegister_native hStep))

/-- The historical relative primitive recursion gives literal finite
register-tail lookup. The packed address is Nat.pair(n,Nat.pair(j,p)). -/
theorem serialPastRead_native {O : Set (ℕ →. ℕ)} :
    ActualTotalRecursiveIn O (fun a => serialPastRead a.unpair.1 a.unpair.2.unpair.1 a.unpair.2.unpair.2) := by
  have hN : ActualTotalRecursiveIn O (fun a => a.unpair.1) := ActualTotalRecursiveIn.left
  have hJ : ActualTotalRecursiveIn O (fun a => a.unpair.2.unpair.1) :=
    ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.left ActualTotalRecursiveIn.right
  have hP : ActualTotalRecursiveIn O (fun a => a.unpair.2.unpair.2) :=
    ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.right ActualTotalRecursiveIn.right
  have hsub := ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.sub (ActualTotalRecursiveIn.pair hN hJ)
  have hD := ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.pred hsub
  have ht : ActualTotalRecursiveIn O pastRegisterTail := ActualTotalRecursiveIn.right
  have hLoop := ActualTotalRecursiveIn.comp (recursiveIn_iterated_step ht) (ActualTotalRecursiveIn.pair hP hD)
  have hFirst := ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.left hLoop
  simpa only [Function.comp_def, Nat.unpair_pair, Nat.pred_eq_sub_one, serialPastRead] using hFirst

end InvariantsUniversality.SmoothFiber9416.JumpCode

open Set Function
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.SmoothFiber9416.JumpCode

/-- Parser success consumes exactly the advertised term and nothing
else. This is the missing converse of the historical parse_codeWord. -/
private theorem historicalAddressGate_parse_consumes_exact_word
    (N : ℕ) (w : List ℕ) (c : Expr) (rest : List ℕ)
    (hp : parse N w = Option.some (c, rest)) : w = codeWord c ++ rest := by
  induction N generalizing w c rest with
  | zero => cases w <;> simp only [parse] at hp <;> contradiction
  | succ N ih =>
    cases w with
    | nil =>
      simp only [parse] at hp
      contradiction
    | cons h tail =>
      have binaryPack (ctor : Expr → Expr → Expr) (tag : ℕ)
          (hCtor : ∀ a b, codeWord (ctor a b) = tag :: (codeWord a ++ codeWord b))
          (hParse : ((parse N tail).bind (fun (a, t) =>
            (parse N t).map (fun (b, r) => (ctor a b, r)))) = Option.some (c, rest)) :
          tag :: tail = codeWord c ++ rest := by
        cases hA : parse N tail with
        | none =>
          simp only [hA, Option.bind_none] at hParse
          contradiction
        | some av =>
          rcases av with ⟨a, t⟩
          cases hB : parse N t with
          | none =>
            simp only [hA, Option.bind_some, hB, Option.map_none] at hParse
            contradiction
          | some bt =>
            rcases bt with ⟨b, r⟩
            have he : ctor a b = c ∧ r = rest := by
              simpa only [hA, Option.bind_some, hB, Option.map_some, Option.some.injEq, Prod.mk.injEq]
                using hParse
            rcases he with ⟨rfl, rfl⟩
            have h₁ := ih tail a t hA
            have h₂ := ih t b r hB
            rw [h₁, h₂, hCtor]
            simp only [List.cons_append, List.append_assoc]
      have hTag : h = 0 ∨ h = 1 ∨ h = 2 ∨ h = 3 ∨ h = 4 ∨
          h = 5 ∨ h = 6 ∨ h = 7 ∨ h = 8 ∨ 9 ≤ h := by omega
      rcases hTag with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hBad
      · have he : (.zero : Expr) = c ∧ tail = rest := by
          simpa only [parse, Option.some.injEq, Prod.mk.injEq] using hp
        rcases he with ⟨rfl, rfl⟩
        rfl
      · have he : (.succ : Expr) = c ∧ tail = rest := by
          simpa only [parse, Option.some.injEq, Prod.mk.injEq] using hp
        rcases he with ⟨rfl, rfl⟩
        rfl
      · have he : (.left : Expr) = c ∧ tail = rest := by
          simpa only [parse, Option.some.injEq, Prod.mk.injEq] using hp
        rcases he with ⟨rfl, rfl⟩
        rfl
      · have he : (.right : Expr) = c ∧ tail = rest := by
          simpa only [parse, Option.some.injEq, Prod.mk.injEq] using hp
        rcases he with ⟨rfl, rfl⟩
        rfl
      · have he : (.oracle : Expr) = c ∧ tail = rest := by
          simpa only [parse, Option.some.injEq, Prod.mk.injEq] using hp
        rcases he with ⟨rfl, rfl⟩
        rfl
      · exact binaryPack Expr.pair 5 (fun _ _ => rfl) hp
      · exact binaryPack Expr.comp 6 (fun _ _ => rfl) hp
      · exact binaryPack Expr.prim 7 (fun _ _ => rfl) hp
      · cases hA : parse N tail with
        | none =>
          simp only [parse, hA, Option.map_none] at hp
          contradiction
        | some av =>
          rcases av with ⟨a, t⟩
          have he : Expr.mu a = c ∧ t = rest := by
            simpa only [parse, hA, Option.map_some, Option.some.injEq, Prod.mk.injEq] using hp
          rcases he with ⟨rfl, rfl⟩
          rw [ih tail a t hA]
          rfl
      · obtain ⟨s, rfl⟩ : ∃ s, h = s+9 := ⟨h-9, by omega⟩
        simp only [parse] at hp
        contradiction

/-- Invalid raw words use the literal historical zero default. This
uses parser soundness, not the unrelated oracle substitution/slot compiler. -/
theorem exprAt_encode_not_codeWord (w : List ℕ)
    (h : ¬ ∃ c : Expr, w = codeWord c) : exprAt (Encodable.encode w) = .zero := by
  simp only [exprAt, Encodable.encodek, Option.getD_some]
  cases hp : parse w.length w with
  | none => rfl
  | some ar =>
    rcases ar with ⟨c, rest⟩
    cases rest with
    | nil =>
      exact (h ⟨c, by simpa only [List.append_nil] using
        historicalAddressGate_parse_consumes_exact_word w.length w c [] hp⟩).elim
    | cons a rest => rfl

end InvariantsUniversality.SmoothFiber9416.JumpCode

open Set Function Part
open scoped Classical
open InvariantsUniversality.CompactIncompatibility.TreeLower
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416
open InvariantsUniversality.SmoothFiber9416.JumpCode

namespace InvariantsUniversality.SmoothFiber9416.JumpCode

/-- Literal simultaneous substitution occurrences of oracle, preserving
the recursor/minimizer and all syntactic addresses of the source program. -/
def substituteOracleExpr (u : Expr) : Expr → Expr
  | .zero => .zero
  | .succ => .succ
  | .left => .left
  | .right => .right
  | .oracle => u
  | .pair a b => .pair (substituteOracleExpr u a) (substituteOracleExpr u b)
  | .comp a b => .comp (substituteOracleExpr u a) (substituteOracleExpr u b)
  | .prim a b => .prim (substituteOracleExpr u a) (substituteOracleExpr u b)
  | .mu a => .mu (substituteOracleExpr u a)

theorem denote_substituteOracleExpr (x y : Baire) (u : Expr)
    (hu : denote y u = fun n => Part.some (x n)) (c : Expr) :
    denote y (substituteOracleExpr u c) = denote x c := by
  induction c with
  | zero | succ | left | right => rfl
  | oracle => exact hu
  | pair a b ha hb =>
    simp only [substituteOracleExpr, denote, ha, hb]
    rfl
  | comp a b ha hb =>
    simp only [substituteOracleExpr, denote, ha, hb]
    rfl
  | prim a b ha hb =>
    simp only [substituteOracleExpr, denote, ha, hb]
    rfl
  | mu a ha =>
    simp only [substituteOracleExpr, denote, ha]
    rfl

theorem exactNativeJump_readRawIndex (x : Tape) (k : ℕ) :
    exactNativeJump x k = true ↔
      (denote (fun n => (x n).toNat) (exprAt k.unpair.1) k.unpair.2).Dom := by
  classical
  simp only [exactNativeJump, decide_eq_true_eq]
  rw [Part.dom_iff_mem]
  exact exists_congr fun n => evaluates_denote (fun n => (x n).toNat) (exprAt k.unpair.1) k.unpair.2 n

end InvariantsUniversality.SmoothFiber9416.JumpCode

-- native historical raw translation
-- source: IUMSS9416-NativeFixedOracleTokenSubstitutionSplice-v1.lean
/-!
Actual primitive register implementation of fixed token substitution on
the historical natural pairing representation of a finite list. This is
syntax transduction only, not evaluation of a variable program.
-/

open Set Function Part
open InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.SmoothFiber9416.JumpCode

def prependEncodedTokens (word : List ℕ) (tail : ℕ) : ℕ :=
  word.foldr (fun h t => (Nat.pair h t).succ) tail

theorem prependEncodedTokens_native {O : Set (ℕ →. ℕ)} (word : List ℕ) :
    ActualTotalRecursiveIn O (prependEncodedTokens word) := by
  induction word with
  | nil => exact ActualTotalRecursiveIn.id
  | cons h w ih =>
    exact ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.succ
      (ActualTotalRecursiveIn.pair (ActualTotalRecursiveIn.const h) ih)

/-- A literal token 4 is replaced by the fixed full code word u.
The true tail of the current encoded list is strictly smaller, making
the translation total even on token words that are not well formed. -/
def rawTokenSubstitution (u : List ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 =>
    let q := n.unpair
    let t := rawTokenSubstitution u q.2
    if q.1 = 4 then prependEncodedTokens u t else (Nat.pair q.1 t).succ
termination_by k => k
decreasing_by exact (Nat.unpair_right_le n).trans_lt (Nat.lt_succ_self n)

def rawTokenSubstitutionStep (u : List ℕ) (a : ℕ) : ℕ :=
  let t := a.unpair.1
  let past := a.unpair.2
  if t = 0 then 0
  else
    let q := (t-1).unpair
    let hr := serialPastRead t q.2 past
    if q.1 = 4 then prependEncodedTokens u hr else (Nat.pair q.1 hr).succ

theorem rawTokenSubstitutionStep_native {O : Set (ℕ →. ℕ)} (u : List ℕ) :
    ActualTotalRecursiveIn O (rawTokenSubstitutionStep u) := by
  have hT : ActualTotalRecursiveIn O (fun a => a.unpair.1) := ActualTotalRecursiveIn.left
  have hPast : ActualTotalRecursiveIn O (fun a => a.unpair.2) := ActualTotalRecursiveIn.right
  have hPred := ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.pred hT
  have hHead := ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.left hPred
  have hTail := ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.right hPred
  have hRegAddr := ActualTotalRecursiveIn.pair hT (ActualTotalRecursiveIn.pair hTail hPast)
  have hReg := ActualTotalRecursiveIn.comp serialPastRead_native hRegAddr
  have hNew := ActualTotalRecursiveIn.comp (prependEncodedTokens_native u) hReg
  have hOld := ActualTotalRecursiveIn.comp ActualTotalRecursiveIn.succ
    (ActualTotalRecursiveIn.pair hHead hReg)
  have hNext := ActualTotalRecursiveIn.branchEqConst 4 hHead hNew hOld
  have hStep := ActualTotalRecursiveIn.branchZero hT ActualTotalRecursiveIn.zero hNext
  apply InvariantsUniversality.SmoothFiber9416.nativeRecursiveIn_pointwise_eq hStep
  intro a
  simp only [rawTokenSubstitutionStep, Function.comp_def, Nat.unpair_pair, Nat.pred_eq_sub_one]

theorem rawTokenSubstitution_serial_exact (u : List ℕ) :
    ∀ n, serialRegisterOutput (rawTokenSubstitutionStep u) n = rawTokenSubstitution u n := by
  intro n
  refine Nat.strong_induction_on n ?_
  intro n ih
  cases n with
  | zero => simp only [serialRegisterOutput, rawTokenSubstitutionStep, rawTokenSubstitution,
      Nat.unpair_pair, ↓reduceIte]
  | succ n =>
    have hPrior := (Nat.unpair_right_le n).trans_lt (Nat.lt_succ_self n)
    have hRead := serialPastRead_actual (rawTokenSubstitutionStep u) (n+1) n.unpair.2 hPrior
    change rawTokenSubstitutionStep u
      (Nat.pair (n+1) (serialPastRegister (rawTokenSubstitutionStep u) (n+1))) =
        rawTokenSubstitution u (n+1)
    rw [rawTokenSubstitution]
    simp only [rawTokenSubstitutionStep, Nat.unpair_pair,
      Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hRead]
    rw [ih _ hPrior]

theorem rawTokenSubstitution_native {O : Set (ℕ →. ℕ)} (u : List ℕ) :
    ActualTotalRecursiveIn O (rawTokenSubstitution u) :=
  (funext (rawTokenSubstitution_serial_exact u)) ▸
    serialRegisterOutput_native (rawTokenSubstitutionStep_native u)

end InvariantsUniversality.SmoothFiber9416.JumpCode


/-!
Literal historical prefix-code slot calculus for fixed oracle-token
substitution. The actual historical raw Nat converter replaces only
token 4 and does not evaluate a program. These are the missing
declarations consumed by exprAt_rawTokenSubstitution.
-/

open Function
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.SmoothFiber9416.JumpCode

def tokenArgumentCount : ℕ → Option ℕ
  | 0 | 1 | 2 | 3 | 4 => Option.some 0
  | 5 | 6 | 7 => Option.some 2
  | 8 => Option.some 1
  | _ => Option.none

/-- Reading with no pending slot rejects a nonempty suffix; the empty
suffix returns exactly the remaining number of open slots. -/
def prefixOpenSlots : ℕ → List ℕ → Option ℕ
  | k, [] => Option.some k
  | 0, _ :: _ => Option.none
  | k+1, a :: w => (tokenArgumentCount a).bind (fun l => prefixOpenSlots (k+l) w)

theorem prefixOpenSlots_codeWord (c : Expr) (k : ℕ) (tail : List ℕ) :
    prefixOpenSlots (k+1) (codeWord c ++ tail) = prefixOpenSlots k tail := by
  induction c generalizing k tail with
  | zero | succ | left | right | oracle => rfl
  | pair a b ha hb | comp a b ha hb | prim a b ha hb =>
    change prefixOpenSlots (k+1+1) ((codeWord a ++ codeWord b) ++ tail) = prefixOpenSlots k tail
    rw [List.append_assoc, ha (k+1) (codeWord b ++ tail), hb k tail]
  | mu a ha =>
    change prefixOpenSlots (k+1) (codeWord a ++ tail) = prefixOpenSlots k tail
    exact ha k tail

def substituteOracleTokenList (u : List ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: w =>
    if a=4 then u ++ substituteOracleTokenList u w
    else a :: substituteOracleTokenList u w

theorem substituteOracleTokenList_append (u w z : List ℕ) :
    substituteOracleTokenList u (w ++ z) =
      substituteOracleTokenList u w ++ substituteOracleTokenList u z := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    by_cases h : a=4
    · simp [substituteOracleTokenList,h,ih,List.append_assoc]
    · simp [substituteOracleTokenList,h,ih]

theorem substituteOracleTokenList_codeWord (u c : Expr) :
    substituteOracleTokenList (codeWord u) (codeWord c) = codeWord (substituteOracleExpr u c) := by
  induction c with
  | zero | succ | left | right => rfl
  | oracle => simp [codeWord,substituteOracleTokenList,substituteOracleExpr]
  | pair a b ha hb | comp a b ha hb | prim a b ha hb =>
    simp [codeWord,substituteOracleTokenList,substituteOracleTokenList_append,
      substituteOracleExpr,ha,hb]
  | mu a ha => simp [codeWord,substituteOracleTokenList,substituteOracleExpr,ha]

/-- True slot observations, including rejection of every malformed
prefix and trailing material, are invariant under full-term replacement. -/
theorem prefixOpenSlots_substituteOracleTokenList (u : Expr) (k : ℕ) (w : List ℕ) :
    prefixOpenSlots k (substituteOracleTokenList (codeWord u) w) =
      prefixOpenSlots k w := by
  induction w generalizing k with
  | nil => rfl
  | cons a w ih =>
    by_cases ha : a=4
    · subst a
      cases k with
      | zero => cases u <;> rfl
      | succ k =>
        change prefixOpenSlots (k+1) (codeWord u ++ substituteOracleTokenList (codeWord u) w) =
          prefixOpenSlots (k+1) (4::w)
        rw [prefixOpenSlots_codeWord, ih k]
        rfl
    · cases k with
      | zero => simp [substituteOracleTokenList,prefixOpenSlots,ha]
      | succ k =>
        simp only [substituteOracleTokenList,ite_eq_right ha,prefixOpenSlots]
        cases hT : tokenArgumentCount a with
        | none => simp only [Option.bind_none]
        | some q => simpa only [hT,Option.bind_some] using ih (k+q)

theorem prependEncodedTokens_encodeList (w z : List ℕ) :
    prependEncodedTokens w (Encodable.encode z) = Encodable.encode (w ++ z) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change (Nat.pair a (prependEncodedTokens w (Encodable.encode z))).succ =
      (Nat.pair a (Encodable.encode (w ++ z))).succ
    rw [ih]

theorem rawTokenSubstitution_encodeList (u w : List ℕ) :
    rawTokenSubstitution u (Encodable.encode w) = Encodable.encode (substituteOracleTokenList u w) := by
  induction w with
  | nil =>
    change rawTokenSubstitution u 0 = 0
    rw [rawTokenSubstitution]
  | cons a w ih =>
    change rawTokenSubstitution u (Nat.pair a (Encodable.encode w)).succ = _
    rw [rawTokenSubstitution]
    simp only [Nat.unpair_pair,ih,substituteOracleTokenList]
    by_cases h : a=4
    · simp only [ite_eq_left h,prependEncodedTokens_encodeList]
    · simp only [ite_eq_right h,Encodable.encode_list_cons,Encodable.encode_nat]

end InvariantsUniversality.SmoothFiber9416.JumpCode



-- source: IUMSS9416-ActualParserSlotCertificateAndSubstitutionSplice-v2.lean
open Set Function
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.SmoothFiber9416.JumpCode

/-- The slot checker is complete for exactly one raw term followed by
the claimed remaining pending argument slots. This also handles n=0,
when the suffix must be empty. -/
private theorem prefixSlots_factor (w : List ℕ) (n : ℕ)
    (hs : prefixOpenSlots (n+1) w = Option.some 0) :
    ∃ c : Expr, ∃ tail : List ℕ,
      w = codeWord c ++ tail ∧ prefixOpenSlots n tail = Option.some 0 := by
  suffices h : ∀ k (w : List ℕ), w.length = k → ∀ n,
      prefixOpenSlots (n+1) w = Option.some 0 →
      ∃ c : Expr, ∃ tail : List ℕ,
        w = codeWord c ++ tail ∧ prefixOpenSlots n tail = Option.some 0 from h w.length w rfl n hs
  intro k
  refine Nat.strong_induction_on k ?_
  intro k ih w hlen n hs
  cases w with
  | nil => simp only [prefixOpenSlots, Option.some.injEq, Nat.succ_ne_zero] at hs
  | cons t tail =>
    have hlt : tail.length < k := by simp only [List.length_cons] at hlen; omega
    have hBinary (ctor : Expr → Expr → Expr)
        (hCtor : ∀ a b, codeWord (ctor a b) = t :: (codeWord a ++ codeWord b))
        (hh : prefixOpenSlots (n+2) tail = Option.some 0) :
        ∃ c : Expr, ∃ rest : List ℕ,
          t :: tail = codeWord c ++ rest ∧ prefixOpenSlots n rest = Option.some 0 := by
      obtain ⟨a, r, ha, h₁⟩ := ih tail.length hlt tail rfl (n+1) hh
      have hr : r.length < k := by
        have h := congrArg List.length ha
        simp only [List.length_append] at h
        omega
      obtain ⟨b, rest, hb, h₂⟩ := ih r.length hr r rfl n h₁
      refine ⟨ctor a b, rest, ?_, h₂⟩
      rw [ha, hb, hCtor]
      simp only [List.cons_append, List.append_assoc]
    have hTag : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨
        t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ 9 ≤ t := by omega
    rcases hTag with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hBad
    · exact ⟨.zero, tail, rfl, hs⟩
    · exact ⟨.succ, tail, rfl, hs⟩
    · exact ⟨.left, tail, rfl, hs⟩
    · exact ⟨.right, tail, rfl, hs⟩
    · exact ⟨.oracle, tail, rfl, hs⟩
    · exact hBinary Expr.pair (fun _ _ => rfl) hs
    · exact hBinary Expr.comp (fun _ _ => rfl) hs
    · exact hBinary Expr.prim (fun _ _ => rfl) hs
    · obtain ⟨a, r, ha, hR⟩ := ih tail.length hlt tail rfl n hs
      exact ⟨Expr.mu a, r, by rw [ha]; rfl, hR⟩
    · obtain ⟨s, rfl⟩ : ∃ s, t = s+9 := ⟨t-9, by omega⟩
      simp only [prefixOpenSlots, tokenArgumentCount, Option.bind_none] at hs
      contradiction

theorem prefixSlots_valid_iff_codeWord (w : List ℕ) :
    prefixOpenSlots 1 w = Option.some 0 ↔ ∃ c : Expr, codeWord c = w := by
  constructor
  · intro hw
    obtain ⟨c, tail, hEq, ht⟩ := prefixSlots_factor w 0 hw
    have he : tail = [] := by
      cases tail with
      | nil => rfl
      | cons a r =>
        simp only [prefixOpenSlots] at ht
        contradiction
    exact ⟨c, by simpa only [he, List.append_nil] using hEq.symm⟩
  · rintro ⟨c, rfl⟩
    simpa only [List.append_nil, prefixOpenSlots] using prefixOpenSlots_codeWord c 0 []

private theorem exprAt_encode_invalid_defaults (w : List ℕ)
    (h : prefixOpenSlots 1 w ≠ Option.some 0) : exprAt (Encodable.encode w) = .zero := by
  apply exprAt_encode_not_codeWord
  rintro ⟨c, hWord⟩
  exact h ((prefixSlots_valid_iff_codeWord w).mpr ⟨c, hWord.symm⟩)

private theorem exprAt_encode_substituted_word (u : Expr) (w : List ℕ) :
    exprAt (Encodable.encode (substituteOracleTokenList (codeWord u) w)) =
      substituteOracleExpr u (exprAt (Encodable.encode w)) := by
  by_cases h : prefixOpenSlots 1 w = Option.some 0
  · obtain ⟨c, rfl⟩ := (prefixSlots_valid_iff_codeWord w).mp h
    rw [substituteOracleTokenList_codeWord]
    exact (exprAt_index (substituteOracleExpr u c)).trans (congrArg (substituteOracleExpr u) (exprAt_index c).symm)
  · have hh : prefixOpenSlots 1 (substituteOracleTokenList (codeWord u) w) ≠ Option.some 0 := by
      rw [prefixOpenSlots_substituteOracleTokenList]
      exact h
    rw [exprAt_encode_invalid_defaults _ hh, exprAt_encode_invalid_defaults _ h]
    rfl

theorem exprAt_rawTokenSubstitution (u : Expr) (k : ℕ) :
    exprAt (rawTokenSubstitution (codeWord u) k) = substituteOracleExpr u (exprAt k) := by
  let w := Denumerable.ofNat (List ℕ) k
  have h : Encodable.encode w = k := Denumerable.encode_ofNat k
  rw [← h, rawTokenSubstitution_encodeList]
  exact exprAt_encode_substituted_word u w

end InvariantsUniversality.SmoothFiber9416.JumpCode



-- source: IUMSS9416-ActualHaltingJumpMonotonicitySplice-v1.lean
/-!
Exact monotonicity of the actual historical ordinary halting jump.
An oracle implementation u is fixed; the reduction only translates
the queried raw program's oracle tokens and leaves its input intact.
Malformed codes keep the historical default behavior. No runtime for
an arbitrary encoded program is duplicated here.
-/

open Set Function Part
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.SmoothFiber9416

namespace InvariantsUniversality.SmoothFiber9416.JumpCode

def nativeOracleJumpAddress (u : Expr) (k : ℕ) : ℕ :=
  Nat.pair (rawTokenSubstitution (codeWord u) k.unpair.1) k.unpair.2

theorem nativeOracleJumpAddress_recursive {O : Set (ℕ →. ℕ)} (u : Expr) :
    ActualTotalRecursiveIn O (nativeOracleJumpAddress u) :=
  ActualTotalRecursiveIn.pair
    (ActualTotalRecursiveIn.comp (rawTokenSubstitution_native (codeWord u)) ActualTotalRecursiveIn.left)
    ActualTotalRecursiveIn.right

theorem exactNativeJump_nativeOracleJumpAddress (x y : Tape) (u : Expr)
    (hu : denote (fun n => (y n).toNat) u = fun n => Part.some ((x n).toNat)) (k : ℕ) :
    exactNativeJump x k = exactNativeJump y (nativeOracleJumpAddress u k) := by
  have h : exactNativeJump x k = true ↔ exactNativeJump y (nativeOracleJumpAddress u k) = true := by
    rw [exactNativeJump_readRawIndex, exactNativeJump_readRawIndex]
    simp only [nativeOracleJumpAddress, Nat.unpair_pair, exprAt_rawTokenSubstitution,
      denote_substituteOracleExpr _ _ u hu]
  cases hx : exactNativeJump x k <;> cases hy : exactNativeJump y (nativeOracleJumpAddress u k) <;> simp_all

theorem exactNativeJump_mono {x y : Tape} (h : physicalTapeReducesTo x y) :
    physicalTapeReducesTo (exactNativeJump x) (exactNativeJump y) := by
  obtain ⟨u, hu⟩ := recursiveIn_denoted (fun n => (y n).toNat) h
  let O : Set (ℕ →. ℕ) := {physicalTapeOracle (exactNativeJump y)}
  have hTape : ActualTotalRecursiveIn O (fun n => (exactNativeJump y n).toNat) :=
    Nat.RecursiveIn.oracle _ rfl
  have hr : ActualTotalRecursiveIn O (nativeOracleJumpAddress u) := nativeOracleJumpAddress_recursive u
  have he : (fun n => (exactNativeJump y (nativeOracleJumpAddress u n)).toNat) =
      (fun n => (exactNativeJump x n).toNat) :=
    funext (fun n => congrArg Bool.toNat (exactNativeJump_nativeOracleJumpAddress x y u hu n).symm)
  change ActualTotalRecursiveIn O (fun n => (exactNativeJump x n).toNat)
  exact he ▸ ActualTotalRecursiveIn.comp hTape hr

end InvariantsUniversality.SmoothFiber9416.JumpCode

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

private theorem physicalRecursiveIn_subst {O Q : Set (ℕ→.ℕ)} {f : ℕ→.ℕ}
    (h : Nat.RecursiveIn O f) (hq : ∀ g∈O,Nat.RecursiveIn Q g) :
    Nat.RecursiveIn Q f := by
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle g hg => exact hq g hg
  | pair _ _ ihf ihg => exact .pair ihf ihg
  | comp _ _ ihf ihg => exact .comp ihf ihg
  | prec _ _ ihf ihg => exact .prec ihf ihg
  | rfind _ ih => exact .rfind ih
theorem physicalTapeReducesTo_trans {x y z : Tape}
    (hx : physicalTapeReducesTo x y) (hy : physicalTapeReducesTo y z) :
    physicalTapeReducesTo x z := by
  apply physicalRecursiveIn_subst hx
  intro g hg
  have he : g=physicalTapeOracle y := hg
  exact he.symm ▸ hy

end InvariantsUniversality.InvariantChoice.FiniteSlices

namespace InvariantsUniversality.SmoothFiber9416

theorem nativeTapeLe_refl (x : ConeTape) : nativeTapeLe x x :=
  Nat.RecursiveIn.oracle _ rfl

theorem nativeTapeLe_trans {x y z : ConeTape} (hxy : nativeTapeLe x y)
    (hyz : nativeTapeLe y z) : nativeTapeLe x z :=
  physicalTapeReducesTo_trans hxy hyz

theorem nativeTapeLe_iterate_jump_mono (J : ConeTape → ConeTape)
    (monoJ : ∀ {x y}, nativeTapeLe x y → nativeTapeLe (J x) (J y))
    (n : ℕ) {x y : ConeTape} (h : nativeTapeLe x y) :
    nativeTapeLe ((J^[n]) x) ((J^[n]) y) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    simp only [Function.iterate_succ_apply']
    exact monoJ ih

theorem finiteJumpLe_trans (J : ConeTape → ConeTape)
    (monoJ : ∀ {x y}, nativeTapeLe x y → nativeTapeLe (J x) (J y))
    {x y z : ConeTape} (hxy : finiteJumpLe J x y) (hyz : finiteJumpLe J y z) :
    finiteJumpLe J x z := by
  obtain ⟨n, hn⟩ := hxy
  obtain ⟨m, hm⟩ := hyz
  refine ⟨n+m, ?_⟩
  rw [Function.iterate_add_apply]
  exact nativeTapeLe_trans hn (nativeTapeLe_iterate_jump_mono J monoJ n hm)

theorem finiteJumpEq_equivalence (J : ConeTape → ConeTape)
    (monoJ : ∀ {x y}, nativeTapeLe x y → nativeTapeLe (J x) (J y)) :
    Equivalence (finiteJumpEq J) :=
  ⟨fun x => ⟨⟨0, nativeTapeLe_refl x⟩, ⟨0, nativeTapeLe_refl x⟩⟩,
    fun h => ⟨h.2, h.1⟩,
    fun h k => ⟨finiteJumpLe_trans J monoJ h.1 k.1, finiteJumpLe_trans J monoJ k.2 h.2⟩⟩

end InvariantsUniversality.SmoothFiber9416

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

theorem evaluates_unique {p : Baire} {c : Expr} {i a b : ℕ}
    (ha : Evaluates p c i a) (hb : Evaluates p c i b) : a=b := by
  obtain ⟨F,hF⟩ := ha
  obtain ⟨G,hG⟩ := hb
  exact Option.some.inj ((evalFuel_extends p (le_max_left F G) c i a hF).symm.trans
    (evalFuel_extends p (le_max_right F G) c i b hG))

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.SmoothFiber9416.SharpUpper

noncomputable def literalCodeReadback (y : Tape) (n : ℕ) : Tape :=
  fun i => decide (Evaluates (physicalTapeNumericValues y) (exprAt n) i 1)

theorem actualTapeReducesTo_countable (y : Tape) :
    {x : Tape | physicalTapeReducesTo x y}.Countable := by
  apply (Set.countable_range (literalCodeReadback y)).mono
  intro x hx
  obtain ⟨n, hn⟩ := (actualTapeReducesTo_iff_literalCode x y).mp hx
  refine ⟨n, funext (fun i => ?_)⟩
  have h : Evaluates (physicalTapeNumericValues y) (exprAt n) i 1 ↔ (x i).toNat = 1 := by
    constructor
    · intro hOne
      exact evaluates_unique (hn i) hOne
    · intro he
      exact he ▸ hn i
  cases hx' : x i <;> simp [literalCodeReadback, h, hx']

theorem actualArithmeticEquivalence_classes_countable (y : Tape) :
    {x : Tape | finiteJumpEq exactNativeJump x y}.Countable := by
  apply (countable_iUnion (fun n => actualTapeReducesTo_countable ((exactNativeJump^[n]) y))).mono
  intro x hx
  obtain ⟨n,hn⟩ := hx.1
  exact mem_iUnion.mpr ⟨n,hn⟩

theorem actualArithmeticEquivalence_equivalence :
    Equivalence (finiteJumpEq exactNativeJump) :=
  finiteJumpEq_equivalence exactNativeJump
    (fun h => InvariantsUniversality.SmoothFiber9416.JumpCode.exactNativeJump_mono h)

end InvariantsUniversality.SmoothFiber9416.SharpUpper

#print axioms InvariantsUniversality.SmoothFiber9416.SharpUpper.actualArithmeticEquivalence_equivalence
#print axioms InvariantsUniversality.SmoothFiber9416.SharpUpper.actualArithmeticEquivalence_borel
#print axioms InvariantsUniversality.SmoothFiber9416.SharpUpper.actualArithmeticEquivalence_classes_countable

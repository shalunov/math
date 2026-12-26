import IUPrintedFiniteSupport871

namespace InvariantsUniversality.InvariantChoice.RelativeRandomness

open Set Filter MeasureTheory
open scoped ENNReal

variable {I X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- A code is a valid test at precisely those parameters where each of its
literal open levels passes the actual measure budget. -/
def admittedTest (μ : Measure Y) (U : I → ℕ → Set (X × Y))
    (budget : ℕ → ℝ≥0∞) (e : I) (x : X) : Prop :=
  ∀ n, μ (Prod.mk x ⁻¹' U e n) ≤ budget n

theorem admittedTest_borel (μ : Measure Y) [IsFiniteMeasure μ]
    (U : I → ℕ → Set (X × Y)) (mU : ∀ e n, MeasurableSet (U e n))
    (budget : ℕ → ℝ≥0∞) (e : I) :
    MeasurableSet {x | admittedTest μ U budget e x} := by
  rw [show {x | admittedTest μ U budget e x} =
    ⋂ n : ℕ, {x | μ (Prod.mk x ⁻¹' U e n) ≤ budget n} by
      ext x
      simp only [mem_ofPred_eq,mem_iInter,admittedTest]]
  exact MeasurableSet.iInter (fun n =>
    measurableSet_le (measurable_measure_prodMk_left (ν := μ) (mU e n)) measurable_const)

/-- A pair fails relative randomness iff one admitted code catches the
output at every level. The carrier of codes has not been restricted to
codes uniformly valid on all parameters. -/
def caughtByTest (μ : Measure Y) (U : I → ℕ → Set (X × Y))
    (budget : ℕ → ℝ≥0∞) (e : I) : Set (X × Y) :=
  Prod.fst ⁻¹' {x | admittedTest μ U budget e x} ∩ ⋂ n : ℕ, U e n

/-- The good graph is Borel without using determinacy. -/
def avoidsAllTests (μ : Measure Y) (U : I → ℕ → Set (X × Y))
    (budget : ℕ → ℝ≥0∞) : Set (X × Y) :=
  (⋃ e : I, caughtByTest μ U budget e)ᶜ

theorem avoidsAllTests_borel [Countable I] (μ : Measure Y) [IsFiniteMeasure μ]
    (U : I → ℕ → Set (X × Y)) (mU : ∀ e n, MeasurableSet (U e n))
    (budget : ℕ → ℝ≥0∞) :
    MeasurableSet (avoidsAllTests μ U budget) := by
  unfold avoidsAllTests caughtByTest
  exact (MeasurableSet.iUnion (fun e =>
    ((admittedTest_borel μ U mU budget e).preimage measurable_fst).inter
      (MeasurableSet.iInter (mU e)))).compl

omit [MeasurableSpace X] in
/-- For each fixed raw parameter, every valid code contributes a null
forbidden row; invalid codes contribute the empty set. -/
theorem caughtByTest_section_null (μ : Measure Y) (U : I → ℕ → Set (X × Y))
    (budget : ℕ → ℝ≥0∞)
    (arbitrarilySmall : ∀ ε : ℝ≥0∞, 0 < ε → ∃ n, budget n < ε)
    (e : I) (x : X) :
    μ (Prod.mk x ⁻¹' caughtByTest μ U budget e) = 0 := by
  classical
  by_cases admitted : admittedTest μ U budget e x
  · by_contra nz
    obtain ⟨n,hn⟩ := arbitrarilySmall _ (pos_iff_ne_zero.mpr nz)
    have sub : Prod.mk x ⁻¹' caughtByTest μ U budget e ⊆ Prod.mk x ⁻¹' U e n := by
      intro y hy
      have h : (x,y) ∈ ⋂ j : ℕ, U e j := hy.2
      exact mem_iInter.mp h n
    exact (not_lt_of_ge ((measure_mono sub).trans (admitted n))) hn
  · have empty : Prod.mk x ⁻¹' caughtByTest μ U budget e = (∅ : Set Y) := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact admitted hy.1
    rw [empty,measure_empty]

omit [MeasurableSpace X] in
theorem avoidsAllTests_section_conull [Countable I] (μ : Measure Y)
    (U : I → ℕ → Set (X × Y)) (budget : ℕ → ℝ≥0∞)
    (arbitrarilySmall : ∀ ε : ℝ≥0∞, 0 < ε → ∃ n, budget n < ε)
    (x : X) :
    ∀ᵐ y ∂μ, (x,y) ∈ avoidsAllTests μ U budget := by
  have hz : μ (Prod.mk x ⁻¹' (⋃ e : I, caughtByTest μ U budget e)) = 0 := by
    rw [Set.preimage_iUnion,measure_iUnion_null_iff]
    exact fun e => caughtByTest_section_null μ U budget arbitrarilySmall e x
  exact measure_eq_zero_iff_ae_notMem.mp hz

end InvariantsUniversality.InvariantChoice.RelativeRandomness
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

def SuccessExtends {A : Type} (u v : Option A) : Prop :=
  ∀ a, u=some a → v=some a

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
  | 0,_ => none
  | N+1,i =>
    match f i with
    | none => none
    | some 0 => some i
    | some (_+1) => boundedSearch f N (i+1)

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
  | 0,_,_ => none
  | F+1,c,i =>
    match c with
    | .zero => some 0
    | .succ => some (i+1)
    | .left => some (Nat.unpair i).1
    | .right => some (Nat.unpair i).2
    | .oracle => some (p i)
    | .pair a b => (evalFuel p F a i).bind fun m =>
      (evalFuel p F b i).bind fun n => some (Nat.pair m n)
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

def Evaluates (p : Baire) (c : Expr) (i a : ℕ) : Prop := ∃ F, evalFuel p F c i=some a

theorem evaluates_unique {p : Baire} {c : Expr} {i a b : ℕ}
    (ha : Evaluates p c i a) (hb : Evaluates p c i b) : a=b := by
  obtain ⟨F,hF⟩ := ha
  obtain ⟨G,hG⟩ := hb
  exact Option.some.inj ((evalFuel_extends p (le_max_left F G) c i a hF).symm.trans
    (evalFuel_extends p (le_max_right F G) c i b hG))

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
namespace InvariantsUniversality.CompactIncompatibility.TreeLower.ClosedLocalRead
/-- A finite adaptive calculation, accessing the two reals only by
explicit natural addresses. Each positively evaluated node is replayable
on any sufficiently long pair of prefixes. -/
inductive Read (A : Type) where
  | pure : A → Read A
  | input : ℕ → (ℕ → Read A) → Read A
  | witness : ℕ → (ℕ → Read A) → Read A

def Read.eval {A : Type} (x z : Baire) : Read A → A
  | .pure a => a
  | .input i f => (f (x i)).eval x z
  | .witness i f => (f (z i)).eval x z

def Read.bind {A B : Type} (r : Read A) (f : A → Read B) : Read B :=
  match r with
  | .pure a => f a
  | .input i g => .input i (fun j => (g j).bind f)
  | .witness i g => .witness i (fun j => (g j).bind f)

@[simp] theorem Read.eval_bind {A B : Type} (x z : Baire) (r : Read A) (f : A → Read B) :
    (r.bind f).eval x z=(f (r.eval x z)).eval x z := by
  induction r with
  | pure a => rfl
  | input i g ih => exact ih (x i)
  | witness i g ih => exact ih (z i)

end InvariantsUniversality.CompactIncompatibility.TreeLower.ClosedLocalRead

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleRegister
open Set Filter Topology
theorem continuous_discrete_dispatch {Z Y I : Type*}
    [TopologicalSpace Z] [TopologicalSpace Y] [TopologicalSpace I] [DiscreteTopology I]
    {k : Z → I} (hk : Continuous k) {f : I → Z → Y} (hf : ∀ i, Continuous (f i)) :
    Continuous (fun z => f (k z) z) := by
  apply continuous_iff_continuousAt.mpr
  intro z
  have hNear : ∀ᶠ w in 𝓝 z, k w = k z :=
    hk.continuousAt ((isOpen_discrete {k z}).mem_nhds (mem_singleton _))
  exact ((hf (k z)).continuousAt.tendsto).congr' (hNear.mono fun w hw => by change f (k z) w = f (k w) w; rw [hw])

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleRegister

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function ClosedLocalRead
open scoped Classical
def boundedSearchRead (f : ℕ → Read (Option ℕ)) : ℕ → ℕ → Read (Option ℕ)
  | 0,_ => .pure none
  | N+1,i => (f i).bind fun r =>
    match r with
    | none => .pure none
    | some 0 => .pure (some i)
    | some (_+1) => boundedSearchRead f N (i+1)

theorem boundedSearchRead_exact (f : ℕ → Read (Option ℕ)) (N i : ℕ) (x z : Baire) :
    (boundedSearchRead f N i).eval x z =
      boundedSearch (fun j => (f j).eval x z) N i := by
  induction N generalizing i with
  | zero => rfl
  | succ N ih =>
    rw [boundedSearchRead,Read.eval_bind,boundedSearch]
    rcases (f i).eval x z with (_ | _ | k)
    · rfl
    · rfl
    · exact ih (i+1)

def evalRead (oracle : ℕ → Read ℕ) : ℕ → Expr → ℕ → Read (Option ℕ)
  | 0,_,_ => .pure none
  | F+1,c,i =>
    match c with
    | .zero => .pure (some 0)
    | .succ => .pure (some (i+1))
    | .left => .pure (some (Nat.unpair i).1)
    | .right => .pure (some (Nat.unpair i).2)
    | .oracle => (oracle i).bind (fun n => .pure (some n))
    | .pair a b => (evalRead oracle F a i).bind fun r =>
      match r with
      | none => .pure none
      | some m => (evalRead oracle F b i).bind fun s => .pure (s.map (Nat.pair m))
    | .comp a b => (evalRead oracle F b i).bind fun r =>
      match r with | none => .pure none | some y => evalRead oracle F a y
    | .prim a b =>
      let (x,n) := Nat.unpair i
      match n with
      | 0 => evalRead oracle F a x
      | n+1 => (evalRead oracle F (.prim a b) (Nat.pair x n)).bind fun r =>
        match r with
        | none => .pure none
        | some y => evalRead oracle F b (Nat.pair x (Nat.pair n y))
    | .mu a => boundedSearchRead (fun n => evalRead oracle F a (Nat.pair i n)) (F+1) 0

theorem evalRead_exact (oracle : ℕ → Read ℕ) (x z : Baire) (F : ℕ) :
    ∀ c i, (evalRead oracle F c i).eval x z = evalFuel (fun j => (oracle j).eval x z) F c i := by
  induction F with
  | zero => exact fun _ _ => rfl
  | succ F ih =>
    intro c i
    cases c with
    | zero | succ | left | right => rfl
    | oracle => rw [evalRead,Read.eval_bind]; rfl
    | pair a b =>
      rw [evalRead,evalFuel,Read.eval_bind,ih]
      cases evalFuel (fun j => (oracle j).eval x z) F a i with
      | none => rfl
      | some y =>
        rw [Read.eval_bind,ih]
        cases evalFuel (fun j => (oracle j).eval x z) F b i <;> rfl
    | comp a b =>
      rw [evalRead,evalFuel,Read.eval_bind,ih]
      cases evalFuel (fun j => (oracle j).eval x z) F b i with
      | none => rfl
      | some y => exact ih a y
    | prim a b =>
      simp only [evalRead,evalFuel]
      rcases Nat.unpair i with ⟨a',_ | k⟩
      · exact ih a a'
      · dsimp only
        rw [Read.eval_bind,ih]
        cases evalFuel (fun j => (oracle j).eval x z) F (.prim a b) (Nat.pair a' k) with
        | none => rfl
        | some y => exact ih b _
    | mu a =>
      rw [evalRead,evalFuel,boundedSearchRead_exact]
      simp only [ih]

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

theorem codeHeight_le_length (c : Expr) : codeHeight c≤(codeWord c).length := by
  induction c <;> simp only [codeHeight,codeWord,List.length_cons,List.length_nil,List.length_append]
  all_goals omega

def parse : ℕ → List ℕ → Option (Expr×List ℕ)
  | 0,_ | _,[] => none
  | N+1,k::xs =>
    let binary (f : Expr→Expr→Expr) :=
      (parse N xs).bind fun (a,ys) =>
        (parse N ys).map fun (b,zs) => (f a b,zs)
    match k with
    | 0 => some (.zero,xs)
    | 1 => some (.succ,xs)
    | 2 => some (.left,xs)
    | 3 => some (.right,xs)
    | 4 => some (.oracle,xs)
    | 5 => binary .pair
    | 6 => binary .comp
    | 7 => binary .prim
    | 8 => (parse N xs).map fun (a,ys) => (.mu a,ys)
    | _ => none

theorem parse_codeWord (c : Expr) (suffix : List ℕ) (N : ℕ) (h : codeHeight c≤N) :
    parse N (codeWord c ++ suffix)=some (c,suffix) := by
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

def exprAt (n : ℕ) : Expr :=
  let w := (Encodable.decode (α:=List ℕ) n).getD []
  match parse w.length w with
  | some (c,[]) => c
  | _ => .zero

@[simp] theorem exprAt_index (c : Expr) : exprAt (exprIndex c)=c := by
  have h := parse_codeWord c [] (codeWord c).length (codeHeight_le_length c)
  rw [List.append_nil] at h
  simp [exprAt,exprIndex,h]

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function MeasureTheory ClosedLocalRead
open scoped Classical

theorem readEval_continuous {A : Type} [TopologicalSpace A] (r : Read A) (z : Baire) :
    Continuous (fun p : Baire => r.eval p z) := by
  induction r with
  | pure a => exact continuous_const
  | input j f ih =>
    have hk : Continuous (fun p : Baire => p j) := continuous_apply j
    exact OracleRegister.continuous_discrete_dispatch hk (f:=fun i p => (f i).eval p z) ih
  | witness j f ih => exact ih (z j)

local instance : TopologicalSpace (Option ℕ) := ⊥
local instance : DiscreteTopology (Option ℕ) := ⟨rfl⟩

theorem evalFuel_continuous (F : ℕ) (c : Expr) (i : ℕ) :
    Continuous (fun p : Baire => evalFuel p F c i) := by
  let r (j : ℕ) : Read ℕ := .input j Read.pure
  have h := readEval_continuous (evalRead r F c i) (fun _ => 0)
  convert h using 1
  funext x
  rw [evalRead_exact]
  rfl

theorem evaluates_borel (c : Expr) (i a : ℕ) : MeasurableSet {p : Baire | Evaluates p c i a} := by
  rw [show {p : Baire | Evaluates p c i a} =
    ⋃ F : ℕ, (fun p : Baire => evalFuel p F c i) ⁻¹' {some a} by ext p; simp [Evaluates]]
  exact MeasurableSet.iUnion fun F => ((isClosed_singleton (x:=some a)).preimage
    (evalFuel_continuous F c i)).measurableSet

def ExprTotal (c : Expr) (p : Baire) : Prop := ∀ i, ∃ a, Evaluates p c i a

noncomputable def exprOutput (c : Expr) (p : Baire) (i : ℕ) : ℕ :=
  if h : ∃ a, Evaluates p c i a then Classical.choose h else 0

theorem exprOutput_of_evaluates {c : Expr} {p : Baire} {i a : ℕ}
    (h : Evaluates p c i a) : exprOutput c p i=a := by
  have he : ∃ b, Evaluates p c i b := ⟨a,h⟩
  rw [exprOutput,dite_eq_left he]
  exact evaluates_unique (Classical.choose_spec he) h

noncomputable def expressionBank (fallback : Baire) (n : ℕ) (p : Baire) : Baire :=
  if ExprTotal (exprAt n) p then exprOutput (exprAt n) p else fallback

theorem expressionBank_exact (fallback : Baire) (p : Baire) (c : Expr) (g : Baire)
    (h : ∀ i, Evaluates p c i (g i)) : expressionBank fallback (exprIndex c) p=g := by
  have ht : ExprTotal c p := fun i => ⟨g i,h i⟩
  rw [expressionBank,exprAt_index,ite_eq_left ht]
  exact funext fun i => exprOutput_of_evaluates (h i)

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function
open scoped Classical

theorem boundedSearch_exact (f : ℕ → Option ℕ) (N i a : ℕ) :
    boundedSearch f N i=some a ↔ i ≤ a ∧ a < i + N ∧ f a=some 0 ∧
      ∀ j, i≤j → j<a → ∃ n, 0<n ∧ f j=some n := by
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
    choose val pos fuel spec using fun j : Fin a => h j.val j.isLt
    let N := max (max a F) ((Finset.univ : Finset (Fin a)).sup fuel)
    refine ⟨N+1,(boundedSearch_exact _ _ _ _).mpr ⟨Nat.zero_le _,?_,?_,?_⟩⟩
    · have hh : a≤N := (le_max_left _ _).trans (le_max_left _ _)
      omega
    · exact evalFuel_extends p ((le_max_right a F).trans (le_max_left _ _)) c _ _ hF
    · intro j _ hj
      let t : Fin a := ⟨j,hj⟩
      have ht : fuel t≤N := (Finset.le_sup (f:=fuel) (Finset.mem_univ t)).trans (le_max_right _ _)
      exact ⟨val t,pos t,evalFuel_extends p ht c _ _ (spec t)⟩


end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic


namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open Set Function

def oracleSet (p : Baire) : Set (ℕ →. ℕ) := {fun i => Part.some (p i)}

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
          change (evalFuel p F g i).bind (fun n => some (Nat.pair u n))=some a at h
          rw [hv] at h
          exact ⟨u,v,⟨F,hu⟩,⟨F,hv⟩,Option.some.inj h⟩
  · rintro ⟨u,v,⟨F,hF⟩,⟨G,hG⟩,rfl⟩
    refine ⟨max F G+1,?_⟩
    rw [evalFuel,evalFuel_extends p (le_max_left F G) f i u hF]
    change (evalFuel p (max F G) g i).bind (fun y => some (Nat.pair u y))=_
    rw [evalFuel_extends p (le_max_right F G) g i v hG]
    rfl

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
      exact ⟨1,congrArg some h.symm⟩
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

/-- Exact agreement with the pinned oracle-computability calculus,
including partiality and unbounded minimization. The only permitted
oracle is the specified real p. -/
theorem recursiveIn_compile_exact (p : Baire) {f : ℕ →. ℕ} :
    Nat.RecursiveIn (oracleSet p) f ↔ ∃ c : Expr, ∀ i a, Evaluates p c i a ↔ a∈f i := by
  constructor
  · intro h
    obtain ⟨c,rfl⟩ := recursiveIn_denoted p h
    exact ⟨c,evaluates_denote p c⟩
  · rintro ⟨c,h⟩
    have heq : denote p c=f := funext fun i => Part.ext fun a => ((evaluates_denote p c i a).symm.trans (h i a))
    exact heq ▸ denote_recursiveIn p c

end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

open Set MeasureTheory
open InvariantsUniversality.JPCube (Cantor)

def MatchesTape (code : Expr) (parent child : Cantor) : Prop :=
  ∀ n, Evaluates (fun i=>(parent i).toNat) code n (child n).toNat

theorem matchesTape_measurable {A : Type*} [MeasurableSpace A]
    (p q : A→Cantor) (hp : Measurable p) (hq : Measurable q) (code : Expr) :
    MeasurableSet {x | MatchesTape code (p x) (q x)} := by
  have hbase : Measurable (fun x i=>(p x i).toNat) :=
    measurable_pi_iff.mpr fun n=>
      (measurable_of_countable Bool.toNat).comp ((measurable_pi_apply n).comp hp)
  have hbit (n : ℕ) (a : Bool) : MeasurableSet {x | q x n=a} :=
    ((measurable_pi_apply n).comp hq) (measurableSet_singleton a)
  have h : {x | MatchesTape code (p x) (q x)} =
      ⋂ n : ℕ, ⋃ a : Bool, ({x | q x n=a} ∩
      {x | Evaluates (fun i=>(p x i).toNat) code n a.toNat}) := by
    ext x
    simp only [MatchesTape,mem_ofPred_eq,mem_iInter,mem_iUnion,mem_inter_iff]
    exact ⟨fun h n=>⟨q x n,rfl,h n⟩,fun h n=>by
      obtain ⟨a,ha,he⟩:=h n
      exact ha.symm ▸ he⟩
  rw [h]
  exact MeasurableSet.iInter fun n=>MeasurableSet.iUnion fun a=>
    (hbit n a).inter (hbase (evaluates_borel code n a.toNat))


end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

open Set Filter MeasureTheory
open scoped ENNReal
open InvariantsUniversality.JPCube (Cantor fairHaar)

/-- Relative programmability of the actual output tape, including exact
termination at every queried bit. This Borel form avoids a quantified
choice of handlers when passing to independent coordinates. -/
def CompilesTape (target oracle : Cantor) : Prop :=
  ∃ c : Expr, MatchesTape c oracle target

theorem compilesTape_measurable {A : Type*} [MeasurableSpace A]
    (p q : A→Cantor) (hp : Measurable p) (hq : Measurable q) :
    MeasurableSet {x | CompilesTape (p x) (q x)} := by
  rw [show {x | CompilesTape (p x) (q x)}=
      ⋃ n, {x | MatchesTape (exprAt n) (q x) (p x)} by
    ext x
    constructor
    · rintro ⟨c,h⟩
      exact mem_iUnion.mpr ⟨exprIndex c,by simpa only [mem_ofPred_eq,exprAt_index] using h⟩
    · intro h
      obtain ⟨n,hn⟩:=mem_iUnion.mp h
      exact ⟨exprAt n,hn⟩]
  exact MeasurableSet.iUnion fun n=>matchesTape_measurable q p hq hp _


end InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Part
open InvariantsUniversality.JPCube (Cantor)
open InvariantsUniversality.CompactIncompatibility.TreeLower (Baire)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

theorem compilesTape_iff_actual_recursiveIn (target oracle : Cantor) :
    CompilesTape target oracle ↔ ActualTotalRecursiveIn (oracleSet (fun i=>(oracle i).toNat))
      (fun i=>(target i).toNat) := by
  let p : Baire := fun i=>(oracle i).toNat
  let f : ℕ→.ℕ := fun i=>Part.some ((target i).toNat)
  have hf := recursiveIn_compile_exact p (f:=f)
  constructor
  · rintro ⟨c,hc⟩
    refine hf.mpr ⟨c,fun i a=>⟨?_,?_⟩⟩
    · intro ha
      have e : a=(target i).toNat := evaluates_unique ha (hc i)
      change a∈Part.some ((target i).toNat)
      exact Part.mem_some_iff.mpr e
    · intro ha
      change a∈Part.some ((target i).toNat) at ha
      rw [Part.mem_some_iff.mp ha]
      exact hc i
  · intro h
    obtain ⟨c,hc⟩:=hf.mp h
    exact ⟨c,fun i=>(hc i (target i).toNat).mpr (Part.mem_some _)⟩

end InvariantsUniversality.InvariantChoice.FiniteSlices


namespace InvariantsUniversality.InvariantChoice.FiniteSlices

open Set Filter MeasureTheory
open InvariantsUniversality.JPCube (Cantor fairHaar)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic

def actualTapeDegreeSame (x y : Cantor) : Prop :=
  physicalTapeReducesTo x y ∧ physicalTapeReducesTo y x

theorem actualTapeDegreeSame_equivalence : Equivalence actualTapeDegreeSame where
  refl _ := ⟨Nat.RecursiveIn.oracle _ rfl,Nat.RecursiveIn.oracle _ rfl⟩
  symm h := ⟨h.2,h.1⟩
  trans h g := ⟨physicalTapeReducesTo_trans h.1 g.1,physicalTapeReducesTo_trans g.2 h.2⟩

theorem actualTapeDegreeSame_borel :
    MeasurableSet {p : Cantor×Cantor | actualTapeDegreeSame p.1 p.2} := by
  rw [show {p : Cantor×Cantor | actualTapeDegreeSame p.1 p.2} =
      {p | CompilesTape p.1 p.2} ∩ {p | CompilesTape p.2 p.1} by
    ext p
    change (physicalTapeReducesTo p.1 p.2 ∧ physicalTapeReducesTo p.2 p.1) ↔
      (CompilesTape p.1 p.2 ∧ CompilesTape p.2 p.1)
    exact and_congr (compilesTape_iff_actual_recursiveIn _ _).symm
      (compilesTape_iff_actual_recursiveIn _ _).symm]
  exact (compilesTape_measurable _ _ measurable_fst measurable_snd).inter
    (compilesTape_measurable _ _ measurable_snd measurable_fst)

theorem actualTapeReducesTo_countable (p : Cantor) : {q | physicalTapeReducesTo q p}.Countable := by
  let P := fun n=>(p n).toNat
  let bank := fun n i=>decide (expressionBank (fun _=>0) n P i=1)
  apply (Set.countable_range bank).mono
  intro q h
  obtain ⟨c,hc⟩:=(compilesTape_iff_actual_recursiveIn _ _).mpr h
  have he := expressionBank_exact (fun _=>0) P c (fun n=>(q n).toNat) hc
  exact ⟨exprIndex c,by
    funext i
    change decide (expressionBank (fun _=>0) (exprIndex c) P i=1)=q i
    rw [he]
    cases hqi : q i <;> simp [hqi]⟩

theorem actualTapeDegreeSame_countable (p : Cantor) : {q | actualTapeDegreeSame p q}.Countable :=
  (actualTapeReducesTo_countable p).mono (fun _ h=>h.2)


end InvariantsUniversality.InvariantChoice.FiniteSlices
namespace InvariantsUniversality.InvariantChoice.RelativeRandomness

open Set Function Filter MeasureTheory Part
open scoped ENNReal Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests (rawCylinder_open)
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.JPCube (fairHaar)

theorem tapeNat_continuous : Continuous tapeNat := by
  apply continuous_pi
  intro n
  exact (continuous_of_discreteTopology : Continuous Bool.toNat).comp (continuous_apply n)

/-- The original finite-word cylinders produced by a partial oracle
enumeration. An invalid output number contributes no cylinder. -/
def oracleEnumeratedLevel (f : ℕ →. ℕ) (n : ℕ) : Set Tape :=
  {y | ∃ i : ℕ, ∃ w : Word, Encodable.encode w ∈ f (Nat.pair n i) ∧ y ∈ rawCylinder w}

/-- The level code is literal, using the same relative evaluator already
proved sound and complete for `Nat.RecursiveIn` on the original raw oracle. -/
def actualTestLevel (e n : ℕ) : Set (Tape × Tape) :=
  {z | ∃ i : ℕ, ∃ w : Word,
    Evaluates (tapeNat z.1) (exprAt e) (Nat.pair n i) (Encodable.encode w) ∧
      z.2 ∈ rawCylinder w}

theorem actualTestLevel_borel (e n : ℕ) : MeasurableSet (actualTestLevel e n) := by
  rw [show actualTestLevel e n = ⋃ i : ℕ, ⋃ w : Word,
    (tapeNat ⁻¹' {p | Evaluates p (exprAt e) (Nat.pair n i) (Encodable.encode w)}) ×ˢ rawCylinder w by
      ext z
      simp only [actualTestLevel,mem_ofPred_eq,mem_iUnion,mem_prod,mem_preimage]]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun w =>
    (((evaluates_borel (exprAt e) (Nat.pair n i) (Encodable.encode w)).preimage
      tapeNat_continuous.measurable).prod (rawCylinder_open w).measurableSet)

theorem oracleEnumeratedLevel_open (f : ℕ →. ℕ) (n : ℕ) :
    IsOpen (oracleEnumeratedLevel f n) := by
  classical
  rw [show oracleEnumeratedLevel f n = ⋃ i : ℕ, ⋃ w : Word,
      if Encodable.encode w ∈ f (Nat.pair n i) then rawCylinder w else ∅ by
    ext y
    simp only [oracleEnumeratedLevel,mem_ofPred_eq,mem_iUnion]
    apply exists_congr
    intro i
    apply exists_congr
    intro w
    by_cases h : Encodable.encode w ∈ f (Nat.pair n i) <;> simp [h]]
  exact isOpen_iUnion fun i => isOpen_iUnion fun w => by
    by_cases h : Encodable.encode w ∈ f (Nat.pair n i)
    · simpa only [ite_eq_left h] using rawCylinder_open w
    · simpa only [ite_eq_right h] using (isOpen_empty : IsOpen (∅ : Set Tape))

theorem actualTestLevel_section_exact (x : Tape) (e n : ℕ) :
    Prod.mk x ⁻¹' actualTestLevel e n =
      oracleEnumeratedLevel (denote (tapeNat x) (exprAt e)) n := by
  ext y
  change (∃ i : ℕ, ∃ w : Word, Evaluates (tapeNat x) (exprAt e)
    (Nat.pair n i) (Encodable.encode w) ∧ y ∈ rawCylinder w) ↔ _
  simp only [oracleEnumeratedLevel,mem_ofPred_eq,evaluates_denote]

/-- A test level n is allowed the original fair budget 2^(-n-1);
numbering levels from zero is the only index shift. -/
noncomputable def fairTestBudget (n : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹) ^ (n+1)

private theorem fairTestBudget_small (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ n : ℕ, fairTestBudget n < ε := by
  have hbase : ((2 : ℝ≥0∞)⁻¹) < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  have hlim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hbase
  obtain ⟨n,hn⟩ := (hlim.eventually (gt_mem_nhds hε)).exists
  have hcoord : fairTestBudget n ≤ ((2 : ℝ≥0∞)⁻¹) ^ n := by
    rw [fairTestBudget,pow_succ]
    exact (mul_le_mul_right hbase.le _).trans_eq (mul_one _)
  exact ⟨n,hcoord.trans_lt hn⟩

/-- Literal relative Martin-Löf randomness, using every actual uniform
oracle-c.e. family of finite-word cylinders with its actual level bounds. -/
def MartinLofRelative (x y : Tape) : Prop :=
  ∀ f : ℕ →. ℕ, Nat.RecursiveIn (tapeOracle x) f →
    (∀ n, fairHaar (oracleEnumeratedLevel f n) ≤ fairTestBudget n) →
    ∃ n, y ∉ oracleEnumeratedLevel f n

theorem martinLofRelative_bank_exact (x y : Tape) :
    MartinLofRelative x y ↔
      (x,y) ∈ avoidsAllTests fairHaar actualTestLevel fairTestBudget := by
  classical
  change MartinLofRelative x y ↔ (x,y) ∉ ⋃ e : ℕ, caughtByTest fairHaar actualTestLevel fairTestBudget e
  constructor
  · intro rand h
    obtain ⟨e,he⟩ := mem_iUnion.mp h
    let f := denote (tapeNat x) (exprAt e)
    have recF : Nat.RecursiveIn (tapeOracle x) f :=
      denote_recursiveIn (tapeNat x) (exprAt e)
    have adm : admittedTest fairHaar actualTestLevel fairTestBudget e x := he.1
    have mass (n : ℕ) : fairHaar (oracleEnumeratedLevel f n) ≤ fairTestBudget n := by
      change fairHaar (oracleEnumeratedLevel (denote (tapeNat x) (exprAt e)) n) ≤ _
      rw [← actualTestLevel_section_exact]
      exact adm n
    obtain ⟨n,hn⟩ := rand f recF mass
    have inside : (x,y) ∈ actualTestLevel e n := mem_iInter.mp he.2 n
    apply hn
    change y ∈ oracleEnumeratedLevel (denote (tapeNat x) (exprAt e)) n
    rw [← actualTestLevel_section_exact]
    exact inside
  · intro good f recF mass
    obtain ⟨e,he⟩ := recursiveIn_denoted (tapeNat x) recF
    let code := exprIndex e
    have eq (n : ℕ) : Prod.mk x ⁻¹' actualTestLevel code n = oracleEnumeratedLevel f n := by
      rw [actualTestLevel_section_exact]
      simp only [code,exprAt_index,he]
    by_contra! h
    apply good
    apply mem_iUnion.mpr
    refine ⟨code,?_,?_⟩
    · change admittedTest fairHaar actualTestLevel fairTestBudget code x
      intro n
      rw [eq n]
      exact mass n
    · apply mem_iInter.mpr
      intro n
      change y ∈ Prod.mk x ⁻¹' actualTestLevel code n
      rw [eq n]
      exact h n

theorem martinLofRelative_borel : MeasurableSet {z : Tape × Tape | MartinLofRelative z.1 z.2} := by
  convert avoidsAllTests_borel fairHaar actualTestLevel actualTestLevel_borel fairTestBudget using 1
  ext z
  exact martinLofRelative_bank_exact z.1 z.2

theorem martinLofRelative_conull (x : Tape) : ∀ᵐ y ∂fairHaar, MartinLofRelative x y := by
  filter_upwards [avoidsAllTests_section_conull fairHaar actualTestLevel fairTestBudget
    fairTestBudget_small x] with y hy
  exact (martinLofRelative_bank_exact x y).mpr hy

end InvariantsUniversality.InvariantChoice.RelativeRandomness

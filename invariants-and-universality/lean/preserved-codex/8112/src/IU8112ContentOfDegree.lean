import IUPrintedGenericRelativeRandomness864
import Mathlib.Computability.Primrec.List

/-!
# Content of a degree

InvariantChoice, §8.11.2 (inv:l:schnorr).
The main theorem is Content8112.printed_content_of_degree_8_11_2.
The relative evaluator, tape reducibility, Martin-Löf tests, and fair measure are public imports.
All additional arguments are proved here.
-/

open Set Function Filter MeasureTheory Encodable
open scoped ENNReal Topology
open InvariantsUniversality.Chapter8.RawRepresentations
open InvariantsUniversality.Chapter8.RawBudgetGame
open InvariantsUniversality.Chapter8.ClassHitTests
open InvariantsUniversality.Chapter8.DegreeObstructions (tapeNat tapeOracle)
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.JPCube (fairHaar)

namespace Content8112

/- The oracle is a physical tape. The jump uses the public diagonal program numbering.
At precision k the numerator a names the lower endpoint a / 2^(k+1).
The certified interval has width 2^(-k), allowing either adjacent dyadic at ties.
Level n has the printed budget for n+1. -/
noncomputable section

abbrev Red := physicalTapeReducesTo
abbrev Rec (b : Tape) := Nat.RecursiveIn (tapeOracle b)
abbrev Total (b : Tape) (g : ℕ → ℕ) := Rec b (fun i => Part.some (g i))
def emptyTape : Tape := fun _ => false
def jump (u : Tape) : Tape := by
  classical
  exact fun e => decide (∃ a, Evaluates (tapeNat u) (exprAt e) e a)

def degree (x : Tape) : Set Tape := {y | actualTapeDegreeSame y x}
def dy (k : ℕ) : ℝ≥0∞ := ((2 : ℝ≥0∞)⁻¹)^k

/-- A dyadic with a certified closed error interval of width 2^(-k). -/
def Names (μ : ℝ≥0∞) (k a : ℕ) : Prop :=
  (a : ℝ≥0∞) * dy (k+1) ≤ μ ∧ μ ≤ (↑a + 2) * dy (k+1)

def Named (b : Tape) (μ : ℝ≥0∞) : Prop :=
  ∃ a, Total b a ∧ ∀ k, Names μ k (a k)

def Uniform (b : Tape) (f : ℕ →. ℕ) : Prop :=
  ∃ a, Total b a ∧ ∀ n k, Names (fairHaar (oracleEnumeratedLevel f n)) k (a (Nat.pair n k))

def Admissible (b : Tape) (U : Set Tape) : Prop :=
  (∃ f n, Rec b f ∧ U = oracleEnumeratedLevel f n) ∧ Named b (fairHaar U)

def s_b (b : Tape) (D : Set Tape) : ℝ≥0∞ :=
  sInf {z | ∃ U, D ⊆ U ∧ Admissible b U ∧ z = fairHaar U}

def MLTest (b : Tape) (f : ℕ →. ℕ) : Prop :=
  Rec b f ∧ ∀ n, fairHaar (oracleEnumeratedLevel f n) ≤ fairTestBudget n

def SchnorrTest (b : Tape) (f : ℕ →. ℕ) : Prop := MLTest b f ∧ Uniform b f

def SR (b r : Tape) : Prop :=
  ∀ f, SchnorrTest b f → ∃ n, r ∉ oracleEnumeratedLevel f n

def MLR := MartinLofRelative emptyTape

end

/- Total effective functions on primcodable types and changes of oracle. -/
noncomputable section

variable {b u : Tape} {f g : ℕ → ℕ}

theorem substRec {O Q : Set (ℕ →. ℕ)} {p : ℕ →. ℕ}
    (h : Nat.RecursiveIn O p) (hQ : ∀ r ∈ O, Nat.RecursiveIn Q r) :
    Nat.RecursiveIn Q p := by
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | oracle r hr => exact hQ r hr
  | pair _ _ a b => exact .pair a b
  | comp _ _ a b => exact .comp a b
  | prec _ _ a b => exact .prec a b
  | rfind _ a => exact .rfind a

theorem liftRec {p : ℕ →. ℕ} (h : Rec u p) (e : Red u b) : Rec b p :=
  substRec h (by rintro _ rfl; exact e)

theorem compT (hf : Total b f) (hg : Total b g) : Total b (fun i => f (g i)) := by
  unfold Total Rec
  convert Nat.RecursiveIn.comp hf hg using 1; apply iff_of_eq; congr 1
  funext i; exact (Part.bind_some _ _).symm

theorem pairT (hf : Total b f) (hg : Total b g) : Total b (fun i => Nat.pair (f i) (g i)) :=
  by
    unfold Total Rec
    convert Nat.RecursiveIn.pair hf hg using 1; apply iff_of_eq; congr 1
    funext i; simp; exact (Part.bind_some _ _).symm.trans (by rfl)

theorem precT (hf : Total b f) (hg : Total b g) :
    Total b (Nat.unpaired fun z n => n.rec (f z) fun y ih => g (Nat.pair z (Nat.pair y ih))) := by
  have e := Nat.RecursiveIn.prec hf hg
  unfold Total Rec
  convert e using 1; apply iff_of_eq; congr 1
  funext x
  obtain ⟨z,n,rfl⟩ : ∃ z n, x = Nat.pair z n := ⟨_,_,(Nat.pair_unpair x).symm⟩
  simp only [Nat.unpaired,Nat.unpair_pair]
  induction n with
  | zero => rfl
  | succ n ih => simp only [← ih];exact (Part.bind_some _ _).symm

theorem total_of_prim (b : Tape) (h : Nat.Primrec f) : Total b f := by
  induction h with
  | zero => exact .zero
  | succ => exact .succ
  | left => exact .left
  | right => exact .right
  | pair _ _ x y => exact pairT x y
  | comp _ _ x y => exact compT x y
  | prec _ _ x y => exact precT x y

theorem primT (b : Tape) (h : Primrec f) : Total b f := total_of_prim b (Primrec.nat_iff.mp h)

variable {A B C D : Type} [Primcodable A] [Primcodable B] [Primcodable C] [Primcodable D]
def Eff (b : Tape) (p : A → B) : Prop :=
  ∃ t : ℕ → ℕ, Total b t ∧ ∀ x, t (encode x) = encode (p x)

theorem effPrim (b : Tape) {p : A → B} (h : Primrec p) : Eff b p := by
  let t := fun n => encode ((decode (α:=A) n).map p)
  refine ⟨fun n => t n - 1,compT (primT b (Primrec.nat_sub.comp Primrec.id
    (Primrec.const 1))) (total_of_prim b h),fun x => ?_⟩
  simp only [t,encodek,Option.map_some]
  exact Nat.succ_sub_one _

theorem eff_nat : Eff b f ↔ Total b f := by
  constructor
  · rintro ⟨t,h,e⟩
    exact (show t = f from funext e) ▸ h
  · exact fun h => ⟨f,h,fun _ => rfl⟩

theorem Eff.comp {p : B → C} {q : A → B} (hp : Eff b p) (hq : Eff b q) :
    Eff b (fun i => p (q i)) := by
  obtain ⟨t,h,e⟩ := hp
  obtain ⟨s,k,r⟩ := hq
  exact ⟨_,compT h k,fun i => by rw [r,e]⟩

theorem Eff.pair {p : A → B} {q : A → C} (hp : Eff b p) (hq : Eff b q) :
    Eff b (fun i => (p i, q i)) := by
  obtain ⟨t,h,e⟩ := hp
  obtain ⟨s,k,r⟩ := hq
  exact ⟨_,pairT h k,fun i => by rw [e,r,encode_prod_val]⟩

theorem Eff.post {p : A → B} {q : B → C} (hp : Eff b p) (hq : Primrec q) :
    Eff b (fun i => q (p i)) := (effPrim b hq).comp hp

theorem Eff.pre {p : B → C} {q : A → B} (hp : Eff b p) (hq : Primrec q) :
    Eff b (fun i => p (q i)) := hp.comp (effPrim b hq)

theorem Eff.recN {p : A → B} {q : A × ℕ × B → B} (hp : Eff b p) (hq : Eff b q) :
    Eff b (fun z : A × ℕ => Nat.rec (motive := fun _ => B) (p z.1) (fun i t => q (z.1,i,t)) z.2) := by
  obtain ⟨t,h,e⟩ := hp
  obtain ⟨s,k,r⟩ := hq
  refine ⟨_,precT h k,?_⟩
  rintro ⟨a,n⟩
  rw [encode_prod_val]
  simp only [Nat.unpaired, Nat.unpair_pair, Encodable.encode_nat]
  induction n with
  | zero => exact e a
  | succ n ih =>
    simp only [ih]
    exact r (a,n,_)

end

/- Specialization to a diagonal computation, including the exact evaluation semantics. -/
noncomputable section

open scoped Classical
variable {u b : Tape} {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]

def literal : ℕ → Expr
  | 0 => .zero
  | n+1 => .comp .succ (literal n)

theorem denote_literal (p : ℕ → ℕ) (n i : ℕ) :
    denote p (literal n) i = Part.some n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (denote p (literal n) i).bind (denote p .succ) = _
    rw [ih]; exact Part.bind_some n (denote p .succ)

theorem literal_prim : Primrec (fun n => codeWord (literal n)) := by
  have t : Primrec (Nat.rec (motive := fun _ => List ℕ) [0] (fun _ l => 6::1::l)) :=
    Primrec.nat_rec₁ _ (Primrec.list_cons.comp (Primrec.const 6)
      (Primrec.list_cons.comp (Primrec.const 1) Primrec.snd))
  apply t.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [literal,codeWord,codeWord]; simp only [ih]; rfl

def specialize (c : Expr) (n : ℕ) := exprIndex (.comp c (literal n))

theorem specialize_prim (c : Expr) : Primrec (specialize c) := by
  unfold specialize exprIndex
  simp only [codeWord]
  exact Primrec.encode.comp (Primrec.list_cons.comp (Primrec.const _)
    (Primrec.list_append.comp (Primrec.const _) literal_prim))

theorem jump_diagonal (u : Tape) (e : ℕ) :
    jump u e = true ↔ ∃ a, Evaluates (tapeNat u) (exprAt e) e a := by
  simp [jump]

theorem jump_dom (c : Expr) (n : ℕ) :
    jump u (specialize c n) = true ↔ (denote (tapeNat u) c n).Dom := by
  rw [jump_diagonal,Part.dom_iff_mem]
  simp only [specialize,exprAt_index,evaluates_denote,denote,denote_literal]
  exact iff_of_eq (congrArg (fun a : Part ℕ => ∃ i, i ∈ a) (Part.bind_some n (denote (tapeNat u) c)))

theorem Eff.changeOracle {p : A → B} (h : Eff u p) (e : Red u b) : Eff b p := by
  obtain ⟨f,hf,h⟩ := h
  exact ⟨f,liftRec hf e,h⟩

theorem Eff.ofEq {f g : A → B} (h : Eff b f) (e : ∀ x, f x = g x) : Eff b g :=
  (funext e : f = g) ▸ h

theorem Eff.binary {f : A → B} {g : A → C} {D : Type} [Primcodable D]
    {p : B → C → D} (hf : Eff b f) (hg : Eff b g) (hp : Primrec₂ p) :
    Eff b (fun x => p (f x) (g x)) := (hf.pair hg).post hp

theorem oracle_eff (b : Tape) : Eff b b := by
  have h : Total b (tapeNat b) := Nat.RecursiveIn.oracle _ rfl
  have t : Primrec (fun n : ℕ => decide (n = 1)) :=
    Primrec.eq.decide.comp Primrec.id (Primrec.const 1)
  apply ((eff_nat.mpr h).post t).ofEq
  intro i
  unfold tapeNat
  cases b i <;> rfl

def Semi (b : Tape) (P : A → Prop) : Prop :=
  ∃ f, Rec b f ∧ ∀ x, (f (encode x)).Dom ↔ P x

def Decides (b : Tape) (P : A → Prop) : Prop :=
  ∃ f : A → Bool, Eff b f ∧ ∀ x, f x = true ↔ P x

theorem Semi.jump {P : A → Prop} (h : Semi u P) : Decides (jump u) P := by
  obtain ⟨f,hf,e⟩ := h
  obtain ⟨c,rfl⟩ := recursiveIn_denoted (tapeNat u) hf
  exact ⟨_,(oracle_eff (Content8112.jump u)).pre ((specialize_prim c).comp Primrec.encode),
    fun x => (jump_dom c _).trans (e x)⟩

theorem Eff.search {p : A × ℕ → Bool} (h : Eff u p) :
    Semi u (fun a => ∃ n, p (a,n) = true) := by
  obtain ⟨f,hf,e⟩ := h.post (Primrec.dom_bool (fun b => if b then 0 else 1 : Bool → ℕ))
  refine ⟨_,Nat.RecursiveIn.rfind hf,fun x => ?_⟩
  erw [Nat.rfind_dom]
  apply exists_congr
  intro n
  have ef : f (Nat.pair (encode x) n) = (if p (x,n) then 0 else 1) := e (x,n)
  simp only [ef,Part.map_eq_map,Part.map_some,Part.mem_some_iff]
  cases p (x,n) <;> simp

theorem le_jump (u : Tape) : Red u (jump u) := by
  have h : Semi u (fun i => u i = true) :=
    by simpa only [exists_const] using ((oracle_eff u).pre
      (Primrec.fst (β:=ℕ) (α:=ℕ))).search
  obtain ⟨p,hp,e⟩ := h.jump
  have ht : Eff (jump u) u := hp.ofEq fun i => Bool.eq_iff_iff.mpr (e i)
  exact eff_nat.mp (ht.post (Primrec.dom_bool Bool.toNat))

end

/- Enumerable -/
noncomputable section

variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C] {u b : Tape}
    {P Q : A → Prop} {f : B → A}

def EnumP (b : Tape) (P : A → Prop) : Prop :=
  ∃ p : A × ℕ → Bool, Eff b p ∧ ∀ x, P x ↔ ∃ n, p (x,n) = true

theorem EnumP.semi (h : EnumP b P) : Semi b P := by
  obtain ⟨_,hp,e⟩ := h
  rw [show P = _ from funext fun x => propext (e x)]
  exact hp.search

theorem EnumP.equiv (h : EnumP b P) (e : ∀ x, P x ↔ Q x) : EnumP b Q :=
  (show P = Q from funext fun x => propext (e x)) ▸ h

theorem EnumP.decide (h : Decides b P) : EnumP b P := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨_,hp.pre (Primrec.fst (β:=ℕ)),fun x => by simp [e x]⟩

theorem EnumP.eq [DecidableEq B] {f g : A → B} (hf : Eff b f) (hg : Eff b g) :
    EnumP b (fun x => f x = g x) :=
  .decide ⟨_,hf.binary hg Primrec.eq.decide,fun _ => decide_eq_true_iff⟩

theorem EnumP.pull (h : EnumP b P) (hf : Eff b f) : EnumP b (fun x => P (f x)) := by
  obtain ⟨p,hp,e⟩ := h
  exact ⟨_,hp.comp ((hf.pre Primrec.fst).pair (effPrim b Primrec.snd)),fun x => e _⟩

theorem EnumP.and (h : EnumP b P) (g : EnumP b Q) : EnumP b (fun x => P x ∧ Q x) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,k⟩ := g
  have p' := hp.pre ((Primrec.fst (α:=A) (β:=ℕ)).pair
    (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))
  have q' := hq.pre ((Primrec.fst (α:=A) (β:=ℕ)).pair
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd)))
  refine ⟨_,p'.binary q' (Primrec.dom_bool₂ (fun a b => a && b)),fun x => ?_⟩
  simp only [e,k,Bool.and_eq_true]
  exact ⟨fun ⟨⟨i,a⟩,⟨j,c⟩⟩ => ⟨Nat.pair i j,by simpa using And.intro a c⟩,
    fun ⟨i,a,c⟩ => ⟨⟨_,a⟩,⟨_,c⟩⟩⟩

theorem EnumP.exists [Inhabited B] {R : A → B → Prop}
    (h : EnumP b (fun z : A × B => R z.1 z.2)) : EnumP b (fun x => ∃ y, R x y) := by
  obtain ⟨p,hp,e⟩ := h
  let F := fun i : ℕ => (decode (α:=B) i).getD default
  have hF : Primrec F := Primrec.option_getD_default.comp Primrec.decode
  have hU := Primrec.unpair.comp (Primrec.snd (α:=A))
  have test := hp.pre ((Primrec.fst.pair (hF.comp (Primrec.fst.comp hU))).pair (Primrec.snd.comp hU))
  refine ⟨_,test,fun x => ⟨?_,?_⟩⟩
  · rintro ⟨y,r⟩
    obtain ⟨n,a⟩ := (e (x,y)).mp r
    exact ⟨Nat.pair (encode y) n,by simpa [F] using a⟩
  · rintro ⟨n,a⟩
    exact ⟨_,(e (x,F n.unpair.1)).mpr ⟨_,a⟩⟩

theorem Eff.every {p : A × ℕ → Bool} (h : Eff b p) {f : A → ℕ} (hf : Eff b f) :
    Decides b (fun x => ∀ i < f x, p (x,i) = true) := by
  have base := effPrim b (Primrec.const (α:=A) true)
  have a := h.pre ((Primrec.fst (α:=A) (β:=ℕ × Bool)).pair (Primrec.fst.comp Primrec.snd))
  have step := a.binary (effPrim b (Primrec.snd.comp Primrec.snd)) (Primrec.dom_bool₂ (fun a b => a && b))
  refine ⟨_,(base.recN step).comp ((effPrim b Primrec.id).pair hf),fun x => ?_⟩
  change Nat.rec (motive := fun _ => Bool) true (fun i t => p (x,i) && t) (f x) = true ↔ ∀ i < f x, p (x,i) = true
  induction f x with
  | zero => simp
  | succ n ih =>
    simp only [Bool.and_eq_true,ih]
    exact ⟨fun h i hi => (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
      (h.2 i) (fun eq => eq.symm ▸ h.1),fun g => ⟨g n (by omega),fun i hi => g i (by omega)⟩⟩

theorem EnumP.all {R : A → ℕ → Prop} {n : A → ℕ} (hn : Eff b n)
    (h : EnumP b (fun z : A × ℕ => R z.1 z.2)) :
    EnumP b (fun x => ∀ i < n x, R x i) := by
  obtain ⟨p,hp,e⟩ := h
  let V := fun (x : A) (l : List ℕ) => ∀ i < n x, p ((x,i),l.getD i 0) = true
  have hV : EnumP b (fun x => ∃ l, V x l) := by
    apply EnumP.exists
    apply EnumP.decide
    apply Eff.every (p := fun z : (A × List ℕ) × ℕ => p ((z.1.1,z.2),z.1.2.getD z.2 0))
      _ (hn.pre Primrec.fst)
    exact hp.pre (((Primrec.fst.comp Primrec.fst).pair Primrec.snd).pair
      ((Primrec.list_getD 0).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  apply hV.equiv
  intro x
  constructor
  · rintro ⟨l,t⟩ i hi
    exact (e (x,i)).mpr ⟨_,t _ hi⟩
  · intro h
    choose f a using fun i : Fin (n x) => (e (x,i.val)).mp (h _ i.isLt)
    refine ⟨List.ofFn f,fun i hi => ?_⟩
    simpa [List.getD,hi] using a ⟨i,hi⟩

end

/- Syntax -/
noncomputable section

variable {A B C : Type} [Primcodable A] [Primcodable B] [Primcodable C]
  {u b : Tape} {P Q : A → Prop} {f : A → B} {g : A → C}

theorem EnumP.or (h : EnumP b P) (g : EnumP b Q) : EnumP b (fun x => P x ∨ Q x) := by
  obtain ⟨p,hp,e⟩ := h
  obtain ⟨q,hq,k⟩ := g
  refine ⟨_,hp.binary hq (Primrec.dom_bool₂ (fun a b => a || b)),fun x => ?_⟩
  simp only [e,k,Bool.or_eq_true,exists_or]

theorem Eff.fst {p : A → B × C} (h : Eff b p) : Eff b (fun x => (p x).1) :=
  h.post Primrec.fst
theorem Eff.snd {p : A → B × C} (h : Eff b p) : Eff b (fun x => (p x).2) :=
  h.post Primrec.snd
theorem Eff.unpair {n : A → ℕ} (h : Eff b n) : Eff b (fun x => Nat.unpair (n x)) :=
  h.post Primrec.unpair
theorem Eff.code {n m : A → ℕ} (h : Eff b n) (k : Eff b m) :
    Eff b (fun x => Nat.pair (n x) (m x)) := h.binary k Primrec₂.natPair
theorem Eff.add {n m : A → ℕ} (h : Eff b n) (k : Eff b m) :
    Eff b (fun x => n x + m x) := h.binary k Primrec.nat_add
theorem Eff.mul {n m : A → ℕ} (h : Eff b n) (k : Eff b m) :
    Eff b (fun x => n x * m x) := h.binary k Primrec.nat_mul
theorem Eff.len {l : A → List B} (h : Eff b l) : Eff b (fun x => (l x).length) :=
  h.post Primrec.list_length
theorem Eff.getD {l : A → List B} {n : A → ℕ} {d : B} (h : Eff b l) (k : Eff b n) :
    Eff b (fun x => (l x).getD (n x) d) := h.binary k (Primrec.list_getD d)
theorem Eff.tape {n : A → ℕ} (h : Eff b n) :
    Eff b (fun x => tapeNat b (n x)) :=
  ((oracle_eff b).comp h).post (Primrec.dom_bool Bool.toNat)
theorem EnumP.lt {n m : A → ℕ} (h : Eff b n) (k : Eff b m) :
    EnumP b (fun x => n x < m x) :=
  .decide ⟨_,h.binary k Primrec.nat_lt.decide,fun _ => decide_eq_true_iff⟩

abbrev Fact := ℕ × ℕ × ℕ

end

/- Finite records of oracle computations use the tag and the indices of the immediate subterms. -/
noncomputable section

variable {u : Tape} {L K : List Fact}
abbrev key (t a b : ℕ) := Nat.pair t (Nat.pair a b)
def index : Expr → ℕ
  | .zero => key 0 0 0
  | .succ => key 1 0 0
  | .left => key 2 0 0
  | .right => key 3 0 0
  | .oracle => key 4 0 0
  | .pair a b => key 5 (index a) (index b)
  | .comp a b => key 6 (index a) (index b)
  | .prim a b => key 7 (index a) (index b)
  | .mu a => key 8 (index a) 0

def Step (u : Tape) (P : Fact → Prop) (d : Fact) : Prop :=
  let c := d.1
  let tag := c.unpair.1
  let a := c.unpair.2.unpair.1
  let b := c.unpair.2.unpair.2
  let i := d.2.1
  let x := i.unpair.1
  let n := i.unpair.2
  let y := d.2.2
  (tag = 0 ∧ y = 0) ∨ (tag = 1 ∧ y = i+1) ∨
  (tag = 2 ∧ y = x) ∨ (tag = 3 ∧ y = n) ∨
  (tag = 4 ∧ y = tapeNat u i) ∨
  (tag = 5 ∧ P (a,i,y.unpair.1) ∧ P (b,i,y.unpair.2)) ∨
  (tag = 6 ∧ ∃ v, P (b,i,v) ∧ P (a,v,y)) ∨
  (tag = 7 ∧ ((n = 0 ∧ P (a,x,y)) ∨
    ∃ j v, n = j+1 ∧ P (c,Nat.pair x j,v) ∧ P (b,Nat.pair x (Nat.pair j v),y))) ∨
  (tag = 8 ∧ P (a,Nat.pair i y,0) ∧
    ∀ j < y, ∃ v, 0 < v ∧ P (a,Nat.pair i j,v))

theorem Step.mono {P Q : Fact → Prop} {d : Fact} (h : Step u P d)
    (e : ∀ d, P d → Q d) : Step u Q d := by
  rcases h with h|h|h|h|h|⟨t,h,k⟩|⟨t,v,h,k⟩|⟨t,h⟩|⟨t,h,k⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · right; right; right; right; right; exact .inl ⟨t,e _ h,e _ k⟩
  · right; right; right; right; right; right; exact .inl ⟨t,v,e _ h,e _ k⟩
  · right; right; right; right; right; right; right; left
    refine ⟨t,?_⟩
    rcases h with ⟨z,x⟩|⟨j,v,p,x,y⟩
    · exact .inl ⟨z,e _ x⟩
    · exact .inr ⟨j,v,p,e _ x,e _ y⟩
  · right; right; right; right; right; right; right; right
    refine ⟨t,e _ h,fun j hj => ?_⟩
    obtain ⟨v,hv,p⟩ := k j hj
    exact ⟨v,hv,e _ p⟩

def Valid (u : Tape) (L : List Fact) : Prop :=
  ∀ i < L.length, Step u (fun d => d ∈ L.take i) (L.getD i default)

def Proven (u : Tape) (d : Fact) : Prop := ∃ L, Valid u L ∧ d ∈ L

theorem Valid.append (h : Valid u L) (g : Valid u K) : Valid u (L ++ K) := by
  intro i hi
  simp only [List.length_append] at hi
  by_cases p : i < L.length
  · simp only [List.getD,List.getElem?_append_left p,List.take_append_of_le_length p.le]
    exact h i p
  · have e : L.length ≤ i := by omega
    rw [List.take_append, List.take_of_length_le e]
    have v : (L ++ K).getD i default = K.getD (i-L.length) default := by
      simp only [List.getD,List.getElem?_append_right e]
    rw [v]
    exact (g _ (by omega : i-L.length < K.length)).mono
      fun _ a => List.mem_append_right _ a

theorem Valid.add {d : Fact} (h : Valid u L) (k : Step u (· ∈ L) d) :
    Proven u d := by
  refine ⟨L ++ [d],?_,by simp⟩
  intro i hi
  simp only [List.length_append,List.length_cons,List.length_nil] at hi
  by_cases p : i < L.length
  · simp only [List.getD,List.getElem?_append_left p,List.take_append_of_le_length p.le]
    exact h i p
  · obtain rfl : i = L.length := by omega
    simpa [List.getD] using k

theorem collect (P : ℕ → List Fact → Prop)
    (mono : ∀ i L K, P i L → L ⊆ K → P i K) (n : ℕ)
    (h : ∀ i < n, ∃ L, Valid u L ∧ P i L) :
    ∃ L, Valid u L ∧ ∀ i < n, P i L := by
  induction n with
  | zero => exact ⟨[],by simp [Valid],by simp⟩
  | succ n ih =>
    obtain ⟨L,hL,a⟩ := ih fun i hi => h _ (by omega : i < n+1)
    obtain ⟨K,hK,p⟩ := h n (by omega)
    refine ⟨_,hL.append hK,fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with l|rfl
    · exact mono i L _ (a i l) (fun _ e => List.mem_append_left _ e)
    · exact mono _ K _ p (fun _ e => List.mem_append_right _ e)

theorem proven_intro {d : Fact} (k : Step u (Proven u) d) : Proven u d := by
  have base : Valid u [] := by simp [Valid]
  have two (x y : Fact) (p : Proven u x) (q : Proven u y)
      (build : ∀ L : List Fact, x ∈ L → y ∈ L → Step u (· ∈ L) d) : Proven u d := by
    obtain ⟨L,hL,l⟩ := p
    obtain ⟨K,hK,r⟩ := q
    exact (hL.append hK).add (build _ (List.mem_append_left _ l) (List.mem_append_right _ r))
  rcases k with h|h|h|h|h|⟨t,h,k⟩|⟨t,v,h,k⟩|⟨t,h⟩|⟨t,h,k⟩
  · exact base.add (.inl h)
  · exact base.add (.inr (.inl h))
  · exact base.add (.inr (.inr (.inl h)))
  · exact base.add (.inr (.inr (.inr (.inl h))))
  · exact base.add (.inr (.inr (.inr (.inr (.inl h)))))
  · refine two _ _ h k (fun L l r => ?_)
    right; right; right; right; right; exact .inl ⟨t,l,r⟩
  · refine two _ _ h k (fun L l r => ?_)
    right; right; right; right; right; right; exact .inl ⟨t,v,l,r⟩
  · rcases h with ⟨z,h⟩|⟨j,v,p,h,k⟩
    · obtain ⟨L,hL,l⟩ := h
      apply hL.add
      right; right; right; right; right; right; right; exact .inl ⟨t,.inl ⟨z,l⟩⟩
    · refine two _ _ h k (fun L l r => ?_)
      right; right; right; right; right; right; right; exact .inl ⟨t,.inr ⟨j,v,p,l,r⟩⟩
  · obtain ⟨K,hK,r⟩ := h
    let P := fun (j : ℕ) (L : List Fact) => ∃ v, 0 < v ∧
      (d.1.unpair.2.unpair.1, Nat.pair d.2.1 j,v) ∈ L
    obtain ⟨L,hL,p⟩ := collect (u:=u) P (by
      rintro _ _ _ ⟨v,hv,e⟩ s; exact ⟨v,hv,s e⟩) d.2.2 (by
        intro j hj; obtain ⟨v,hv,M,hM,e⟩ := k _ hj; exact ⟨M,hM,v,hv,e⟩)
    apply (hK.append hL).add
    right; right; right; right; right; right; right; right
    refine ⟨t,List.mem_append_left _ r,fun j hj => ?_⟩
    obtain ⟨v,hv,e⟩ := p j hj
    exact ⟨v,hv,List.mem_append_right _ e⟩

end

/- Equivalence of the finite records with evaluation, including failure to halt. -/
noncomputable section

variable {u : Tape}

def Accurate (u : Tape) (d : Fact) : Prop :=
  ∀ c, d.1 = index c → Evaluates (tapeNat u) c d.2.1 d.2.2

theorem accurate_step {d : Fact} (h : Step u (Accurate u) d) : Accurate u d := by
  obtain ⟨e,i,y⟩ := d
  intro c he
  change e = index c at he
  subst e
  cases c with
  | zero | succ | left | right | oracle =>
    simp [Step,index,key] at h
    exact (evaluates_denote _ _ _ _).mpr (by simp only [denote,Part.mem_some_iff]; exact h)
  | pair a b =>
    simp [Step,index,key] at h
    exact evaluates_pair_iff.mpr ⟨_,_,h.1 a rfl,h.2 b rfl,Nat.pair_unpair _⟩
  | comp a b =>
    simp [Step,index,key] at h
    obtain ⟨v,h,k⟩ := h
    exact evaluates_comp.mpr ⟨v,h b rfl,k a rfl⟩
  | prim a b =>
    obtain ⟨x,n,rfl⟩ : ∃ x n, i = Nat.pair x n := ⟨_,_,(Nat.pair_unpair i).symm⟩
    simp [Step,index,key] at h
    rcases h with ⟨rfl,g⟩|⟨j,rfl,v,g,k⟩
    · exact evaluates_prim_zero.mpr (g a rfl)
    · exact evaluates_prim_succ.mpr ⟨v,g (.prim a b) rfl,k b rfl⟩
  | mu a =>
    simp [Step,index,key] at h
    refine evaluates_mu.mpr ⟨h.1 a rfl,fun j hj => ?_⟩
    obtain ⟨v,hv,p⟩ := h.2 _ hj
    exact ⟨v,hv,p a rfl⟩

theorem Proven.accurate {d : Fact} (p : Proven u d) : Accurate u d := by
  obtain ⟨L,h,m⟩ := p
  have aux : ∀ i, i < L.length → Accurate u (L.getD i default) := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi
      refine accurate_step ((h i hi).mono ?_)
      intro x hx
      obtain ⟨j,hj,e⟩ := List.mem_iff_getElem.mp hx
      simp only [List.length_take,lt_min_iff] at hj
      rw [List.getElem_take] at e
      simpa [List.getD,hj.2,e] using ih j hj.1 hj.2
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp m
  simpa [List.getD,hi,e] using aux i hi

theorem proven_of_eval (c : Expr) (i y : ℕ) (h : Evaluates (tapeNat u) c i y) :
    Proven u (index c,i,y) := by
  induction c generalizing i y with
  | zero | succ | left | right | oracle =>
    apply proven_intro
    have v := (evaluates_denote _ _ _ _).mp h
    simp only [denote,Part.mem_some_iff] at v
    simpa [Step,index,key] using v
  | pair a b ha hb =>
    obtain ⟨m,n,p,q,rfl⟩ := evaluates_pair_iff.mp h
    apply proven_intro
    simpa [Step,index,key] using And.intro (ha _ _ p) (hb _ _ q)
  | comp a b ha hb =>
    obtain ⟨v,p,q⟩ := evaluates_comp.mp h
    apply proven_intro
    simp [Step,index,key]
    exact ⟨v,hb _ _ p,ha _ _ q⟩
  | prim a b ha hb =>
    obtain ⟨x,n,rfl⟩ : ∃ x n, i = Nat.pair x n := ⟨_,_,(Nat.pair_unpair i).symm⟩
    induction n generalizing y with
    | zero =>
      apply proven_intro
      simp [Step,index,key]
      exact ha _ _ (evaluates_prim_zero.mp h)
    | succ n ih =>
      obtain ⟨v,p,q⟩ := evaluates_prim_succ.mp h
      apply proven_intro
      simp [Step,index,key]
      exact ⟨v,ih _ p,hb _ _ q⟩
  | mu a ha =>
    obtain ⟨p,q⟩ := evaluates_mu.mp h
    apply proven_intro
    simp [Step,index,key]
    refine ⟨ha _ _ p,fun j hj => ?_⟩
    obtain ⟨v,hv,g⟩ := q j hj
    exact ⟨v,hv,ha _ _ g⟩

theorem proven_exact (c : Expr) (i y : ℕ) :
    Proven u (index c,i,y) ↔ Evaluates (tapeNat u) c i y :=
  ⟨fun h => h.accurate c rfl,proven_of_eval _ _ _⟩

end

/- UniformRecords -/
noncomputable section

variable {A B : Type} [Primcodable A] [Primcodable B] {b : Tape}

theorem Eff.take {l : A → List B} {n : A → ℕ} (hn : Eff b n) (hl : Eff b l) :
    Eff b (fun x => (l x).take (n x)) := hn.binary hl Primrec.list_take

theorem EnumP.mem [DecidableEq B] [Inhabited B] {l : A → List B} {x : A → B}
    (hx : Eff b x) (hl : Eff b l) : EnumP b (fun a => x a ∈ l a) := by
  have h : EnumP b (fun a => ∃ i < (l a).length, (l a).getD i default = x a) := by
    apply EnumP.exists
    exact (EnumP.lt (effPrim _ .snd) (hl.len.pre .fst)).and
      (EnumP.eq ((hl.pre .fst).getD (effPrim _ .snd)) (hx.pre .fst))
  apply h.equiv
  intro a
  simp only [List.mem_iff_getElem]
  apply exists_congr; intro i; by_cases p : i < (l a).length <;> simp [p,List.getD]


theorem enum_step (b : Tape) :
    EnumP b (fun z : List Fact × Fact => Step b (· ∈ z.1) z.2) := by
  have H := effPrim b (Primrec.id (α:= List Fact × Fact))
  have L := H.fst
  have c := H.snd.fst
  have tag := c.unpair.fst
  have a := c.unpair.snd.unpair.fst
  have d := c.unpair.snd.unpair.snd
  have i := H.snd.snd.fst
  have x := i.unpair.fst
  have n := i.unpair.snd
  have y := H.snd.snd.snd
  unfold Step
  dsimp only

  exact (EnumP.or (EnumP.and (EnumP.eq (tag) (effPrim _ (Primrec.const 0)))
      (EnumP.eq (y) (effPrim _ (Primrec.const 0))))
      (EnumP.or (EnumP.and (EnumP.eq (tag) (effPrim _ (Primrec.const 1)))
      (EnumP.eq (y) ((i).add (effPrim _ (Primrec.const 1)))))
      (EnumP.or (EnumP.and (EnumP.eq (tag) (effPrim _ (Primrec.const 2)))
      (EnumP.eq (y) (x)))
      (EnumP.or (EnumP.and (EnumP.eq (tag) (effPrim _ (Primrec.const 3)))
      (EnumP.eq (y) (n)))
      (EnumP.or (EnumP.and (EnumP.eq (tag) (effPrim _ (Primrec.const 4)))
      (EnumP.eq (y) (i.tape)))
      (EnumP.or (EnumP.and (EnumP.eq (tag) (effPrim _ (Primrec.const 5)))
      (EnumP.and (EnumP.mem ((a).pair ((i).pair (y.unpair.fst))) (L))
      (EnumP.mem ((d).pair ((i).pair (y.unpair.snd))) (L))))
      (EnumP.or (EnumP.and (EnumP.eq (tag) (effPrim _ (Primrec.const 6)))
      (EnumP.exists (EnumP.and (EnumP.mem (((d).pre Primrec.fst).pair (((i).pre Primrec.fst).pair ((effPrim _ Primrec.snd)))) ((L).pre Primrec.fst))
      (EnumP.mem (((a).pre Primrec.fst).pair (((effPrim _ Primrec.snd)).pair ((y).pre Primrec.fst))) ((L).pre Primrec.fst)))))
      (EnumP.or (EnumP.and (EnumP.eq (tag) (effPrim _ (Primrec.const 7)))
      (EnumP.or (EnumP.and (EnumP.eq (n) (effPrim _ (Primrec.const 0)))
      (EnumP.mem ((a).pair ((x).pair (y))) (L)))
      (EnumP.exists (EnumP.exists (EnumP.and (EnumP.eq (((n).pre Primrec.fst).pre Primrec.fst) (((effPrim _ Primrec.snd).pre Primrec.fst).add (effPrim _ (Primrec.const 1))))
      (EnumP.and (EnumP.mem ((((c).pre Primrec.fst).pre Primrec.fst).pair (((((x).pre Primrec.fst).pre Primrec.fst).code ((effPrim _ Primrec.snd).pre Primrec.fst)).pair ((effPrim _ Primrec.snd)))) (((L).pre Primrec.fst).pre Primrec.fst))
      (EnumP.mem ((((d).pre Primrec.fst).pre Primrec.fst).pair (((((x).pre Primrec.fst).pre Primrec.fst).code (((effPrim _ Primrec.snd).pre Primrec.fst).code ((effPrim _ Primrec.snd)))).pair (((y).pre Primrec.fst).pre Primrec.fst))) (((L).pre Primrec.fst).pre Primrec.fst))))))))
      (EnumP.and (EnumP.eq (tag) (effPrim _ (Primrec.const 8)))
      (EnumP.and (EnumP.mem ((a).pair (((i).code (y)).pair (effPrim _ (Primrec.const 0)))) (L))
      (EnumP.all (y) (EnumP.exists (EnumP.and (EnumP.lt (effPrim _ (Primrec.const 0)) ((effPrim _ Primrec.snd)))
      (EnumP.mem ((((a).pre Primrec.fst).pre Primrec.fst).pair (((((i).pre Primrec.fst).pre Primrec.fst).code ((effPrim _ Primrec.snd).pre Primrec.fst)).pair ((effPrim _ Primrec.snd)))) (((L).pre Primrec.fst).pre Primrec.fst)))))))))))))))

theorem valid_enum (b : Tape) : EnumP b (Valid b) := by
  unfold Valid
  have H := effPrim b (Primrec.id (α:=List Fact × ℕ))
  exact EnumP.all (effPrim b Primrec.list_length)
    ((enum_step b).pull ((H.snd.take H.fst).pair (H.fst.getD (d:=default) H.snd)))

theorem proven_enum (b : Tape) : EnumP b (Proven b) := by
  unfold Proven
  apply EnumP.exists
  exact ((valid_enum b).pull (effPrim _ .snd)).and
    (EnumP.mem (effPrim _ .fst) (effPrim _ .snd))

end

/- Counting equal-length cylinders and approximating an open union from below. -/
noncomputable section

variable {P : Word → Prop} {x : Tape} {w v : Word}

def region (P : Word → Prop) : Set Tape := {x | ∃ w, P w ∧ x ∈ rawCylinder w}
def extendsP (P : Word → Prop) (w : Word) := ∃ n, P (w.take n)
def stage (P : Word → Prop) (m : ℕ) := {x : Tape | extendsP P (tapePrefix x m)}
def cells (l : List Word) := ⋃ w ∈ l.toFinset, rawCylinder w

theorem take_prefix (x : Tape) (m n : ℕ) :
    (tapePrefix x m).take n = tapePrefix x (min n m) := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp only [List.getElem_take,tapePrefix,List.getElem_ofFn]

theorem raw_mass (w : Word) : fairHaar (rawCylinder w) = dy w.length := by
  rw [rawCylinder_eq,dy,← ENNReal.inv_pow,← originalFairPrefix844 w.length (fun i => w[i.val])]
  congr 1
  ext t
  simp

theorem cells_eq (l : List Word) (x : Tape) :
    x ∈ cells l ↔ ∃ w ∈ l, x ∈ rawCylinder w := by simp [cells]

theorem cells_mass {l : List Word} {m : ℕ} (d : l.Nodup)
    (k : ∀ w ∈ l, w.length = m) : fairHaar (cells l) = ↑l.length * dy m := by
  have dis : (l.toFinset : Set Word).PairwiseDisjoint rawCylinder := by
    intro w hw v hv ne
    apply Set.disjoint_left.mpr
    intro x h g
    have e : tapePrefix x w.length = w := h
    have f : tapePrefix x v.length = v := g
    rw [k w (List.mem_toFinset.mp hw)] at e
    rw [k v (List.mem_toFinset.mp hv)] at f
    exact ne (e.symm.trans f)
  unfold cells
  rw [measure_biUnion_finset dis (fun w _ => (rawCylinder_open w).measurableSet)]
  calc
    _ = ∑ _w ∈ l.toFinset, dy m := Finset.sum_congr rfl fun w hw => by
      rw [raw_mass,k w (List.mem_toFinset.mp hw)]
    _ = _ := by rw [Finset.sum_const,List.toFinset_card_of_nodup d,nsmul_eq_mul]

theorem stage_mono (P : Word → Prop) : Monotone (stage P) := by
  intro j k h x hx
  obtain ⟨n,p⟩ := hx
  exact ⟨min n j,by rw [take_prefix,min_eq_left (le_trans (min_le_right n j) h)];
                    rwa [take_prefix] at p⟩

theorem stage_union (P : Word → Prop) : ⋃ m, stage P m = region P := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨m,n,h⟩
    rw [take_prefix] at h
    exact ⟨_,h,by simp [rawCylinder]⟩
  · rintro ⟨v,p,h⟩
    have e : tapePrefix x v.length = v := h
    exact ⟨v.length,v.length,by rw [e,List.take_length]; exact p⟩

theorem stage_list (P : Word → Prop) (m : ℕ) :
    ∃ l : List Word, l.Nodup ∧ (∀ w ∈ l, w.length = m ∧ extendsP P w) ∧
      cells l = stage P m := by
  classical
  let S : Set Word := {w | w.length = m ∧ extendsP P w}
  have fin : S.Finite := by
    apply (Set.finite_range (fun f : Fin m → Bool => List.ofFn f)).subset
    intro w hw
    obtain ⟨rfl,_⟩ := hw
    exact ⟨fun i => w[i.val],List.ofFn_getElem⟩
  refine ⟨fin.toFinset.toList,Finset.nodup_toList _,?_,?_⟩
  · intro w hw
    simpa only [Finset.mem_toList,Set.Finite.mem_toFinset,S,Set.mem_ofPred_eq] using hw
  · ext x
    rw [cells_eq]
    simp only [Finset.mem_toList,Set.Finite.mem_toFinset,S,Set.mem_ofPred_eq]
    constructor
    · rintro ⟨w,⟨rfl,p⟩,h⟩
      change extendsP P (tapePrefix x w.length)
      rwa [show tapePrefix x w.length = w from h]
    · exact fun h => ⟨_,⟨prefix_length x m,h⟩,by simp [rawCylinder]⟩

theorem lower_region (P : Word → Prop) (z : ℝ≥0∞) :
    z < fairHaar (region P) ↔
    ∃ (m : ℕ) (l : List Word), l.Nodup ∧ (∀ w ∈ l, w.length = m ∧ extendsP P w) ∧
      z < ↑l.length * dy m := by
  constructor
  · rw [← stage_union, (stage_mono P).measure_iUnion, lt_iSup_iff]
    rintro ⟨m,h⟩
    obtain ⟨l,d,p,e⟩ := stage_list P m
    refine ⟨m,l,d,p,?_⟩
    rwa [← cells_mass d (fun w hw => (p w hw).1),e]
  · rintro ⟨m,l,d,p,h⟩
    rw [← cells_mass d (fun w hw => (p w hw).1)] at h
    refine h.trans_le (measure_mono ?_)
    intro x hx
    obtain ⟨w,hw,g⟩ := (cells_eq _ _).mp hx
    obtain ⟨n,f⟩ := (p w hw).2
    rw [← show tapePrefix x w.length = w from g,take_prefix] at f
    exact ⟨_,f,by simp [rawCylinder]⟩

end

/- MassOrder -/
noncomputable section

theorem dy_pos (k : ℕ) : 0 < dy k := by exact pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))

theorem dy_inv (k : ℕ) : dy k * (2:ℝ≥0∞)^k = 1 := by
  rw [dy,← ENNReal.inv_pow,ENNReal.inv_mul_cancel] <;> simp

theorem price_lt (a b k m : ℕ) :
    (a : ℝ≥0∞) * dy k < ↑b * dy m ↔ a * 2^m < b * 2^k := by
  have e (a k m : ℕ) :
      (a : ℝ≥0∞) * dy k * (2^k * 2^m) = ↑(a * 2^m : ℕ) := by
    rw [← mul_assoc,mul_assoc _ (dy k),dy_inv,mul_one]
    push_cast
    rfl
  have p : (2:ℝ≥0∞)^k * 2^m ≠ 0 := by positivity
  have q : (2:ℝ≥0∞)^k * 2^m ≠ ⊤ := by finiteness
  rw [← ENNReal.mul_lt_mul_iff_left p q,e,mul_comm ((2:ℝ≥0∞)^k) (2^m),e]
  exact Nat.cast_lt

theorem price_one (k : ℕ) : (↑(2^k : ℕ) : ℝ≥0∞) * dy k = 1 := by
  push_cast
  rw [mul_comm,dy_inv]

theorem names_of_search {z : ℝ≥0∞} (hz : z ≤ 1) (k a : ℕ)
    (lo : a = 0 ∨ (a : ℝ≥0∞) * dy (k+1) < z)
    (hi : ∀ (i : ℕ), i ≤ 2^(k+1) → (i : ℝ≥0∞) * dy (k+1) < z → i ≤ a) :
    Names z k a := by
  constructor
  · rcases lo with rfl|h
    · simp
    · exact h.le
  have lt : a < 2^(k+1) := by
    rcases lo with rfl|h
    · positivity
    by_contra! e
    exact (not_le_of_gt h) (hz.trans ((price_one _).symm.le.trans
      (mul_le_mul_left (Nat.cast_le.mpr e) _)))
  have h : z ≤ (↑(a+1 : ℕ) : ℝ≥0∞) * dy (k+1) :=
    le_of_not_gt fun p => Nat.not_succ_le_self a (hi _ lt p)
  refine h.trans (mul_le_mul_left ?_ _)
  push_cast
  exact add_le_add le_rfl (by norm_num)

end

/- Uniformly enumerate the open sets obtained from all relative programs. -/
noncomputable section

variable {A B : Type} [Primcodable A] [Primcodable B] {u b : Tape}
theorem Eff.encode {f : A → B} (h : Eff b f) : Eff b (fun x => Encodable.encode (f x)) :=
  h.post Primrec.encode
theorem Eff.decode [Inhabited B] {f : A → ℕ} (h : Eff b f) :
    Eff b (fun x => (Encodable.decode (α:=B) (f x)).getD default) :=
  h.post (Primrec.option_getD_default.comp Primrec.decode)

def Opens (b : Tape) (S : ℕ → Set Tape) : Prop :=
  ∃ f, Rec b f ∧ ∀ n, S n = oracleEnumeratedLevel f n

theorem list_code (w : Word) : encode w ≠ Nat.pair 2 0 + 1 := by
  intro h
  cases w with
  | nil => rw [encode_list_nil] at h; omega
  | cons b w =>
    rw [encode_list_cons] at h
    have e := congrArg (fun n : ℕ => n.pred.unpair.1) h
    simp only [Nat.pred_succ,Nat.unpair_pair] at e
    cases b <;> contradiction

theorem open_of_enum {P : ℕ × Word → Prop} (h : EnumP b P) :
    Opens b (fun n => region fun w => P (n,w)) := by
  obtain ⟨p,hp,e⟩ := h
  let w := fun i : ℕ => (decode (α:=Word) i.unpair.2.unpair.1).getD default
  let test := fun i : ℕ => p ((i.unpair.1,w i),i.unpair.2.unpair.2)
  let out := fun i => if test i then encode (w i) else Nat.pair 2 0 + 1
  have a := (effPrim b Primrec.unpair)
  have W : Eff b w := a.snd.unpair.fst.decode
  have T : Eff b test := hp.comp ((a.fst.pair W).pair a.snd.unpair.snd)
  have O : Eff b out := by
    apply ((T.pair W.encode).post
      (Primrec.cond Primrec.fst Primrec.snd (Primrec.const (Nat.pair 2 0 + 1)))).ofEq
    intro i
    unfold out
    cases test i <;> rfl
  refine ⟨fun i => Part.some (out i),eff_nat.mp O,fun n => ?_⟩
  ext x
  change (∃ v, P (n,v) ∧ x ∈ rawCylinder v) ↔ ∃ i v, encode v ∈ Part.some (out (Nat.pair n i)) ∧ _
  simp only [Part.mem_some_iff,out,test,w,Nat.unpair_pair]
  constructor
  · rintro ⟨v,hv,hx⟩
    obtain ⟨i,hi⟩ := (e _).mp hv
    exact ⟨Nat.pair (encode v) i,v,by simp [hi],hx⟩
  · rintro ⟨i,v,eq,hx⟩
    split at eq
    · have q := Encodable.encode_injective eq
      subst v
      exact ⟨_,(e _).mpr ⟨_,by assumption⟩,hx⟩
    · exact (list_code v eq).elim

def Wrote (u : Tape) (p : ℕ × ℕ × Word) :=
  ∃ i, Proven u (p.1,Nat.pair p.2.1 i,encode p.2.2)

theorem wrote_enum (u : Tape) : EnumP u (Wrote u) := by
  unfold Wrote
  apply EnumP.exists
  have h := effPrim u (Primrec.id (α:=(ℕ × ℕ × Word) × ℕ))
  exact (proven_enum u).pull (h.fst.fst.pair ((h.fst.snd.fst.code h.snd).pair h.fst.snd.snd.encode))

def bank (u : Tape) (e n : ℕ) := region fun w => Wrote u (e,n,w)

theorem bank_complete {f : ℕ →. ℕ} (h : Rec u f) :
    ∃ e, ∀ n, bank u e n = oracleEnumeratedLevel f n := by
  obtain ⟨c,hc⟩ := (recursiveIn_compile_exact (tapeNat u)).mp h
  refine ⟨index c,fun n => ?_⟩
  ext x
  simp only [bank,region,Wrote,oracleEnumeratedLevel,mem_ofPred_eq,proven_exact,hc]
  exact ⟨fun ⟨w,⟨i,q⟩,a⟩ => ⟨i,w,q,a⟩,fun ⟨i,w,q,a⟩ => ⟨w,⟨i,q⟩,a⟩⟩

end

/- LowerCut -/
noncomputable section

variable {A B : Type} [Primcodable A] [Primcodable B] {b : Tape}

theorem pow_two_prim : Primrec (fun k : ℕ => 2^k : ℕ → ℕ) := by
  have t : Primrec (Nat.rec (motive:=fun _ => ℕ) 1 (fun _ y => y * 2)) :=
    Primrec.nat_rec₁ _ (Primrec.nat_mul.comp Primrec.snd (Primrec.const _))
  apply t.of_eq
  intro i
  induction i with
  | zero => rfl
  | succ i ih => simp only [ih,pow_succ]

theorem Eff.pow2 {f : A → ℕ} (h : Eff b f) :
    Eff b (fun i => (2:ℕ)^(f i)) := h.post pow_two_prim

theorem EnumP.ne [DecidableEq B] {f g : A → B} (hf : Eff b f) (hg : Eff b g) :
    EnumP b (fun x => f x ≠ g x) := by
  refine .decide ⟨_,(hf.binary hg Primrec.eq.decide).post (Primrec.dom_bool not),?_⟩
  intro i
  simp

theorem EnumP.nodup [DecidableEq B] [Inhabited B] {l : A → List B} (h : Eff b l) :
    EnumP b (fun x => (l x).Nodup) := by
  have e : EnumP b (fun x => ∀ j < (l x).length, ∀ i < j,
      (l x).getD i default ≠ (l x).getD j default) := by
    apply EnumP.all h.len
    apply EnumP.all (effPrim _ .snd)
    have a := (h.pre Primrec.fst).pre (Primrec.fst (β:=ℕ) (α:=A × ℕ))
    exact EnumP.ne (a.getD (effPrim _ .snd)) (a.getD (effPrim _ (Primrec.snd.comp Primrec.fst)))
  refine e.equiv fun x => ?_
  unfold List.Nodup
  rw [List.pairwise_iff_getElem]
  constructor
  · intro p i j hi hj lt
    simpa [List.getD,hi,hj] using p j hj i lt
  · intro p j hj i lt
    have hi := lt.trans hj
    simpa [List.getD,hi,hj] using p i j hi hj lt

theorem EnumP.each [Inhabited B] {l : A → List B} {P : A → B → Prop}
    (h : Eff b l) (q : EnumP b (fun z : A × B => P z.1 z.2)) :
    EnumP b (fun x => ∀ y ∈ l x, P x y) := by
  have e : EnumP b (fun x => ∀ i < (l x).length, P x ((l x).getD i default)) :=
    EnumP.all h.len (q.pull ((effPrim _ .fst).pair ((h.pre .fst).getD (effPrim _ .snd))))
  refine e.equiv fun x => ⟨?_,?_⟩
  · intro f y hy
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hy
    simpa [List.getD,hi] using f _ hi
  · intro f i hi
    apply f
    simp [List.getD,hi]

theorem EnumP.extend {P : A × Word → Prop} (h : EnumP b P) :
    EnumP b (fun z : A × Word => extendsP (fun w => P (z.1,w)) z.2) := by
  unfold extendsP
  apply EnumP.exists
  have a := effPrim b (Primrec.id (α:=(A × Word) × ℕ))
  exact h.pull (a.fst.fst.pair (a.snd.take a.fst.snd))

theorem lower_enum {P : A × Word → Prop} {k a : A → ℕ} (p : EnumP b P)
    (hk : Eff b k) (ha : Eff b a) :
    EnumP b (fun x => ↑(a x) * dy (k x) < fairHaar (region fun w => P (x,w))) := by
  simp only [lower_region,price_lt]
  apply EnumP.exists
  apply EnumP.exists
  have H := effPrim b (Primrec.id (α:=(A × ℕ) × List Word))
  have K := effPrim b (Primrec.id (α:=((A × ℕ) × List Word) × Word))
  have e := p.extend.pull (K.fst.fst.fst.pair K.snd)
  refine (EnumP.nodup H.snd).and (EnumP.and (EnumP.each H.snd ?_) ?_)
  · exact (EnumP.eq K.snd.len K.fst.fst.snd).and e
  · exact EnumP.lt ((ha.comp H.fst.fst).mul H.fst.snd.pow2)
      (H.snd.len.mul (hk.comp H.fst.fst).pow2)

end

/- Search the finite dyadic grid by strict comparison with the open mass using the jump. -/
noncomputable section

variable {A B : Type} [Primcodable A] [Primcodable B] {b u : Tape}

theorem Eff.cond {t : A → Bool} {f g : A → B}
    (h : Eff b t) (hf : Eff b f) (hg : Eff b g) :
    Eff b (fun x => if t x then f x else g x) := by
  apply ((h.pair (hf.pair hg)).post (Primrec.cond Primrec.fst
    (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))).ofEq
  intro x
  cases t x <;> rfl

theorem Eff.greatest {p : A × ℕ → Bool} (hp : Eff b p) {f : A → ℕ} (hf : Eff b f) :
    Eff b (fun x => Nat.findGreatest (fun n => p (x,n) = true) (f x)) := by
  have s := effPrim b (Primrec.id (α:=A × ℕ × ℕ))
  have inc := s.snd.fst.add (effPrim b (Primrec.const 1))
  have k := (hp.comp (s.fst.pair inc)).cond inc s.snd.snd
  apply (((effPrim b (Primrec.const (α:=A) 0)).recN k).comp
    ((effPrim b Primrec.id).pair hf)).ofEq
  intro x
  dsimp only [id]
  induction f x with
  | zero => rfl
  | succ n ih => simp only [ih,Nat.findGreatest]

set_option maxHeartbeats 1000000 in
theorem uniform_region {P : ℕ × Word → Prop} (h : EnumP u P) :
    ∃ f, Total (jump u) f ∧
      ∀ n k, Names (fairHaar (region fun w => P (n,w))) k (f (Nat.pair n k)) := by
  let M := fun n => fairHaar (region fun w => P (n,w))
  have cmp : EnumP u (fun z : ℕ × ℕ => ↑z.2 * dy (z.1.unpair.2 + 1) < M z.1.unpair.1) := by
    have s := effPrim u (Primrec.id (α:=(ℕ × ℕ) × Word))
    have r := effPrim u (Primrec.id (α:=ℕ × ℕ))
    exact lower_enum (P:=fun z : (ℕ × ℕ) × Word => P (z.1.1.unpair.1,z.2)) (k:=fun z => z.1.unpair.2 + 1) (a:=Prod.snd) (h.pull (s.fst.fst.unpair.fst.pair s.snd))
      (r.fst.unpair.snd.add (effPrim u (Primrec.const 1))) r.snd
  obtain ⟨p,hp,e⟩ := cmp.semi.jump
  have size := ((effPrim (jump u) Primrec.unpair).snd.add (effPrim _ (Primrec.const 1))).pow2
  refine ⟨_,eff_nat.mp (hp.greatest size),fun n k => ?_⟩
  simp only [Nat.unpair_pair]
  apply names_of_search (prob_le_one)
  · by_cases a : Nat.findGreatest (fun i => p (Nat.pair n k,i) = true) (2^(k+1)) = 0
    · exact .inl a
    · right
      have hq := (e (Nat.pair n k,_)).mp (Nat.findGreatest_of_ne_zero rfl a)
      simpa [M] using hq
  · intro i hi v
    apply le_of_not_gt
    intro no
    apply Nat.findGreatest_is_greatest no hi
    apply (e _).mpr
    simpa [M] using v

theorem jump_uniform {f : ℕ →. ℕ} (h : Rec u f) : Uniform (jump u) f := by
  obtain ⟨e,q⟩ := bank_complete h
  have p := (wrote_enum u).pull
    ((effPrim u (Primrec.const e)).pair (effPrim u (Primrec.id (α:=ℕ × Word))))
  obtain ⟨a,ha,k⟩ := uniform_region p
  exact ⟨a,ha,fun n j => by rw [← q]; exact k n j⟩

theorem Uniform.lift {f : ℕ →. ℕ} (h : Uniform u f) (e : Red u b) : Uniform b f := by
  obtain ⟨a,ha,h⟩ := h
  exact ⟨a,liftRec ha e,h⟩

theorem Uniform.single {f : ℕ →. ℕ} (h : Uniform b f) (n : ℕ) :
    Named b (fairHaar (oracleEnumeratedLevel f n)) := by
  obtain ⟨a,ha,p⟩ := h
  exact ⟨_,compT ha (primT b (Primrec₂.natPair.comp (Primrec.const n) Primrec.id)),p n⟩

theorem jump_admissible {f : ℕ →. ℕ} (e : Red (jump u) b) (h : Rec u f) (n : ℕ) :
    Admissible b (oracleEnumeratedLevel f n) :=
  ⟨⟨f,n,liftRec h (physicalTapeReducesTo_trans (le_jump u) e),rfl⟩,
   ((jump_uniform h).lift e).single n⟩

theorem SR.relative {r : Tape} (h : SR b r) (e : Red (jump u) b) :
    MartinLofRelative u r :=
  fun f hf bound => h f ⟨⟨liftRec hf (physicalTapeReducesTo_trans (le_jump u) e),bound⟩,
    (jump_uniform hf).lift e⟩

end

/- FiniteCap -/
noncomputable section

variable {A : Type} [Primcodable A] {u b : Tape}
def Avoid (L : List Word) (w : Word) : Prop :=
  ∀ v ∈ L, v.length < w.length + 1 ∧ w.take v.length ≠ v

theorem avoid_out {L w} (h : Avoid L w) : rawCylinder w ⊆ (cells L)ᶜ := by
  intro x hx hx'
  obtain ⟨v,hv,g⟩ := (cells_eq _ _).mp hx'
  have a := h v hv
  apply a.2
  rw [← show tapePrefix x w.length = w from hx,take_prefix,min_eq_left (Nat.le_of_lt_succ a.1)]
  exact g

theorem complement_list (L : List Word) :
    ∃ (m : ℕ) (S : List Word), S.Nodup ∧ (∀ w ∈ S, w.length = m ∧ Avoid L w) ∧
      cells S = (cells L)ᶜ := by
  classical
  let m := L.toFinset.sup List.length
  let F : Set Word := {w | w.length = m ∧ Avoid L w}
  have fin : F.Finite := by
    apply (Set.finite_range (fun f : Fin m → Bool => List.ofFn f)).subset
    intro w h
    refine ⟨fun i => w[i.val]'(by rw [h.1];exact i.isLt),?_⟩
    apply List.ext_getElem
    · simp [h.1]
    · intro i hi hj
      simp only [List.getElem_ofFn]
  have mem (w) : w ∈ fin.toFinset.toList ↔ w.length = m ∧ Avoid L w := by
    simp [F]
  refine ⟨m,fin.toFinset.toList,Finset.nodup_toList _,fun _ e => (mem _).mp e,?_⟩
  ext x
  rw [cells_eq]
  constructor
  · rintro ⟨w,e,p⟩
    exact avoid_out ((mem _).mp e).2 p
  intro hx
  refine ⟨tapePrefix x m,(mem _).mpr ⟨prefix_length _ _,?_⟩,by simp [rawCylinder]⟩
  intro v hv
  have s : v.length ≤ m := Finset.le_sup (f:=List.length) (List.mem_toFinset.mpr hv)
  rw [prefix_length,take_prefix,min_eq_left s]
  exact ⟨Nat.lt_succ_of_le s,fun e => hx ((cells_eq _ _).mpr ⟨v,hv,e⟩)⟩

theorem cells_meas (L : List Word) : MeasurableSet (cells L) :=
  Finset.measurableSet_biUnion _ fun w _ => (rawCylinder_open w).measurableSet

theorem price_ge (k m a : ℕ) : 1 ≤ dy k + ↑a * dy m ↔
    (2^k * 2^m : ℕ) < 2^m + a * 2^k + 1 := by
  rw [Nat.lt_succ_iff]
  have p : (2:ℝ≥0∞)^k * 2^m ≠ 0 := by positivity
  have q : (2:ℝ≥0∞)^k * 2^m ≠ ⊤ := by finiteness
  have eq : (a:ℝ≥0∞) * dy m * (2^k * 2^m) = ↑a * 2^k := by
    rw [mul_comm ((2:ℝ≥0∞)^k),← mul_assoc,mul_assoc (a:ℝ≥0∞),dy_inv,mul_one]
  rw [← ENNReal.mul_le_mul_iff_left p q,one_mul,add_mul,eq,← mul_assoc,dy_inv,one_mul]
  exact_mod_cast Iff.rfl

theorem finite_cap (L : List Word) (k : ℕ) :
    fairHaar (cells L) ≤ dy k ↔
    ∃ (m : ℕ) (S : List Word), S.Nodup ∧ (∀ w ∈ S, w.length = m ∧ Avoid L w) ∧
      2^k * 2^m < 2^m + S.length * 2^k + 1 := by
  have eq := prob_add_prob_compl (μ:=fairHaar) (cells_meas L)
  rw [← ENNReal.add_le_add_iff_right (measure_ne_top fairHaar (cells L)ᶜ),eq]
  constructor
  · intro h
    obtain ⟨m,S,d,f,e⟩ := complement_list L
    refine ⟨m,S,d,f,(price_ge _ _ _).mp ?_⟩
    rwa [← cells_mass d (fun w hw => (f w hw).1),e]
  · rintro ⟨m,S,d,f,h⟩
    have le : cells S ⊆ (cells L)ᶜ := by
      intro x hx
      obtain ⟨w,hw,a⟩ := (cells_eq _ _).mp hx
      exact avoid_out (f _ hw).2 a
    have ge := (price_ge _ _ _).mpr h
    rw [← cells_mass d (fun w hw => (f w hw).1)] at ge
    exact ge.trans (add_le_add le_rfl (measure_mono le))

theorem enum_avoid {L : A → List Word} {w : A → Word} (l : Eff b L) (e : Eff b w) :
    EnumP b (fun x => Avoid (L x) (w x)) := by
  unfold Avoid
  apply EnumP.each l
  have f := e.pre (Primrec.fst (β:=Word))
  have g := effPrim b (Primrec.snd (α:=A) (β:=Word))
  exact (EnumP.lt g.len (f.len.add (effPrim b (Primrec.const 1)))).and
    (EnumP.ne (g.len.take f) g)

theorem enum_finite_cap {L : A → List Word} {k : A → ℕ} (l : Eff b L) (e : Eff b k) :
    EnumP b (fun x => fairHaar (cells (L x)) ≤ dy (k x)) := by
  simp only [finite_cap]
  apply EnumP.exists
  apply EnumP.exists
  have t := effPrim b (Primrec.id (α:=(A × ℕ) × List Word))
  have w := effPrim b (Primrec.id (α:=((A × ℕ) × List Word) × Word))
  have i := (e.comp t.fst.fst).pow2
  have j := t.fst.snd.pow2
  refine (EnumP.nodup t.snd).and (EnumP.and (EnumP.each t.snd ?_) ?_)
  · exact (EnumP.eq w.snd.len w.fst.fst.snd).and (enum_avoid (l.comp w.fst.fst.fst) w.snd)
  · exact EnumP.lt (i.mul j) ((j.add (t.snd.len.mul i)).add (effPrim b (Primrec.const 1)))

end

/- Truncation admits finite stages within the cap and preserves a whole level within the cap. -/
noncomputable section

variable {A : Type} [Primcodable A] {u : Tape}

def Approx (u : Tape) (S : A → Set Tape) (L : A × ℕ → List Word) : Prop :=
  Eff u L ∧ ∀ a, Monotone (fun i => cells (L (a,i))) ∧ (⋃ i, cells (L (a,i))) = S a

theorem approximants {P : A × Word → Prop} (h : EnumP u P) :
    ∃ L, Approx u (fun a => region fun w => P (a,w)) L := by
  obtain ⟨p,hp,e⟩ := h
  let w := fun i : ℕ => (decode (α:=Word) (Nat.unpair i).1).getD default
  let cond := fun (a : A) (i : ℕ) => p ((a,w i),(Nat.unpair i).2)
  let L := fun z : A × ℕ => Nat.rec (motive:=fun _ => List Word) []
    (fun i l => if cond z.1 i then w i :: l else l) z.2
  have t := effPrim u (Primrec.id (α:=A × ℕ × List Word))
  have W : Eff u (fun z : A × ℕ × List Word => w z.2.1) := t.snd.fst.unpair.fst.decode
  have c := hp.comp ((t.fst.pair W).pair t.snd.fst.unpair.snd)
  have step := c.cond (W.binary t.snd.snd Primrec.list_cons) t.snd.snd
  refine ⟨L,(effPrim u (Primrec.const [])).recN step,fun a => ?_⟩
  have mem (n : ℕ) (y : Word) : y ∈ L (a,n) ↔ ∃ i < n, cond a i = true ∧ w i = y := by
    induction n with
    | zero => simp [L]
    | succ n ih =>
      change y ∈ (if cond a n then w n :: L (a,n) else L (a,n)) ↔ _
      rw [Nat.exists_lt_succ_right]
      cases cond a n <;> simp only [Bool.false_eq_true, ite_false, ite_true, List.mem_cons, ih, false_and, true_and, or_false]
      exact or_comm.trans (or_congr Iff.rfl eq_comm)
  constructor
  · intro i j hij x hx
    obtain ⟨y,hy,k⟩ := (cells_eq _ _).mp hx
    obtain ⟨r,hr,q⟩ := (mem i y).mp hy
    exact (cells_eq _ _).mpr ⟨y,(mem j y).mpr ⟨r,lt_of_lt_of_le hr hij,q⟩,k⟩
  · ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      obtain ⟨v,hv,g⟩ := (cells_eq _ _).mp hi
      obtain ⟨j,_,q,rfl⟩ := (mem i v).mp hv
      exact ⟨_,(e _).mpr ⟨_,q⟩,g⟩
    · rintro ⟨v,hv,g⟩
      obtain ⟨j,q⟩ := (e _).mp hv
      let i := Nat.pair (encode v) j
      exact ⟨i+1,(cells_eq _ _).mpr ⟨v,(mem _ _).mpr
        ⟨i,Nat.lt_succ_self _,by simp [i,cond,w,q]⟩,g⟩⟩

def Slice (k : ℕ) (L : ℕ → List Word) : Set Tape :=
  {x | ∃ i, fairHaar (cells (L i)) ≤ dy k ∧ x ∈ cells (L i)}

theorem slice_mass (k : ℕ) {L : ℕ → List Word} (h : Monotone (fun i => cells (L i))) :
    fairHaar (Slice k L) ≤ dy k := by
  let I := {i : ℕ // fairHaar (cells (L i)) ≤ dy k}
  have e : Slice k L = ⋃ i : I, cells (L i.val) := by
    ext x
    rw [mem_iUnion]
    exact ⟨fun ⟨i,p,q⟩ => ⟨⟨i,p⟩,q⟩,fun ⟨i,q⟩ => ⟨i.val,i.property,q⟩⟩
  have dir : Directed (· ⊆ ·) (fun i : I => cells (L i.val)) := by
    intro i j
    rcases le_total i.val j.val with p|p
    · exact ⟨j,h p,Subset.rfl⟩
    · exact ⟨i,Subset.rfl,h p⟩
  rw [e,dir.measure_iUnion]
  exact iSup_le fun i => i.property

theorem slice_full (k : ℕ) {L : ℕ → List Word}
    (h : fairHaar (⋃ i, cells (L i)) ≤ dy k) :
    Slice k L = ⋃ i, cells (L i) := by
  ext x
  rw [mem_iUnion]
  exact ⟨fun ⟨i,_,v⟩ => ⟨i,v⟩,fun ⟨i,v⟩ =>
    ⟨i,(measure_mono (subset_iUnion _ i)).trans h,v⟩⟩

theorem slice_enum {L : A × ℕ → List Word} {k : A → ℕ} (h : Eff u L) (hk : Eff u k) :
    ∃ P : A × Word → Prop, EnumP u P ∧
      ∀ a, Slice (k a) (fun i => L (a,i)) = region fun w => P (a,w) := by
  let P := fun z : A × Word => ∃ i, fairHaar (cells (L (z.1,i))) ≤ dy (k z.1) ∧ z.2 ∈ L (z.1,i)
  refine ⟨P,?_,?_⟩
  · unfold P
    apply EnumP.exists
    have s := effPrim u (Primrec.id (α:=(A × Word) × ℕ))
    have v := h.comp (s.fst.fst.pair s.snd)
    exact (enum_finite_cap v (hk.comp s.fst.fst)).and (EnumP.mem s.fst.snd v)
  · intro a
    ext x
    simp only [Slice,cells_eq,region,P,mem_ofPred_eq]
    exact ⟨fun ⟨i,h',w,p,g⟩ => ⟨w,⟨i,h',p⟩,g⟩,
      fun ⟨w,⟨i,h',p⟩,g⟩ => ⟨i,h',w,p,g⟩⟩

end

/- The sum of the caps over the program indices equals the required test budget. -/
noncomputable section

variable {b u x r : Tape}

theorem dy_sum (n : ℕ) : ∑' e : ℕ, dy (n+e+2) = fairTestBudget n := by
  have eq : (fun e : ℕ => dy (n+e+2)) = fun e => dy (n+1) * (2:ℝ≥0∞)⁻¹ * (2:ℝ≥0∞)⁻¹ ^ e := by
    funext i
    unfold dy
    rw [show n+i+2 = (n+1)+1+i by omega,pow_add,pow_succ]
  rw [eq,ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two,mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num),mul_one]
  rfl

theorem universal_test (u : Tape) :
    ∃ f, MLTest u f ∧ Uniform (jump u) f ∧
    ∀ r, ¬ MartinLofRelative u r ↔ ∀ n, r ∈ oracleEnumeratedLevel f n := by
  let T := fun z : ℕ × ℕ => bank u z.2 (z.1+z.2+1)
  have H := effPrim u (Primrec.id (α:=(ℕ × ℕ) × Word))
  have I := effPrim u (Primrec.id (α:=ℕ × ℕ))
  have E := (wrote_enum u).pull (H.fst.snd.pair
    (((H.fst.fst.add H.fst.snd).add (effPrim _ (Primrec.const 1))).pair H.snd))
  obtain ⟨L,hL⟩ : ∃ L, Approx u T L := approximants E
  let W := fun (n e : ℕ) => Slice (n+e+2) (fun i => L ((n,e),i))
  obtain ⟨P,hP,eq⟩ := slice_enum hL.1 ((I.fst.add I.snd).add (effPrim _ (Primrec.const 2)))
  have a := effPrim u (Primrec.id (α:=(ℕ × Word) × ℕ))
  have p : EnumP u (fun z : ℕ × Word => ∃ e, P ((z.1,e),z.2)) :=
    EnumP.exists (hP.pull ((a.fst.fst.pair a.snd).pair a.fst.snd))
  obtain ⟨f,hf,q⟩ := open_of_enum p
  have lev (n : ℕ) : oracleEnumeratedLevel f n = ⋃ e, W n e := by
    rw [← q]
    ext x
    rw [mem_iUnion]
    constructor
    · rintro ⟨w,⟨e,g⟩,h⟩
      refine ⟨e,?_⟩
      unfold W
      erw [eq (n,e)]
      exact ⟨w,g,h⟩
    · rintro ⟨e,k⟩
      unfold W at k
      erw [eq (n,e)] at k
      obtain ⟨w,g,h⟩ := k
      exact ⟨w,⟨e,g⟩,h⟩
  have bounds (n : ℕ) : fairHaar (oracleEnumeratedLevel f n) ≤ fairTestBudget n := by
    rw [lev,← dy_sum]
    exact (measure_iUnion_le _).trans
      (ENNReal.tsum_le_tsum fun e => slice_mass _ (hL.2 (n,e)).1)
  refine ⟨f,⟨hf,bounds⟩,jump_uniform hf,fun r => ⟨?_,?_⟩⟩
  · intro nr
    unfold MartinLofRelative at nr
    push Not at nr
    obtain ⟨g,hg,b,c⟩ := nr
    obtain ⟨e,he⟩ := bank_complete hg
    intro n
    have k := (hL.2 (n,e)).2.trans (he _)
    have le : fairHaar (⋃ i, cells (L ((n,e),i))) ≤ dy (n+e+2) := by
      rw [k]
      exact b _
    rw [lev]
    apply mem_iUnion.mpr
    refine ⟨e,?_⟩
    unfold W
    rw [slice_full _ le,k]
    exact c _
  · intro all h
    obtain ⟨n,no⟩ := h f hf bounds
    exact no (all n)

theorem small_budget {ε : ℝ≥0∞} (h : 0 < ε) : ∃ n, fairTestBudget n < ε := by
  have t := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (ENNReal.inv_lt_one.mpr (show (1:ℝ≥0∞) < 2 by norm_num))
  obtain ⟨n,h'⟩ := (t.eventually (gt_mem_nhds h)).exists
  refine ⟨n,lt_of_le_of_lt ?_ h'⟩
  rw [fairTestBudget,pow_succ]
  exact (mul_le_mul_right (ENNReal.inv_lt_one.mpr (by norm_num : (1:ℝ≥0∞) < 2)).le _).trans_eq
    (mul_one _)

theorem content_zero_of_omission {D : Set Tape} (e : Red (jump u) b)
    (no : ∀ y ∈ D, ¬ MartinLofRelative u y) : s_b b D = 0 := by
  obtain ⟨f,hf,_,h⟩ := universal_test u
  by_contra nz
  obtain ⟨n,lt⟩ := small_budget (pos_iff_ne_zero.mpr nz)
  have sub : D ⊆ oracleEnumeratedLevel f n := fun y hy => (h y).mp (no y hy) n
  have le : s_b b D ≤ fairHaar (oracleEnumeratedLevel f n) :=
    sInf_le ⟨_,sub,jump_admissible e hf.1 n,rfl⟩
  exact (not_lt_of_ge (le.trans (hf.2 _))) lt

end

/- Uniform numerical names for finite powers of a named probability. -/
noncomputable section

variable {A : Type} [Primcodable A] {b : Tape}

theorem Eff.pow {f g : A → ℕ} (h : Eff b f) (k : Eff b g) :
    Eff b (fun x => f x ^ g x) := by
  apply ((h.code k).post (Primrec.nat_iff.mpr Nat.Primrec.pow)).ofEq
  intro x
  simp [Nat.unpaired]

theorem dy_two (k : ℕ) : 2 * dy (k+1) = dy k := by
  rw [dy,dy,pow_succ,mul_comm _ ((2:ℝ≥0∞)⁻¹ ^ k * _),mul_assoc,
    ENNReal.inv_mul_cancel (by norm_num) (by norm_num),mul_one]

theorem dy_add (k m : ℕ) : dy (k+m) = dy k * dy m := pow_add _ _ _
theorem dy_mul (k m : ℕ) : dy (k*m) = dy k ^ m := pow_mul _ _ _

theorem power_error {x y δ : ℝ≥0∞} (h : x ≤ 1) (g : y ≤ 1) (p : x ≤ y + δ)
    (n : ℕ) : x^n ≤ y^n + ↑n * δ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ,Nat.cast_succ,add_mul (↑n : ℝ≥0∞),one_mul]
    calc
      _ ≤ (y^n + ↑n*δ)*x := mul_le_mul_left ih _
      _ = y^n*x + (↑n*δ)*x := add_mul _ _ _
      _ ≤ y^n*(y+δ) + (↑n*δ)*1 :=
        add_le_add (mul_le_mul_right p _) (mul_le_mul_right h _)
      _ ≤ y^n*y + (↑n*δ + δ) := by
        rw [mul_add,mul_one,add_assoc,add_comm (y^n*δ)]
        exact add_le_add le_rfl (add_le_add le_rfl
          ((mul_le_mul_left (pow_le_one₀ (by exact bot_le) g) _).trans_eq (one_mul _)))

theorem power_interval {x : ℝ≥0∞} (h : x ≤ 1) (k n a : ℕ)
    (p : Names x (k+1+n) a) :
    let y := (↑(a^n : ℕ) : ℝ≥0∞) * dy ((k+1+n+1)*n)
    y ≤ x^n ∧ x^n ≤ y + dy (k+1) := by
  dsimp only
  rw [Nat.cast_pow,dy_mul,← mul_pow]
  have gap := p.2
  rw [add_mul,dy_two] at gap
  refine ⟨pow_le_pow_left₀ bot_le p.1 n,(power_error h (p.1.trans h) gap n).trans ?_⟩
  apply add_le_add le_rfl
  rw [dy_add,mul_comm (dy (k+1)),← mul_assoc]
  have j : (↑n : ℝ≥0∞) * dy n ≤ 1 := by
    apply le_trans _ (price_one n).le
    exact mul_le_mul_left (Nat.cast_le.mpr (Nat.lt_two_pow_self (n:=n)).le) _
  exact (mul_le_mul_left j _).trans_eq (one_mul _)

def powerNumerator (a : ℕ → ℕ) (n k : ℕ) :=
  let i := k+1+n+1
  Nat.findGreatest (fun j => j*2^(i*n) < a (i-1)^n * 2^(k+1)) (2^(k+1))

theorem power_name {x : ℝ≥0∞} (h : x ≤ 1) {a : ℕ → ℕ}
    (p : ∀ k, Names x k (a k)) (n k : ℕ) :
    Names (x^n) k (powerNumerator a n k) := by
  let v := a (k+1+n)
  let m := (k+1+n+1)*n
  let d := powerNumerator a n k
  let P := fun j : ℕ => j * 2^m < v^n * 2^(k+1)
  have e : Nat.findGreatest P (2^(k+1)) = d := rfl
  obtain ⟨le,err⟩ := power_interval h k n v (p _)
  have cmp (j : ℕ) : P j ↔ ↑j * dy (k+1) < (↑(v^n : ℕ):ℝ≥0∞) * dy m :=
    (price_lt _ _ _ _).symm
  constructor
  · by_cases z : d = 0
    · change (↑d:ℝ≥0∞) * _ ≤ _
      simp [z]
    exact ((cmp _).mp (Nat.findGreatest_of_ne_zero e z)).le.trans le
  have bound : (↑(v^n : ℕ) : ℝ≥0∞) * dy m ≤ ↑(d+1 : ℕ) * dy (k+1) := by
    by_cases t : d+1 ≤ 2^(k+1)
    · exact le_of_not_gt fun g =>
        Nat.findGreatest_is_greatest (show Nat.findGreatest P (2^(k+1)) < d+1 by rw [e]; omega)
          t ((cmp _).mpr g)
    exact le.trans ((pow_le_one₀ bot_le h).trans
      ((price_one _).symm.le.trans (mul_le_mul_left (Nat.cast_le.mpr (le_of_not_ge t)) _)))
  apply err.trans
  refine (add_le_add bound le_rfl).trans_eq ?_
  rw [Nat.cast_succ,add_mul,one_mul,add_assoc,add_mul,← two_mul]

theorem named_powers {x : ℝ≥0∞} (h : x ≤ 1) (p : Named b x)
    {N : ℕ → ℕ} (n : Eff b N) :
    ∃ a, Total b a ∧ ∀ j k, Names (x^(N j)) k (a (Nat.pair j k)) := by
  obtain ⟨a,t,e⟩ := p
  have H := effPrim b (Primrec.id (α:=ℕ × ℕ))
  have k := H.fst.unpair.snd.add (effPrim b (Primrec.const 1))
  have m := n.comp H.fst.unpair.fst
  have q := k.add m
  have L := H.snd.mul (((q.add (effPrim b (Primrec.const 1))).mul m).pow2)
  have R := (((eff_nat.mpr t).comp q).pow m).mul k.pow2
  have pred := L.binary R Primrec.nat_lt.decide
  have B := ((effPrim b Primrec.unpair).snd.add (effPrim b (Primrec.const 1))).pow2
  let F := fun i : ℕ => powerNumerator a (N i.unpair.1) i.unpair.2
  have ok : Eff b F := by
    apply (pred.greatest B).ofEq
    intro i
    simp only [F,powerNumerator,id,Nat.add_sub_cancel,decide_eq_true_eq]
  exact ⟨F,eff_nat.mp ok,fun j k => by simpa [F] using power_name h e (N j) k⟩

end

/- A first-entry prefix includes the time taken to enumerate its witnessing word. -/
noncomputable section

variable {A : Type} [Primcodable A] {b : Tape} {R : A → ℕ → Prop}
  {f : A → ℕ} {P Q : A → Prop} {w v : Word} {x : Tape}

theorem Decides.neg (p : Decides b P) : Decides b (fun a => ¬ P a) := by
  obtain ⟨t,h,e⟩ := p
  exact ⟨_,h.post (Primrec.dom_bool not),fun a => by simp [← e]⟩

theorem Decides.all (hf : Eff b f) (p : Decides b (fun z : A × ℕ => R z.1 z.2)) :
    Decides b (fun a => ∀ i < f a, R a i) := by
  obtain ⟨t,h,e⟩ := p
  simpa only [e] using h.every hf

theorem Decides.any (hf : Eff b f) (p : Decides b (fun z : A × ℕ => R z.1 z.2)) :
    Decides b (fun a => ∃ i < f a, R a i) := by
  have h := (Decides.all (R:=fun a i => ¬ R a i) hf p.neg).neg
  simpa only [not_forall,Classical.not_not,exists_prop] using h

def Reached (p : Word × ℕ → Bool) (w : Word) : Prop :=
  ∃ i < w.length+1, ∃ j < w.length+1, p (w.take i,j) = true

def First (p : Word × ℕ → Bool) (w : Word) : Prop :=
  Reached p w ∧ ∀ j < w.length, ¬ Reached p (w.take j)

def Separated (P : Word → Prop) := ∀ x, ∀ w v, P w → P v →
  x ∈ rawCylinder w → x ∈ rawCylinder v → w = v

theorem first_enum {p : Word × ℕ → Bool} (h : Eff b p) : EnumP b (First p) := by
  have t := effPrim b (Primrec.id (α:=Word))
  have a := effPrim b (Primrec.id (α:=Word × ℕ))
  have c := effPrim b (Primrec.id (α:=(Word × ℕ) × ℕ))
  have e : Decides b (Reached p) := by
    unfold Reached
    apply Decides.any (t.len.add (effPrim _ (Primrec.const 1)))
    apply Decides.any (a.fst.len.add (effPrim _ (Primrec.const 1)))
    exact ⟨_,h.comp ((c.fst.snd.take c.fst.fst).pair c.snd),fun _ => Iff.rfl⟩
  unfold First
  refine (EnumP.decide e).and (EnumP.all t.len ?_)
  exact (EnumP.decide e.neg).pull (a.snd.take a.fst)

theorem common_prefix (hx : x ∈ rawCylinder w) (hy : x ∈ rawCylinder v)
    (h : w.length ≤ v.length) : v.take w.length = w := by
  rw [← show tapePrefix x v.length = v from hy,take_prefix,min_eq_left h]
  exact hx

theorem first_disjoint (p : Word × ℕ → Bool) : Separated (First p) := by
  intro x w v a b hw hv
  rcases lt_trichotomy w.length v.length with lt|eq|gt
  · exact (b.2 _ lt (by rw [common_prefix hw hv lt.le]; exact a.1)).elim
  · exact (show tapePrefix x w.length = w from hw).symm.trans (by rw [eq]; exact hv)
  · exact (a.2 _ gt (by rw [common_prefix hv hw gt.le]; exact b.1)).elim

theorem first_region {P : Word → Prop} (h : EnumP b P) :
    ∃ Q, EnumP b Q ∧ Separated Q ∧ region Q = region P := by
  obtain ⟨p,hp,e⟩ := h
  refine ⟨First p,first_enum hp,first_disjoint p,?_⟩
  ext x
  constructor
  · rintro ⟨w,⟨⟨i,_,j,_,g⟩,_⟩,hx⟩
    have eq : tapePrefix x w.length = w := hx
    rw [← eq,take_prefix] at g
    exact ⟨_,(e _).mpr ⟨_,g⟩,by simp [rawCylinder]⟩
  · rintro ⟨w,hw,hx⟩
    obtain ⟨j,g⟩ := (e _).mp hw
    have he : ∃ n, Reached p (tapePrefix x n) := by
      refine ⟨max w.length j,w.length,by simp,j,by simp,?_⟩
      rwa [take_prefix,min_eq_left (le_max_left _ _),show tapePrefix x w.length = w from hx]
    classical
    refine ⟨tapePrefix x (Nat.find he),⟨Nat.find_spec he,?_⟩,by simp [rawCylinder]⟩
    intro i hi
    rw [prefix_length] at hi
    rw [take_prefix,min_eq_left hi.le]
    exact Nat.find_min he hi

theorem raw_basis {U : Set Tape} (h : Admissible b U) :
    ∃ P, EnumP b P ∧ Separated P ∧ region P = U := by
  obtain ⟨⟨f,n,hf,rfl⟩,_⟩ := h
  obtain ⟨e,hg⟩ := bank_complete hf
  rw [← hg n]
  exact first_region ((wrote_enum b).pull ((effPrim _ (Primrec.const e)).pair
    ((effPrim _ (Primrec.const n)).pair (effPrim _ Primrec.id))))

end

/- A finite tail preserves the degree. Concatenating prefix codes gives repeated trials. -/
noncomputable section

variable {x : Tape} {w v : Word} {P : Word → Prop}

def tail (x : Tape) (k : ℕ) : Tape := fun i => x (k+i)

theorem prefix_bit (x : Tape) {i n : ℕ} (h : i < n) :
    (tapePrefix x n).getD i false = x i := by
  simp [List.getD,tapePrefix,h]

theorem tail_degree (x : Tape) (k : ℕ) : actualTapeDegreeSame (tail x k) x := by
  constructor
  · exact eff_nat.mp (((effPrim x (Primrec.const k)).add (effPrim _ Primrec.id)).tape)
  have i := effPrim (tail x k) (Primrec.id (α:=ℕ))
  have K := effPrim (tail x k) (Primrec.const (α:=ℕ) k)
  have e : Eff (tail x k) x := by
    apply ((i.binary K Primrec.nat_lt.decide).cond
      ((effPrim _ (Primrec.const (tapePrefix x k))).getD (d:=false) i)
      ((oracle_eff _).comp (i.binary K Primrec.nat_sub))).ofEq
    intro n
    simp only [id,decide_eq_true_eq]
    split
    · exact prefix_bit x ‹_›
    · simp [tail,Nat.add_sub_of_le (show k ≤ n by omega)]
  exact eff_nat.mp (e.post (Primrec.dom_bool Bool.toNat))

theorem prefix_add (x : Tape) (m n : ℕ) :
    tapePrefix x (m+n) = tapePrefix x m ++ tapePrefix (tail x m) n := by
  induction n with
  | zero => simp [tapePrefix]
  | succ n ih =>
    rw [← Nat.add_assoc,prefix_succ,ih,prefix_succ (tail x m),List.append_assoc]
    rfl

theorem append_cyl : x ∈ rawCylinder (w++v) ↔
    x ∈ rawCylinder w ∧ tail x w.length ∈ rawCylinder v := by
  change tapePrefix x (w++v).length = _ ↔ tapePrefix x w.length = _ ∧
    tapePrefix (tail x w.length) v.length = _
  rw [List.length_append,prefix_add]
  constructor
  · intro h
    have e := List.append_inj_left h (prefix_length x w.length)
    rw [e] at h
    exact ⟨e,List.append_cancel_left h⟩
  · rintro ⟨h,g⟩
    rw [h,g]

def Pieces (P : Word → Prop) (n : ℕ) (w : Word) :=
  ∃ L : List Word, L.length = n ∧ (∀ a ∈ L, P a) ∧ L.flatten = w

theorem pieces_zero (P : Word → Prop) (w : Word) : Pieces P 0 w ↔ [] = w := by
  simp [Pieces]

theorem pieces_succ (P : Word → Prop) (n : ℕ) (w : Word) :
    Pieces P (n+1) w ↔ ∃ v t, P v ∧ Pieces P n t ∧ v++t = w := by
  constructor
  · rintro ⟨_|⟨v,L⟩,e,p,rfl⟩
    · simp at e
    exact ⟨v,L.flatten,p v (by simp),⟨L,by simpa using e,
      fun a ha => p a (by simp [ha]),rfl⟩,rfl⟩
  · rintro ⟨v,_,pv,⟨L,e,p,rfl⟩,rfl⟩
    exact ⟨v::L,by simp [e],by simpa using And.intro pv p,rfl⟩

theorem pieces_enum {b : Tape} (h : EnumP b P) {N : ℕ → ℕ} (e : Eff b N) :
    EnumP b (fun z : ℕ × Word => Pieces P (N z.1) z.2) := by
  unfold Pieces
  apply EnumP.exists
  have t := effPrim b (Primrec.id (α:=(ℕ × Word) × List Word))
  refine (EnumP.eq t.snd.len (e.comp t.fst.fst)).and (EnumP.and (EnumP.each t.snd ?_)
    (EnumP.eq (t.snd.post Primrec.list_flatten) t.fst.snd))
  exact h.pull (effPrim _ Primrec.snd)

theorem pieces_sep (h : Separated P) (n : ℕ) : Separated (Pieces P n) := by
  induction n with
  | zero =>
    intro x v w p q _ _
    exact ((pieces_zero _ _).mp p).symm.trans ((pieces_zero _ _).mp q)
  | succ n ih =>
    intro x v w p q a b
    obtain ⟨s,t,ps,pt,rfl⟩ := (pieces_succ _ _ _).mp p
    obtain ⟨u,z,pu,pz,rfl⟩ := (pieces_succ _ _ _).mp q
    rw [append_cyl] at a b
    obtain rfl := h x _ _ ps pu a.1 b.1
    rw [ih _ _ _ pt pz a.2 b.2]

end

/- A tape whose every tail stays in the open set passes every repeated trial. -/
noncomputable section

variable {P : Word → Prop} {x b r : Tape}

theorem mass_sep (h : Separated P) :
    fairHaar (region P) = ∑' v : {v // P v}, dy v.val.length := by
  let A := fun w : {w // P w} => rawCylinder w.val
  have eq : region P = ⋃ w, A w := by
    ext x
    simp [region,A]
  have dis : Pairwise (onFun Disjoint A) := by
    intro v w ne
    exact Set.disjoint_left.mpr fun x a c => ne (Subtype.ext (h x _ _ v.2 w.2 a c))
  rw [eq,measure_iUnion dis (fun w => (rawCylinder_open w.val).measurableSet)]
  simp only [A,raw_mass]

theorem mass_pieces (h : Separated P) (n : ℕ) :
    fairHaar (region (Pieces P n)) = fairHaar (region P)^n := by
  induction n with
  | zero =>
    have e : region (Pieces P 0) = univ := by
      ext x
      simp [region,pieces_zero,rawCylinder,tapePrefix]
    rw [e,measure_univ,pow_zero]
  | succ n ih =>
    let A := fun z : {w // P w} × {v // Pieces P n v} => rawCylinder (z.1.val ++ z.2.val)
    have eq : region (Pieces P (n+1)) = ⋃ z, A z := by
      ext x
      rw [mem_iUnion]
      constructor
      · rintro ⟨w,hw,hx⟩
        obtain ⟨v,t,a,c,rfl⟩ := (pieces_succ _ _ _).mp hw
        exact ⟨(⟨_,a⟩,⟨_,c⟩),hx⟩
      · rintro ⟨⟨v,t⟩,hx⟩
        exact ⟨_,(pieces_succ _ _ _).mpr ⟨_,_,v.2,t.2,rfl⟩,hx⟩
    have dis : Pairwise (onFun Disjoint A) := by
      rintro ⟨⟨v,p⟩,⟨s,q⟩⟩ ⟨⟨t,e⟩,⟨u,f⟩⟩ ne
      apply Set.disjoint_left.mpr
      intro x a c
      obtain ⟨av,as'⟩ := append_cyl.mp a
      obtain ⟨at',au⟩ := append_cyl.mp c
      obtain rfl := h x v t p e av at'
      obtain rfl := pieces_sep h n _ s u q f as' au
      exact ne rfl
    rw [eq,measure_iUnion dis (fun z => (rawCylinder_open _).measurableSet),pow_succ',← ih,
      mass_sep h,mass_sep (pieces_sep h n)]
    simp only [A,raw_mass,List.length_append,dy_add]
    rw [ENNReal.tsum_prod (f:=fun (w : {w // P w}) (v : {v // Pieces P n v}) => dy w.val.length * dy v.val.length)]
    simp_rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_right]

theorem pieces_of_tails (g : ∀ k, tail x k ∈ region P) (n : ℕ) :
    x ∈ region (Pieces P n) := by
  induction n generalizing x with
  | zero => exact ⟨[],(pieces_zero _ _).mpr rfl,by simp [rawCylinder,tapePrefix]⟩
  | succ n ih =>
    have f : x ∈ region P := by rw [← show tail x 0 = x by funext i; simp [tail]]; exact g 0
    obtain ⟨v,p,hv⟩ := f
    have t (k : ℕ) : tail (tail x v.length) k ∈ region P := by
      rw [show tail (tail x v.length) k = tail x (v.length+k) by funext i; simp [tail,Nat.add_assoc]]; exact g _
    obtain ⟨w,q,hw⟩ := ih t
    exact ⟨v++w,(pieces_succ _ _ _).mpr ⟨_,_,p,q,rfl⟩,append_cyl.mpr ⟨hv,hw⟩⟩

theorem escape {U : Set Tape} (h : Admissible b U) (p : fairHaar U < 1)
    (s : SR b r) : ∃ k, tail r k ∉ U := by
  obtain ⟨P,e,d,rfl⟩ := raw_basis h
  obtain ⟨m,a⟩ := ((ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one p).eventually
    (gt_mem_nhds (show (0:ℝ≥0∞) < 2⁻¹ by simp))).exists
  have t := (effPrim b (Primrec.const m)).mul
    ((effPrim _ (Primrec.id (α:=ℕ))).add (effPrim _ (Primrec.const 1)))
  obtain ⟨f,hf,g⟩ := open_of_enum (pieces_enum e t)
  have k (n : ℕ) : fairHaar (oracleEnumeratedLevel f n) = fairHaar (region P)^(m*(n+1)) :=
    by rw [← g]; exact mass_pieces d (m*(n+1))
  have le (n : ℕ) : fairHaar (oracleEnumeratedLevel f n) ≤ fairTestBudget n := by
    rw [k,pow_mul]
    exact pow_le_pow_left₀ bot_le (show fairHaar (region P)^m ≤ (2:ℝ≥0∞)⁻¹ from a.le) (n+1)
  obtain ⟨A,ha,pr⟩ := named_powers p.le h.2 t
  obtain ⟨n,no⟩ := s f ⟨⟨hf,le⟩,A,ha,fun i j => by rw [k]; exact pr i j⟩
  by_contra! all
  rw [← g] at no
  exact no (pieces_of_tails all (m*(n+1)))

theorem admissible_univ (b : Tape) : Admissible b univ := by
  have e := EnumP.eq (effPrim b (Primrec.snd (α:=ℕ) (β:=Word)))
    (effPrim _ (Primrec.const []))
  obtain ⟨f,hf,g⟩ := open_of_enum e
  constructor
  · refine ⟨f,0,hf,?_⟩
    rw [← g]
    ext x
    simp [region,rawCylinder,tapePrefix]
  rw [measure_univ]
  refine ⟨_,eff_nat.mp (((effPrim b (Primrec.id (α:=ℕ))).add
    (effPrim _ (Primrec.const 1))).pow2),fun k => ?_⟩
  exact ⟨(price_one _).le,(price_one _).symm.le.trans (mul_le_mul_left le_self_add _)⟩

theorem positive (hr : r ∈ degree x) (s : SR b r) : s_b b (degree x) = 1 := by
  apply le_antisymm
  · exact sInf_le ⟨univ,subset_univ _,admissible_univ b,measure_univ.symm⟩
  apply le_sInf
  rintro _ ⟨U,sub,p,rfl⟩
  apply le_of_not_gt
  intro a
  obtain ⟨k,no⟩ := escape p a s
  exact no (sub (actualTapeDegreeSame_equivalence.trans (tail_degree r k) hr))

end

/- Certify each computation using a finite initial segment of its oracle. -/
noncomputable section

variable {u b : Tape} {d : Fact} {v w : Word}

def pad (v : Word) : Tape := fun n => v.getD n false

def Check (w : Word) (d : Fact) :=
  ∃ L : List Fact, Valid (pad w) L ∧ d ∈ L ∧
    ∀ j < L.length, (L.getD j default).2.1 < w.length

theorem check_enum (b : Tape) : EnumP b (fun z : Word × Fact => Check z.1 z.2) := by
  let A := Word × List Fact × Fact
  have T := effPrim b (Primrec.id (α:=A))
  have e : EnumP b (fun z : A => Step (pad z.1) (· ∈ z.2.1) z.2.2) := by
    have tag := T.snd.snd.fst.unpair.fst
    have ok := (EnumP.ne tag (effPrim _ (Primrec.const 4))).and ((enum_step b).pull T.snd)
    have val := ((T.fst.getD (d:=false) T.snd.snd.snd.fst).post (Primrec.dom_bool Bool.toNat))
    have extra := (EnumP.eq tag (effPrim _ (Primrec.const 4))).and (EnumP.eq T.snd.snd.snd.snd val)
    apply (ok.or extra).equiv
    intro z
    by_cases k : z.2.2.1.unpair.1 = 4 <;> simp [Step,k,tapeNat,pad]
  unfold Check
  apply EnumP.exists
  have F := effPrim b (Primrec.id (α:=(Word × Fact) × List Fact))
  have S := effPrim b (Primrec.id (α:=((Word × Fact) × List Fact) × ℕ))
  have y := S.fst.snd.getD (d:=default) S.snd
  refine EnumP.and (EnumP.all F.snd.len ?_) ((EnumP.mem F.fst.snd F.snd).and
    (EnumP.all F.snd.len (EnumP.lt y.snd.fst S.fst.fst.fst.len)))
  exact e.pull (S.fst.fst.fst.pair ((S.snd.take S.fst.snd).pair y))

theorem pad_bit (hx : u ∈ rawCylinder w) {i : ℕ} (h : i < w.length) :
    pad w i = u i := by
  have a := prefix_bit u h
  rwa [show tapePrefix u w.length = w from hx] at a

theorem check_sound (h : Check w d) (g : u ∈ rawCylinder w) : Proven u d := by
  obtain ⟨L,hL,e,k⟩ := h
  refine ⟨L,fun i hi => ?_,e⟩
  have a := hL _ hi
  unfold Step tapeNat at a ⊢
  dsimp only at a ⊢
  rwa [pad_bit g (k _ hi)] at a

theorem check_complete (h : Proven u d) :
    ∀ᶠ n in atTop, Check (tapePrefix u n) d := by
  obtain ⟨L,hL,e⟩ := h
  have f : ∀ᶠ n : ℕ in atTop, ∀ j < L.length, (L.getD j default).2.1 < n := by
    exact (eventually_all_finite (Set.finite_Iio L.length)).mpr
      (fun j _ => eventually_gt_atTop _)
  filter_upwards [f] with n hn
  refine ⟨L,fun i hi => ?_,e,by simpa using hn⟩
  have a := hL _ hi
  unfold Step tapeNat at a ⊢
  dsimp only [pad] at a ⊢
  rwa [prefix_bit u (hn _ hi)]

end

/- OutputRun -/
noncomputable section

variable {u b x r : Tape} {c : Expr} {w v : Word}

theorem pad_mem (w : Word) : pad w ∈ rawCylinder w := by
  change tapePrefix (pad w) w.length = w
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [tapePrefix,pad,List.getD]

theorem cyl_of_bit (h : ∀ i < w.length, x i = pad w i) : x ∈ rawCylinder w := by
  change tapePrefix x w.length = w
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [tapePrefix,h i hi',pad,List.getD,hi']

def Input (c : Expr) (w : Word) : Set Tape :=
  {x | ∀ i < w.length, Evaluates (tapeNat x) c i (pad w i).toNat}

def Sim (c : Expr) (z : Word × Word) :=
  ∀ i < z.1.length, Check z.2 (index c,i,(pad z.1 i).toNat)

theorem sim_enum (b : Tape) (c : Expr) : EnumP b (Sim c) := by
  have t := effPrim b (Primrec.id (α:=(Word × Word) × ℕ))
  have i := ((t.fst.fst.getD (d:=false) t.snd).post (Primrec.dom_bool Bool.toNat))
  unfold Sim
  exact EnumP.all ((effPrim b (Primrec.fst (α:=Word) (β:=Word))).len)
    ((check_enum b).pull (t.fst.snd.pair ((effPrim _ (Primrec.const _)).pair (t.snd.pair i))))

theorem input_region (c : Expr) (w : Word) :
    region (fun v => Sim c (w,v)) = Input c w := by
  ext u
  constructor
  · rintro ⟨t,p,h⟩ i hi
    exact (proven_exact _ _ _).mp (check_sound (p i hi) h)
  · intro h
    have e : ∀ᶠ n in atTop, Sim c (w,tapePrefix u n) :=
      (eventually_all_finite (Set.finite_Iio w.length)).mpr
        fun i hi => check_complete ((proven_exact _ _ _).mpr (h i hi))
    obtain ⟨n,g⟩ := e.exists
    exact ⟨_,g,by simp [rawCylinder]⟩

theorem input_meas (c : Expr) (w : Word) : MeasurableSet (Input c w) := by
  rw [← input_region]
  have a (P : Word → Prop) : region P = ⋃ v : {v // P v}, rawCylinder v.val := by
    ext x; simp [region]
  rw [a]
  exact MeasurableSet.iUnion fun v => (rawCylinder_open _).measurableSet

theorem input_hit (h : MatchesTape c x r) (hr : r ∈ rawCylinder v) : x ∈ Input c v := by
  intro i hi
  rw [pad_bit hr hi]
  exact h _

theorem input_overlap (a : x ∈ Input c v) (h : x ∈ Input c w) (l : v.length ≤ w.length) :
    pad w ∈ rawCylinder v := by
  apply cyl_of_bit
  intro i hi
  have e := evaluates_unique (h i (hi.trans_le l)) (a i hi)
  cases h₁ : pad w i <;> cases h₂ : pad v i <;> simp [h₁,h₂] at e ⊢

theorem input_sep {P : Word → Prop} (p : Separated P) (c : Expr) :
    Pairwise (onFun Disjoint (fun v : {v // P v} => Input c v.val)) := by
  intro v w ne
  apply Set.disjoint_left.mpr
  intro x a h
  apply ne
  apply Subtype.ext
  rcases le_total v.val.length w.val.length with l|l
  · exact p _ _ _ v.2 w.2 (input_overlap a h l) (pad_mem _)
  exact p _ _ _ v.2 w.2 (pad_mem _) (input_overlap h a l)

def short (P : Word → Prop) (w : Word) := P w ∧ ∀ i < w.length, ¬ P (w.take i)

theorem short_sep (P : Word → Prop) : Separated (short P) := by
  intro x v w a h hv hw
  rcases lt_trichotomy v.length w.length with l|e|l
  · exact (h.2 _ l (by rw [common_prefix hv hw l.le]; exact a.1)).elim
  · exact (show tapePrefix x v.length = v from hv).symm.trans (by rw [e]; exact hw)
  exact (a.2 _ l (by rw [common_prefix hw hv l.le]; exact h.1)).elim

theorem short_region (P : Word → Prop) : region (short P) = region P := by
  classical
  ext x
  constructor
  · rintro ⟨w,h,q⟩
    exact ⟨w,h.1,q⟩
  · rintro ⟨w,p,h⟩
    have e : ∃ i, P (tapePrefix x i) :=
      ⟨w.length,by rwa [show tapePrefix x w.length = w from h]⟩
    refine ⟨tapePrefix x (Nat.find e),⟨Nat.find_spec e,?_⟩,by simp [rawCylinder]⟩
    intro i hi
    rw [prefix_length] at hi
    rw [take_prefix,min_eq_left hi.le]
    exact Nat.find_min e hi

end

/- An ordinary random output avoids excessive preimage mass at all its prefixes for some cap. -/
noncomputable section

variable {c : Expr} {r : Tape}

theorem dy_anti : Antitone dy := by
  intro m n h
  exact pow_le_pow_of_le_one (by exact bot_le) (ENNReal.inv_lt_one.mpr (by norm_num : (1:ℝ≥0∞)<2)).le h

def Bad (c : Expr) (k : ℕ) (w : Word) :=
  dy (w.length-k) < fairHaar (Input c w)

theorem bad_enum (c : Expr) : EnumP emptyTape (fun z : ℕ × Word => Bad c (z.1+1) z.2) := by
  have H := effPrim emptyTape (Primrec.id (α:=(ℕ × Word) × Word))
  have I := effPrim emptyTape (Primrec.id (α:=ℕ × Word))
  have E := lower_enum (P:=fun z : (ℕ × Word) × Word => Sim c (z.1.2,z.2))
    ((sim_enum emptyTape c).pull (H.fst.snd.pair H.snd))
    (I.snd.len.binary (I.fst.add (effPrim _ (Primrec.const 1))) Primrec.nat_sub)
    (effPrim _ (Primrec.const 1))
  simpa only [Bad,id,input_region,Nat.cast_one,one_mul] using E

theorem bad_small (c : Expr) (k : ℕ) :
    fairHaar (region (Bad c k)) ≤ dy k := by
  let P := short (Bad c k)
  have p : Separated P := short_sep _
  rw [← short_region,mass_sep p]
  have h : (∑' v : {v // P v}, fairHaar (Input c v.val)) ≤ 1 := by
    rw [← measure_iUnion (input_sep p c) (fun w => input_meas _ _)]
    exact prob_le_one
  refine le_trans ?_ ((mul_le_mul_right h (dy k)).trans_eq (mul_one _))
  rw [← ENNReal.tsum_mul_left]
  apply ENNReal.tsum_le_tsum
  intro v
  have a : dy (v.val.length-k) < fairHaar (Input c v.val) := v.property.1
  have l : k ≤ v.val.length := by
    by_contra! t
    rw [Nat.sub_eq_zero_of_le t.le,dy,pow_zero] at a
    exact (not_lt_of_ge prob_le_one) a
  exact (show dy v.val.length = dy k * dy (v.val.length-k) by
    rw [← dy_add,Nat.add_sub_of_le l]).le.trans (mul_le_mul_right a.le _)

theorem density_cap (h : MLR r) (c : Expr) : ∃ k, ∀ w, r ∈ rawCylinder w →
    fairHaar (Input c w) ≤ dy (w.length-k) := by
  obtain ⟨f,hf,g⟩ := open_of_enum (bad_enum c)
  obtain ⟨n,no⟩ := h f hf (fun n => by rw [← g]; exact bad_small c (n+1))
  rw [← g] at no
  exact ⟨n+1,fun w hw => le_of_not_gt fun t => no ⟨w,t,hw⟩⟩

theorem capped_input (c : Expr) (k : ℕ) (u : Tape) :
    ∃ P : Word × Word → Prop, EnumP u P ∧
      ∀ w, fairHaar (region fun v => P (w,v)) ≤ dy (w.length-k) ∧
        (fairHaar (Input c w) ≤ dy (w.length-k) →
          region (fun v => P (w,v)) = Input c w) := by
  obtain ⟨L,hL⟩ := approximants (sim_enum u c)
  have E := (effPrim u (Primrec.list_length (α:=Bool))).binary (effPrim _ (Primrec.const k))
    Primrec.nat_sub
  obtain ⟨P,p,g⟩ := slice_enum hL.1 E
  refine ⟨P,p,fun w => ?_⟩
  rw [← g]
  have eq := (hL.2 w).2.trans (input_region c w)
  refine ⟨slice_mass _ (hL.2 w).1,fun a => ?_⟩
  exact (slice_full _ (eq.symm ▸ a)).trans eq

end

/- Miller and Yu, Theorem 4.3. Pull back a disjoint test basis through the capped preimages. -/
noncomputable section

variable {b u r x : Tape} {f : ℕ →. ℕ}

theorem uniform_first {P : ℕ × Word → Prop} (h : EnumP b P) :
    ∃ Q : ℕ × Word → Prop, EnumP b Q ∧ ∀ n, Separated (fun w => Q (n,w)) ∧
      region (fun w => Q (n,w)) = region (fun w => P (n,w)) := by
  obtain ⟨p,hp,E⟩ := h
  let F := fun n (z : Word × ℕ) => p ((n,z.1),z.2)
  let Q := fun z : ℕ × Word => First (F z.1) z.2
  refine ⟨Q,?_,fun n => ⟨first_disjoint (F n),?_⟩⟩
  · have t := effPrim b (Primrec.id (α:=ℕ × Word))
    have a := effPrim b (Primrec.id (α:=(ℕ × Word) × ℕ))
    have c := effPrim b (Primrec.id (α:=((ℕ × Word) × ℕ) × ℕ))
    have e : Decides b (fun z : ℕ × Word => Reached (F z.1) z.2) := by
      unfold Reached
      apply Decides.any (t.snd.len.add (effPrim _ (Primrec.const 1)))
      apply Decides.any (a.fst.snd.len.add (effPrim _ (Primrec.const 1)))
      exact ⟨_,hp.comp ((c.fst.fst.fst.pair (c.fst.snd.take c.fst.fst.snd)).pair c.snd),
         fun _ => Iff.rfl⟩
    unfold Q First
    refine (EnumP.decide e).and (EnumP.all t.snd.len ?_)
    exact (EnumP.decide e.neg).pull (a.fst.fst.pair (a.snd.take a.fst.snd))
  change region (First (F n)) = _
  have e (v : Word) : P (n,v) ↔ ∃ j, F n (v,j) = true := E _
  ext x
  constructor
  · rintro ⟨w,⟨⟨i,_,j,_,g⟩,_⟩,hx⟩
    have eq : tapePrefix x w.length = w := hx
    rw [← eq,take_prefix] at g
    exact ⟨_,(e _).mpr ⟨_,g⟩,by simp [rawCylinder]⟩
  · rintro ⟨w,hw,hx⟩
    obtain ⟨j,g⟩ := (e _).mp hw
    have he : ∃ m, Reached (F n) (tapePrefix x m) := by
      refine ⟨max w.length j,w.length,by simp,j,by simp,?_⟩
      rwa [take_prefix,min_eq_left (le_max_left _ _),show tapePrefix x w.length = w from hx]
    classical
    refine ⟨tapePrefix x (Nat.find he),⟨Nat.find_spec he,?_⟩,by simp [rawCylinder]⟩
    intro i hi
    rw [prefix_length] at hi
    rw [take_prefix,min_eq_left hi.le]
    exact Nat.find_min he hi

theorem level_enum (h : Rec u f) : ∃ P : ℕ × Word → Prop, EnumP u P ∧
    ∀ n, region (fun w => P (n,w)) = oracleEnumeratedLevel f n := by
  obtain ⟨e,hg⟩ := bank_complete h
  exact ⟨_,(wrote_enum u).pull ((effPrim _ (Primrec.const e)).pair (effPrim _ Primrec.id)),hg⟩

theorem trim_pull {Q : Word → Prop} {P : Word → Set Tape}
    {k n : ℕ} (h : Separated Q) (m : fairHaar (region Q) ≤ fairTestBudget (n+k))
    (p : ∀ w, fairHaar (P w) ≤ dy (w.length-k)) :
    fairHaar (⋃ w : {w // Q w}, P w.val) ≤ fairTestBudget n := by
  have g (i : ℕ) : dy (i-k) ≤ dy i * (2:ℝ≥0∞)^k := by
    calc
      _ = dy (i-k) * (dy k * (2:ℝ≥0∞)^k) := by rw [dy_inv,mul_one]
      _ ≤ _ := by
        rw [← mul_assoc,← dy_add]
        exact mul_le_mul_left (dy_anti (by omega)) _
  rw [mass_sep h] at m
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum
    (fun w : {w // Q w} => (p w.val).trans (g _))).trans ?_)
  rw [ENNReal.tsum_mul_right]
  refine (mul_le_mul_left m _).trans_eq ?_
  change dy (n+k+1) * (2:ℝ≥0∞)^k = dy (n+1)
  rw [show n+k+1 = n+1+k by omega,dy_add,mul_assoc,dy_inv,mul_one]

theorem miller_yu (random : MartinLofRelative u x) (red : Red r x) (ord : MLR r) :
    MartinLofRelative u r := by
  obtain ⟨c,hc⟩ := (compilesTape_iff_actual_recursiveIn _ _).mpr red
  obtain ⟨k,cap⟩ := density_cap ord c
  obtain ⟨P,p,h⟩ := capped_input c k u
  intro f hf b
  obtain ⟨R,a,e⟩ := level_enum hf
  obtain ⟨Q,q,t⟩ := uniform_first a
  have z := effPrim u (Primrec.id (α:=(ℕ × Word) × Word))
  have j : EnumP u (fun y : ℕ × Word => ∃ w, Q (y.1+k,w) ∧ P (w,y.2)) :=
    EnumP.exists ((q.pull ((z.fst.fst.add (effPrim _ (Primrec.const k))).pair z.snd)).and
      (p.pull (z.snd.pair z.fst.snd)))
  obtain ⟨g,hg,v⟩ := open_of_enum j
  let U := fun w => region fun l => P (w,l)
  have lev (n : ℕ) : oracleEnumeratedLevel g n = ⋃ w : {w // Q (n+k,w)}, U w.val := by
    rw [← v]
    ext y
    rw [mem_iUnion]
    exact ⟨fun ⟨l,⟨w,A,B⟩,d⟩ => ⟨⟨w,A⟩,l,B,d⟩,
      fun ⟨w,l,B,d⟩ => ⟨l,⟨_,w.2,B⟩,d⟩⟩
  have bound (n : ℕ) : fairHaar (oracleEnumeratedLevel g n) ≤ fairTestBudget n := by
    rw [lev]
    exact trim_pull (k:=k) (P:=U) (t (n+k)).1 (by rw [(t _).2,e]; exact b _)
      (fun w => (h w).1)
  obtain ⟨n,no⟩ := random g hg bound
  rw [lev] at no
  refine ⟨n+k,?_⟩
  rw [← e,← (t _).2]
  rintro ⟨w,hw,hr⟩
  apply no
  apply mem_iUnion.mpr
  refine ⟨⟨w,hw⟩,?_⟩
  change x ∈ region fun l => P (w,l)
  rw [(h w).2 (cap w hr)]
  exact input_hit hc hr

end

/- Effective search for witnesses and effective choice when existence is decidable. -/
noncomputable section

variable {A B : Type} [Primcodable A] [Primcodable B] {u b : Tape}

theorem Eff.findTrue {p : ℕ × ℕ → Bool} (h : Eff u p) (all : ∀ i, ∃ n, p (i,n) = true) :
    ∃ f : ℕ → ℕ, Eff u f ∧ ∀ i, p (i,f i) = true := by
  obtain ⟨g,hg,e⟩ := h.post (Primrec.dom_bool (fun b => if b then 0 else 1 : Bool → ℕ))
  let F := fun i => Nat.rfind fun j => Part.map (fun n : ℕ => decide (n=0)) (Part.some (g (Nat.pair i j)))
  have q : Rec u F := Nat.RecursiveIn.rfind hg
  have eq (i j : ℕ) : g (Nat.pair i j) = (if p (i,j) then 0 else 1) := e (i,j)
  have d (i) : (F i).Dom := by
    obtain ⟨n,r⟩ := all i
    exact Nat.rfind_dom.mpr ⟨n,by simp [eq,r],fun {_} _ => trivial⟩
  let f := fun i => (F i).get (d i)
  have a : F = (fun i => Part.some (f i)) := funext fun i => Part.eq_some_iff.mpr ⟨d i,rfl⟩
  refine ⟨f,eff_nat.mpr (by rw [a] at q; exact q),fun i => ?_⟩
  have r := Nat.rfind_spec (show f i ∈ F i from ⟨d i,rfl⟩)
  simp only [eq,Part.map_some,Part.mem_some_iff] at r
  cases t : p (i,f i) <;> simp [t] at r ⊢

theorem EnumP.select [Inhabited A] [Inhabited B] {R : A → B → Prop}
    (h : EnumP b (fun z : A × B => R z.1 z.2)) (all : ∀ a, ∃ y, R a y) :
    ∃ f, Eff b f ∧ ∀ a, R a (f a) := by
  obtain ⟨p,hp,e⟩ := h
  let D := fun i => (decode (α:=A) i).getD default
  let G := fun i => (decode (α:=B) i).getD default
  let P := fun z : ℕ × ℕ => p ((D z.1,G z.2.unpair.1),z.2.unpair.2)
  have E := effPrim b (Primrec.id (α:=ℕ × ℕ))
  have hP : Eff b P := hp.comp ((E.fst.decode.pair E.snd.unpair.fst.decode).pair E.snd.unpair.snd)
  have t (i : ℕ) : ∃ n, P (i,n) = true := by
    obtain ⟨y,r⟩ := all (D i)
    obtain ⟨j,g⟩ := (e (D i,y)).mp r
    exact ⟨Nat.pair (encode y) j,by simpa [P,G] using g⟩
  obtain ⟨f,hf,k⟩ := hP.findTrue t
  refine ⟨fun a => G (Nat.unpair (f (encode a))).1,(hf.pre Primrec.encode).unpair.fst.decode,
    fun a => (e (a,G (Nat.unpair (f (encode a))).1)).mpr ⟨(f (encode a)).unpair.2,?_⟩⟩
  simpa [P,D] using k (encode a)

theorem EnumP.lift {P : A → Prop} (h : EnumP u P) (e : Red u b) : EnumP b P := by
  obtain ⟨p,hp,t⟩ := h
  exact ⟨_,hp.changeOracle e,t⟩

theorem EnumP.pick [Inhabited A] [Inhabited B] {R : A → B → Prop}
    (h : EnumP emptyTape (fun z : A × B => R z.1 z.2))
    (e : Red (jump emptyTape) b) :
    ∃ f : A → B, Eff b f ∧ ∃ p : A → Bool, Eff b p ∧
      ∀ a, (p a = true ↔ ∃ v, R a v) ∧ (p a = true → R a (f a)) := by
  obtain ⟨p,hp,k⟩ := (EnumP.exists (R:=R) h).semi.jump
  have q := hp.changeOracle e
  have y := h.lift (physicalTapeReducesTo_trans (le_jump _) e)
  have d := EnumP.eq (q.pre (Primrec.fst (β:=B))) (effPrim _ (Primrec.const false))
  obtain ⟨f,hf,l⟩ := EnumP.select (R:=fun a v => p a = false ∨ R a v) (d.or y)
    (fun a => by
      cases t : p a with
      | false => exact ⟨default,.inl rfl⟩
      | true => obtain ⟨v,hv⟩ := (k _).mp t; exact ⟨v,.inr hv⟩)
  exact ⟨f,hf,p,q,fun a => ⟨k a,fun t => (l a).resolve_left (by simp [t])⟩⟩

end

/- CutCover -/
noncomputable section

variable {A : Type} [Primcodable A] {b : Tape} {L K R : List Word}

theorem cells_append (L K : List Word) : cells (L++K) = cells L ∪ cells K := by
  ext x
  simp only [cells_eq,List.mem_append,or_and_right,exists_or,mem_union]

theorem cells_cell (L : List Word) : region (· ∈ L) = cells L := by
  ext x; exact (cells_eq _ _).symm

theorem diff_list (L K : List Word) : ∃ R, cells R = cells L \ cells K := by
  obtain ⟨_,S,_,_,p⟩ := complement_list L
  obtain ⟨_,R,_,_,q⟩ := complement_list (S++K)
  exact ⟨R,by rw [q,cells_append,p,compl_union,compl_compl]; rfl⟩

def Gap (L K : List Word) :=
  ∃ w : Word, Avoid K w ∧ ∃ v ∈ L, w.take v.length = v

theorem gap_iff (L K : List Word) : Gap L K ↔ ¬ cells L ⊆ cells K := by
  constructor
  · rintro ⟨w,a,v,h,e⟩ sub
    apply avoid_out a (pad_mem w) (sub _)
    apply (cells_eq _ _).mpr
    refine ⟨v,h,?_⟩
    have le : v.length ≤ w.length := by
      have g := congrArg List.length e
      rw [List.length_take] at g
      omega
    change tapePrefix (pad w) v.length = v
    have p : tapePrefix (pad w) w.length = w := pad_mem w
    rwa [← p,take_prefix,min_eq_left le] at e
  · intro no
    rw [Set.not_subset] at no
    obtain ⟨x,h,g⟩ := no
    obtain ⟨v,hv,hx⟩ := (cells_eq _ _).mp h
    let n := max v.length (K.toFinset.sup List.length)
    refine ⟨tapePrefix x n,?_,v,hv,by rw [take_prefix,min_eq_left (le_max_left _ _)]; exact hx⟩
    intro w hw
    have s : w.length ≤ n := le_trans (Finset.le_sup (f:=List.length) (List.mem_toFinset.mpr hw))
      (le_max_right _ _)
    rw [prefix_length,take_prefix,min_eq_left s]
    exact ⟨Nat.lt_succ_of_le s,fun e => g ((cells_eq _ _).mpr ⟨w,hw,e⟩)⟩

theorem gap_enum : EnumP emptyTape (fun z : List Word × List Word => Gap z.1 z.2) := by
  unfold Gap
  apply EnumP.exists
  have a := effPrim emptyTape (Primrec.id (α:=(List Word × List Word) × Word))
  have t := effPrim emptyTape (Primrec.id (α:=((List Word × List Word) × Word) × Word))
  refine (enum_avoid a.fst.snd a.snd).and (EnumP.exists ?_)
  exact (EnumP.mem t.snd t.fst.fst.fst).and (EnumP.eq (t.snd.len.take t.fst.snd) t.snd)

theorem enum_diff_sub {L K R : A → List Word} (e : Red (jump emptyTape) b)
    (l : Eff b L) (k : Eff b K) (r : Eff b R) :
    EnumP b (fun a => cells (L a) \ cells (K a) ⊆ cells (R a)) := by
  have h := (EnumP.decide gap_enum.semi.jump.neg).lift e
  apply (h.pull (l.pair (k.binary r Primrec.list_append))).equiv
  intro x
  simp only [gap_iff,cells_append,Classical.not_not]
  exact ⟨fun s y hy => (s hy.1).resolve_left hy.2,fun s y hy => or_iff_not_imp_left.mpr
    fun no => s ⟨hy,no⟩⟩

theorem eff_difference [Inhabited A] {L K : A → List Word} {N : A → ℕ}
    (e : Red (jump emptyTape) b) (l : Eff b L) (k : Eff b K) (n : Eff b N)
    (m : ∀ a, fairHaar (cells (L a) \ cells (K a)) ≤ dy (N a)) :
    ∃ R : A → List Word, Eff b R ∧ ∀ a,
      cells (L a) \ cells (K a) ⊆ cells (R a) ∧ fairHaar (cells (R a)) ≤ dy (N a) := by
  have t := effPrim b (Primrec.id (α:=A × List Word))
  apply EnumP.select (R:=fun a s => cells (L a) \ cells (K a) ⊆ cells s ∧ fairHaar (cells s) ≤ dy (N a))
  · exact (enum_diff_sub e (l.comp t.fst) (k.comp t.fst) t.snd).and
      (enum_finite_cap t.snd (n.comp t.fst))
  intro a
  obtain ⟨S,p⟩ := diff_list (L a) (K a)
  exact ⟨S,p.symm.subset,by rw [p]; exact m _⟩

end

/- Use the uniform numerical names to select finite stages with bounded missing measure. -/
noncomputable section

variable {A : Type} [Primcodable A] {b : Tape} {f : ℕ →. ℕ}

def Enough (k a : ℕ) (S : List Word) : Prop :=
  a = 0 ∨ (↑(a-1 : ℕ) : ℝ≥0∞) * dy (k+2) < fairHaar (cells S)

theorem enough_enum {k a : A → ℕ} {S : A → List Word}
    (K : Eff b k) (V : Eff b a) (L : Eff b S) : EnumP b (fun x => Enough (k x) (a x) (S x)) := by
  have C := effPrim b (Primrec.id (α:=A × Word))
  have h := lower_enum (P:=fun z : A × Word => z.2 ∈ S z.1) (EnumP.mem C.snd (L.comp C.fst))
    (K.add (effPrim _ (Primrec.const 2))) (V.binary (effPrim _ (Primrec.const 1)) Primrec.nat_sub)
  exact (EnumP.eq V (effPrim _ (Primrec.const 0))).or (h.equiv fun x => by simp only [cells_cell])

theorem enough_error {z : ℝ≥0∞} {k a : ℕ} {S : List Word} (h : Names z (k+1) a)
    (e : Enough k a S) : z ≤ dy k + fairHaar (cells S) := by
  have le : (↑(a-1 : ℕ) : ℝ≥0∞) * dy (k+2) ≤ fairHaar (cells S) := by
    rcases e with rfl|t
    · simp
    exact t.le
  refine h.2.trans (le_trans ?_ (add_le_add le_rfl le))
  have eq : (4:ℝ≥0∞) * dy (k+2) = dy k := by
    rw [show (4:ℝ≥0∞) = 2*2 by norm_num,mul_assoc,dy_two,dy_two]
  rw [← eq,← add_mul]
  apply mul_le_mul_left
  exact_mod_cast (show a+2 ≤ 4+(a-1) by omega)

theorem enough_stage {k a : ℕ} {S : ℕ → List Word} (m : Monotone fun i => cells (S i))
    (h : Names (fairHaar (⋃ i, cells (S i))) (k+1) a) (j : ℕ) :
    ∃ i, j < i ∧ Enough k a (S i) := by
  by_cases p : a = 0
  · exact ⟨j+1,by omega,.inl p⟩
  have t : (↑(a-1 : ℕ) : ℝ≥0∞) * dy (k+2) < fairHaar (⋃ i, cells (S i)) := by
    apply lt_of_lt_of_le _ h.1
    exact (ENNReal.mul_lt_mul_iff_left (dy_pos _).ne' (by unfold dy; finiteness)).mpr
      (Nat.cast_lt.mpr (by omega))
  rw [m.measure_iUnion,lt_iSup_iff] at t
  obtain ⟨i,lt⟩ := t
  exact ⟨max (j+1) i,by omega,.inr (lt.trans_le (measure_mono (m (le_max_right _ _))))⟩

theorem fast_clopen (t : SchnorrTest b f) :
    ∃ L : (ℕ × ℕ × ℕ) → List Word, Eff b L ∧
      (∀ n k j, cells (L (n,k,j)) ⊆ oracleEnumeratedLevel f n ∧
        fairHaar (oracleEnumeratedLevel f n \ cells (L (n,k,j))) ≤ dy k) ∧
      ∀ n x, x ∈ oracleEnumeratedLevel f n → ∃ j, ∀ k, x ∈ cells (L (n,k,j)) := by
  obtain ⟨P,h,e⟩ := level_enum t.1.1
  obtain ⟨S,g,d⟩ := approximants h
  have eq (n : ℕ) := (d n).2.trans (e n)
  obtain ⟨a,ha,p⟩ := t.2
  let R := fun (z : ℕ × ℕ × ℕ) (i : ℕ) => z.2.2 < i ∧
    Enough z.2.1 (a (Nat.pair z.1 (z.2.1+1))) (S (z.1,i))
  have T := effPrim b (Primrec.id (α:=(ℕ × ℕ × ℕ) × ℕ))
  have q := T.fst.snd.fst
  have E : EnumP b (fun z : (ℕ × ℕ × ℕ) × ℕ => R z.1 z.2) :=
    (EnumP.lt T.fst.snd.snd T.snd).and (enough_enum q
      ((eff_nat.mpr ha).comp (T.fst.fst.code (q.add (effPrim _ (Primrec.const 1)))))
      (g.comp (T.fst.fst.pair T.snd)))
  obtain ⟨s,hs,ls⟩ := EnumP.select (R:=R) E fun z =>
    enough_stage (d z.1).1 (by rw [eq]; exact p _ _) z.2.2
  let L := fun z => S (z.1,s z)
  refine ⟨L,g.comp ((effPrim _ Primrec.fst).pair hs),?_,?_⟩
  · intro n k j
    have sub : cells (L (n,k,j)) ⊆ oracleEnumeratedLevel f n := by
      rw [← eq]
      exact subset_iUnion (fun i => cells (S (n,i))) (s (n,k,j))
    refine ⟨sub,?_⟩
    rw [measure_sdiff sub (cells_meas _).nullMeasurableSet (measure_ne_top _ _),tsub_le_iff_right]
    exact enough_error (p n (k+1)) (ls (n,k,j)).2
  intro n x hx
  rw [← eq,mem_iUnion] at hx
  obtain ⟨j,hj⟩ := hx
  exact ⟨j,fun k => (d n).1 (ls (n,k,j)).1.le hj⟩

end

/- Index the successive differences for level i by pair(i,j).
The error at a stage is chosen to pay for the next difference in that row. -/
noncomputable section

variable {b x : Tape} {A : Type} [Primcodable A] {f : ℕ →. ℕ}

def cost (n : ℕ) := (2*(n+1))+(n+2)
def slots (n : ℕ) := 4^(n+1)

theorem Eff.cost {v : A → ℕ} (h : Eff b v) : Eff b (fun x => Content8112.cost (v x)) :=
  ((effPrim _ (Primrec.const 2)).mul (h.add (effPrim _ (Primrec.const 1)))).add (h.add (effPrim _ (Primrec.const 2)))

theorem Eff.slots {v : A → ℕ} (h : Eff b v) : Eff b (fun x => Content8112.slots (v x)) :=
  (effPrim _ (Primrec.const 4)).pow (h.add (effPrim _ (Primrec.const 1)))

theorem tiny_pieces (e : Red (jump emptyTape) b) (t : SchnorrTest b f)
    (all : ∀ n, x ∈ oracleEnumeratedLevel f n) :
    ∃ L : ℕ → List Word, Eff b L ∧ (∀ n, fairHaar (cells (L n)) ≤ dy (cost n)) ∧
      ∀ m, ∃ n, m ≤ n ∧ x ∈ cells (L n) := by
  obtain ⟨S,hS,a,d⟩ := fast_clopen t
  let m := fun i => cost (Nat.pair i 0)
  let F := fun z : ℕ × ℕ => S (m z.1,cost (Nat.pair z.1 (z.2+1)),z.2)
  let G := fun z : ℕ × ℕ => if z.2 = 0 then [] else F (z.1,z.2-1)
  have i := effPrim b (Primrec.id (α:=ℕ × ℕ))
  have hf : Eff b F := hS.comp ((i.fst.code (effPrim _ (Primrec.const 0))).cost.pair
    ((i.fst.code (i.snd.add (effPrim _ (Primrec.const 1)))).cost.pair i.snd))
  have hg : Eff b G := by
    apply ((i.snd.binary (effPrim _ (Primrec.const 0)) Primrec.eq.decide).cond
      (effPrim _ (Primrec.const []))
      (hf.comp (i.fst.pair (i.snd.binary (effPrim _ (Primrec.const 1)) Primrec.nat_sub)))).ofEq
    intro z
    simp only [id,decide_eq_true_eq,G]
  have bound (z : ℕ × ℕ) :
      fairHaar (cells (F z) \ cells (G z)) ≤ dy (cost (Nat.pair z.1 z.2)) := by
    rcases z with ⟨j,_|n⟩
    · refine (measure_mono (sdiff_subset.trans (a _ _ _).1)).trans ((t.1.2 (m j)).trans ?_)
      exact dy_anti (Nat.le_succ _)
    change fairHaar (cells (F (j,n+1)) \ cells (F (j,n))) ≤ dy (cost (Nat.pair j (n+1)))
    exact (measure_mono (sdiff_subset_sdiff_left (a _ _ _).1)).trans
      (a (m j) (cost (Nat.pair j (n+1))) n).2
  obtain ⟨R,hR,h⟩ := eff_difference e hf hg (i.fst.code i.snd).cost bound
  refine ⟨_,hR.pre Primrec.unpair,fun n => ?_,fun j => ?_⟩
  · simpa only [id,Nat.pair_unpair] using (h (Nat.unpair n)).2
  have hit (n : ℕ) (p : x ∈ cells (F (j,n))) : ∃ k, x ∈ cells (R (j,k)) := by
    induction n with
    | zero => exact ⟨0,(h (j,0)).1 ⟨p,by simp [G,cells]⟩⟩
    | succ n ih =>
      by_cases q : x ∈ cells (F (j,n))
      · exact ih q
      exact ⟨n+1,(h (j,n+1)).1 ⟨p,q⟩⟩
  obtain ⟨n,g⟩ := d _ x (all (m j))
  obtain ⟨k,p⟩ := hit n (g _)
  exact ⟨Nat.pair j k,Nat.left_le_pair _ _,by simpa only [Nat.unpair_pair]⟩

end

/- Translate the actual public program numbering, including the default for invalid strings. -/
noncomputable section

abbrev Node := ℕ × List ℕ

def node (c : Expr) : Node := (index c,codeWord c)
def leaf (k : ℕ) : Node := (key k 0 0,[k])
def unary (a : Node) : Node := (key 8 a.1 0,8::a.2)
def branch (k : ℕ) (a b : Node) : Node := (key k a.1 b.1,k::(a.2++b.2))

def Built (L : List Node) (y : Node) : Prop :=
  (∃ k : ℕ, k < 5 ∧ y = leaf k) ∨
  (∃ a ∈ L, y = unary a) ∨
  (∃ a ∈ L, ∃ b ∈ L, ∃ k : ℕ, 4 < k ∧ k < 8 ∧ y = branch k a b)

def Book (L : List Node) := ∀ y ∈ L, Built L y
def Known (y : Node) := ∃ L : List Node, Book L ∧ y ∈ L

theorem Built.mono {y L R} (h : Built L y) (s : L ⊆ R) : Built R y := by
  rcases h with k|⟨a,p,h⟩|⟨a,p,b,q,k,f⟩
  · exact .inl k
  · exact .inr (.inl ⟨a,s p,h⟩)
  exact .inr (.inr ⟨a,s p,b,s q,k,f⟩)

theorem Book.exact {L} (h : Book L) (y : Node) (p : y ∈ L) : ∃ c, node c = y := by
  rcases h _ p with ⟨k,t,rfl⟩|⟨a,g,rfl⟩|⟨a,g,b,q,k,u,v,rfl⟩
  · interval_cases k
    · exact ⟨.zero,rfl⟩
    · exact ⟨.succ,rfl⟩
    · exact ⟨.left,rfl⟩
    · exact ⟨.right,rfl⟩
    · exact ⟨.oracle,rfl⟩
  · obtain ⟨c,rfl⟩ := h.exact _ g
    exact ⟨.mu c,rfl⟩
  obtain ⟨c,rfl⟩ := h.exact _ g
  obtain ⟨d,rfl⟩ := h.exact _ q
  interval_cases k
  · exact ⟨.pair c d,rfl⟩
  · exact ⟨.comp c d,rfl⟩
  · exact ⟨.prim c d,rfl⟩
termination_by y.2.length
decreasing_by all_goals subst_vars; simp [unary,branch]

theorem known_of {L y} (h : Book L) (p : Built L y) : Known y := by
  refine ⟨y::L,?_,List.mem_cons_self⟩
  intro v hv
  have s : L ⊆ y::L := fun _ e => List.mem_cons_of_mem _ e
  rcases List.mem_cons.mp hv with rfl|a
  · exact p.mono s
  exact (h _ a).mono s

theorem known_leaf (k : ℕ) (h : k < 5) : Known (leaf k) :=
  known_of (L:=[]) (by simp [Book]) (.inl ⟨k,h,rfl⟩)

theorem known_branch {a b} (k : ℕ) (l : 4 < k) (t : k < 8)
    (p : Known a) (q : Known b) : Known (branch k a b) := by
  obtain ⟨L,h,g⟩ := p
  obtain ⟨R,m,d⟩ := q
  refine known_of (L:=L++R) ?_ (.inr (.inr ⟨a,by simp [g],b,by simp [d],k,l,t,rfl⟩))
  intro y e
  rcases List.mem_append.mp e with u|v
  · exact (h _ u).mono (List.subset_append_left _ _)
  exact (m _ v).mono (List.subset_append_right _ _)

theorem known_node (c : Expr) : Known (node c) := by
  induction c with
  | zero => exact known_leaf 0 (by decide)
  | succ => exact known_leaf 1 (by decide)
  | left => exact known_leaf 2 (by decide)
  | right => exact known_leaf 3 (by decide)
  | oracle => exact known_leaf 4 (by decide)
  | pair _ _ p q => exact known_branch 5 (by decide) (by decide) p q
  | comp _ _ p q => exact known_branch 6 (by decide) (by decide) p q
  | prim _ _ p q => exact known_branch 7 (by decide) (by decide) p q
  | mu c p =>
    obtain ⟨L,h,g⟩ := p
    exact known_of h (.inr (.inl ⟨_,g,rfl⟩))

theorem parse_inverts (n : ℕ) (w : List ℕ) (c : Expr) (r : List ℕ)
    (h : parse n w = some (c,r)) : codeWord c ++ r = w := by
  induction n generalizing w c r with
  | zero => simp [parse] at h
  | succ n ih =>
    cases w with
    | nil => simp [parse] at h
    | cons k v =>
      match k with
      | 0 | 1 | 2 | 3 | 4 =>
        simp [parse] at h
        rcases h with ⟨rfl,rfl⟩
        rfl
      | 5 | 6 | 7 =>
        simp [parse,Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
        obtain ⟨a,s,p,b,q,rfl,rfl⟩ := h
        simp only [codeWord,List.cons_append,List.append_assoc,ih _ _ _ q,ih _ _ _ p]
      | 8 =>
        simp [parse,Option.map_eq_some_iff] at h
        obtain ⟨a,p,rfl,rfl⟩ := h
        rw [codeWord,List.cons_append,ih _ _ _ p]
      | _+9 => simp [parse] at h

end

/- CompileIndex -/
noncomputable section

variable {A : Type} [Primcodable A] {b : Tape}

theorem Eff.leaf {k : A → ℕ} (e : Eff b k) : Eff b (fun a => Content8112.leaf (k a)) :=
  (e.code (effPrim _ (Primrec.const (Nat.pair 0 0)))).pair
    (e.binary (effPrim _ (Primrec.const [])) Primrec.list_cons)

theorem Eff.unary {p : A → Node} (e : Eff b p) : Eff b (fun a => Content8112.unary (p a)) :=
  ((effPrim _ (Primrec.const 8)).code (e.fst.code (effPrim _ (Primrec.const 0)))).pair
    ((effPrim _ (Primrec.const 8)).binary e.snd Primrec.list_cons)

theorem Eff.branch {k : A → ℕ} {p q : A → Node} (i : Eff b k) (e : Eff b p) (f : Eff b q) :
    Eff b (fun a => Content8112.branch (k a) (p a) (q a)) :=
  (i.code (e.fst.code f.fst)).pair
    (i.binary (e.snd.binary f.snd Primrec.list_append) Primrec.list_cons)

theorem built_enum : EnumP emptyTape (fun z : List Node × Node => Built z.1 z.2) := by
  unfold Built
  refine EnumP.or (EnumP.exists ?_) (EnumP.or (EnumP.exists ?_) (EnumP.exists ?_))
  · have t := effPrim emptyTape (Primrec.id (α:=(List Node × Node) × ℕ))
    exact (EnumP.lt t.snd (effPrim _ (Primrec.const _))).and (EnumP.eq t.fst.snd t.snd.leaf)
  · have t := effPrim emptyTape (Primrec.id (α:=(List Node × Node) × Node))
    exact (EnumP.mem t.snd t.fst.fst).and (EnumP.eq t.fst.snd t.snd.unary)
  have t := effPrim emptyTape (Primrec.id (α:=(List Node × Node) × Node))
  have s := effPrim emptyTape (Primrec.id (α:=((List Node × Node) × Node) × Node))
  have w := effPrim emptyTape (Primrec.id (α:=(((List Node × Node) × Node) × Node) × ℕ))
  exact (EnumP.mem t.snd t.fst.fst).and (EnumP.exists
    ((EnumP.mem s.snd s.fst.fst.fst).and (EnumP.exists
      ((EnumP.lt (effPrim _ (Primrec.const _)) w.snd).and
        ((EnumP.lt w.snd (effPrim _ (Primrec.const _))).and
          (EnumP.eq w.fst.fst.fst.snd (w.snd.branch w.fst.fst.snd w.fst.snd)))))))

theorem known_enum : EnumP emptyTape Known := by
  unfold Known Book
  apply EnumP.exists
  have a := effPrim emptyTape (Primrec.id (α:=Node × List Node))
  have t := effPrim emptyTape (Primrec.id (α:=(Node × List Node) × Node))
  refine (EnumP.each a.snd ?_).and (EnumP.mem a.fst a.snd)
  exact built_enum.pull (t.fst.snd.pair t.snd)

def unpack (n : ℕ) := (decode (α:=List ℕ) n).getD []

theorem compile_index (e : Red (jump emptyTape) b) : Eff b (fun n => index (exprAt n)) := by
  have t := effPrim emptyTape (Primrec.id (α:=ℕ × ℕ))
  have r : EnumP emptyTape (fun z : ℕ × ℕ => Known (z.2,unpack z.1)) :=
    known_enum.pull (t.snd.pair (t.fst.decode (B:=List ℕ)))
  obtain ⟨f,hf,p,hp,a⟩ := EnumP.pick (R:=fun n k => Known (k,unpack n)) r e
  apply (hp.cond hf (effPrim _ (Primrec.const (index .zero)))).ofEq
  intro n
  split
  · rename_i h
    obtain ⟨L,g,s⟩ := (a n).2 h
    obtain ⟨c,m⟩ := g.exact _ s
    obtain ⟨k,w⟩ := Prod.mk.inj (show (index c,codeWord c) = (f n,unpack n) from m)
    have z := parse_codeWord c [] _ (codeHeight_le_length c)
    rw [List.append_nil] at z
    change f n = index (match parse (unpack n).length (unpack n) with
      | some (c,[]) => c
      | _ => .zero)
    rw [← w,z,k.symm]
  · rename_i h
    unfold exprAt
    dsimp only
    split
    · rename_i c u
      have w : codeWord c = unpack n := by
        simpa only [List.append_nil,unpack] using parse_inverts _ _ _ _ u
      exact (h ((a n).1.mpr ⟨index c,by rw [← w]; exact known_node c⟩)).elim
    · rfl

end

/- Slot k of column n reads its first true bit. A padded code can always be placed beyond
the current prefix. A prefix at stage n with parameter s uses only slots whose normalized
indices are below s / 4^n. The prescribed marker uses the first new slot. -/
noncomputable section

variable {A : Type} [Primcodable A] {b : Tape} {w v : Word} {n s i k d : ℕ}

def pos (n k i : ℕ) := Nat.pair n (Nat.pair k i)
def Read (b : Tape) (n k d : ℕ) :=
  b (pos n k d) = true ∧ ∀ i < d, b (pos n k i) = false
def message (w : Word) (L : List Word) := Nat.pair (encode L) w.length
def addr (n s : ℕ) (w : Word) (L : List Word) := pos n (4*s) (message w L)
def stamp (w : Word) (i : ℕ) : Word := w ++ List.replicate (i-w.length) false ++ [true]
def mark (n s : ℕ) (w : Word) (L : List Word) := stamp w (addr n s w L)
def Legal (n s : ℕ) (w : Word) := ∀ i < w.length,
  pad w i = false ∨ i.unpair.2.unpair.1 * 4^n < s * slots i.unpair.1

theorem zeroes_prim : Primrec (fun n => List.replicate n false) := by
  have p : Primrec (Nat.rec (motive:=fun _ => Word) [] (fun _ l => false::l)) :=
    Primrec.nat_rec₁ _ (Primrec.list_cons.comp (Primrec.const false) Primrec.snd)
  apply p.of_eq
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,← ih]

theorem Eff.pos {N K I : A → ℕ} (h : Eff b N) (k : Eff b K) (i : Eff b I) :
    Eff b (fun x => Content8112.pos (N x) (K x) (I x)) := h.code (k.code i)

theorem Eff.mark {N S : A → ℕ} {W : A → Word} {L : A → List Word}
    (h : Eff b N) (k : Eff b S) (w : Eff b W) (l : Eff b L) :
    Eff b (fun x => Content8112.mark (N x) (S x) (W x) (L x)) := by
  have m := h.pos ((effPrim _ (Primrec.const 4)).mul k) (l.encode.code w.len)
  have z := (m.binary w.len Primrec.nat_sub).post zeroes_prim
  exact (w.binary z Primrec.list_append).binary (effPrim _ (Primrec.const [true])) Primrec.list_append

theorem enum_legal {N S : A → ℕ} {W : A → Word} (h : Eff b N) (k : Eff b S) (w : Eff b W) :
    EnumP b (fun x => Legal (N x) (S x) (W x)) := by
  have t := effPrim b (Primrec.id (α:=A × ℕ))
  have q := (effPrim b (Primrec.const 4)).pow (h.comp t.fst)
  unfold Legal
  exact EnumP.all w.len ((EnumP.eq ((w.comp t.fst).getD (d:=false) t.snd)
    (effPrim _ (Primrec.const false))).or
    (EnumP.lt (t.snd.unpair.snd.unpair.fst.mul q) ((k.comp t.fst).mul t.snd.unpair.fst.slots)))

theorem addr_large (n s : ℕ) (w : Word) (L : List Word) : w.length ≤ addr n s w L :=
  (Nat.right_le_pair _ _).trans ((Nat.right_le_pair _ _).trans (Nat.right_le_pair _ _))

theorem stamp_len (h : w.length ≤ i) : (stamp w i).length = i+1 := by
  simp [stamp]; omega

theorem stamp_pre (w : Word) (i : ℕ) : w <+: stamp w i :=
  ⟨List.replicate (i-w.length) false ++ [true],(List.append_assoc _ _ _).symm⟩

theorem stamp_bit (h : w.length ≤ i) {j : ℕ} (a : j ≤ i) :
    pad (stamp w i) j = if j = i then true else pad w j := by
  have l : (w ++ List.replicate (i-w.length) false).length = i := by
    simp [Nat.add_sub_of_le h]
  have p : j < (stamp w i).length := by rw [stamp_len h]; omega
  rw [pad,List.getD,List.getElem?_eq_getElem p,Option.getD_some]
  unfold stamp at p ⊢
  by_cases t : j = i
  · subst j
    rw [List.getElem_append_right l.le]
    simp [l]
  rw [ite_eq_right t,List.getElem_append_left (by omega)]
  by_cases m : j < w.length
  · rw [List.getElem_append_left m]
    simp [pad,List.getD,m]
  rw [List.getElem_append_right (by omega : w.length ≤ j),List.getElem_replicate]
  simp [pad,List.getD,m]

theorem legal_mark (g : Legal n s w) (L : List Word) : Legal (n+1) (4*s+1) (mark n s w L) := by
  intro i h
  have p := addr_large n s w L
  unfold mark at h ⊢
  rw [stamp_len p] at h
  rw [stamp_bit p (Nat.le_of_lt_succ h)]
  split
  · rename_i a
    right
    rw [a]
    simp only [addr,pos,Nat.unpair_pair,slots]
    exact (Nat.mul_lt_mul_right (by positivity)).mpr (Nat.lt_succ_self _)
  by_cases k : i < w.length
  · rcases g _ k with r|r
    · exact .inl r
    right
    rw [pow_succ,← mul_assoc,add_mul,one_mul,mul_assoc 4 s]
    omega
  exact .inl (by simp [pad,List.getD,k])

theorem read_mark (g : Legal n s w) (L : List Word) (h : b ∈ rawCylinder (mark n s w L)) :
    Read b n (4*s) (message w L) := by
  have p := addr_large n s w L
  unfold mark at h
  constructor
  · change b (addr n s w L) = true
    rw [← pad_bit h (by rw [stamp_len p]; exact Nat.lt_succ_self _),stamp_bit p le_rfl,ite_eq_left rfl]
  intro i hi
  have t : pos n (4*s) i < addr n s w L :=
    Nat.pair_lt_pair_right _ (Nat.pair_lt_pair_right _ hi)
  rw [← pad_bit h (by rw [stamp_len p]; exact Nat.lt_succ_of_lt t),stamp_bit p t.le,ite_eq_right t.ne]
  by_cases l : pos n (4*s) i < w.length
  · rcases g _ l with a|a
    · exact a
    simp only [pos,Nat.unpair_pair,slots,pow_succ] at a
    exact (lt_irrefl _ (show s * (4^n * 4) < s * (4^n * 4) by convert a using 1; ring)).elim
  simp [pad,List.getD,l]

end

/- Ask whether a finite extension below the midpoint of the remaining interval forces halting.
A positive answer takes the witnessing extension. A negative answer reduces the upper bound.
Both moves preserve the margin required for later columns. -/
noncomputable section

abbrev State := ℕ × Word
abbrev Question := ℕ × ℕ × Word × ℕ
def Possible (q : Question) (w : Word) :=
  q.2.2.1 <+: w ∧ Legal (q.1+1) (4*q.2.1+2) w ∧ ∃ y, Check w (q.2.2.2,q.1,y)

def Ask (L : ℕ → List Word) (n : ℕ) (a : State) : Question :=
  (n,a.1,mark n a.1 a.2 (L n),index (exprAt n))

def Move (L : ℕ → List Word) (n : ℕ) (a t : State) (r : Bool) :=
  (r = true ∧ t.1 = 4*a.1+2 ∧ Possible (Ask L n a) t.2) ∨
  (r = false ∧ t = (4*a.1+1,mark n a.1 a.2 (L n)) ∧ ¬ ∃ w, Possible (Ask L n a) w)

variable {b : Tape} {L : ℕ → List Word}

theorem possible_enum : EnumP emptyTape (fun z : Question × Word => Possible z.1 z.2) := by
  have t := effPrim emptyTape (Primrec.id (α:=Question × Word))
  have g := effPrim emptyTape (Primrec.id (α:=(Question × Word) × ℕ))
  have y := t.fst.snd.snd.fst
  have p := (EnumP.eq y (y.len.take t.snd)).equiv fun x => List.prefix_iff_eq_take.symm
  have k := ((effPrim _ (Primrec.const 4)).mul t.fst.snd.fst).add (effPrim _ (Primrec.const 2))
  have l := enum_legal (t.fst.fst.add (effPrim _ (Primrec.const 1))) k t.snd
  have h := (check_enum emptyTape).pull
    (g.fst.snd.pair (g.fst.fst.snd.snd.snd.pair (g.fst.fst.fst.pair g.snd)))
  exact p.and (l.and (EnumP.exists (R:=fun (z : Question × Word) i => Check z.2 (z.1.2.2.2,z.1.1,i)) h))

theorem make_move (e : Red (jump emptyTape) b) (l : Eff b L) :
    ∃ (N : ℕ × State → State) (D : ℕ × State → Bool),
      Eff b N ∧ Eff b D ∧ ∀ n a, Move L n a (N (n,a)) (D (n,a)) := by
  obtain ⟨f,hf,p,hp,h⟩ := EnumP.pick (R:=Possible) possible_enum e
  have t := effPrim b (Primrec.id (α:=ℕ × State))
  have m := t.fst.mark t.snd.fst t.snd.snd (l.comp t.fst)
  have q : Eff b (fun z : ℕ × State => Ask L z.1 z.2) :=
    t.fst.pair (t.snd.fst.pair (m.pair ((compile_index e).comp t.fst)))
  have k := (effPrim _ (Primrec.const 4)).mul t.snd.fst
  have yes := (k.add (effPrim _ (Primrec.const 2))).pair (hf.comp q)
  have no := (k.add (effPrim _ (Primrec.const 1))).pair m
  refine ⟨_,_,(hp.comp q).cond yes no,hp.comp q,fun n a => ?_⟩
  dsimp only [id]
  cases v : p (Ask L n a) with
  | true => exact .inl ⟨rfl,rfl,(h _).2 v⟩
  | false => exact .inr ⟨rfl,rfl,fun ex => Bool.false_ne_true (v.symm.trans ((h _).1.mpr ex))⟩

def Plan (L : ℕ → List Word) (T : ℕ → State) (R : Tape) :=
  T 0 = (0,[]) ∧ ∀ n, Move L n (T n) (T (n+1)) (R n)

theorem make_plan (e : Red (jump emptyTape) b) (l : Eff b L) :
    ∃ T R, Plan L T R ∧ Eff b R := by
  obtain ⟨N,D,hN,hD,H⟩ := make_move e l
  let T := Nat.rec (motive:=fun _ => State) (0,[]) (fun i t => N (i,t))
  have z := (effPrim b (Primrec.const (α:=ℕ) (0,([] : Word)))).recN
    (hN.pre Primrec.snd)
  have t : Eff b T := z.pre ((Primrec.const 0).pair Primrec.id)
  exact ⟨T,_,⟨rfl,fun n => H n (T n)⟩,hD.comp ((effPrim _ Primrec.id).pair t)⟩

variable {T : ℕ → State} {R : Tape}

theorem Plan.record (p : Plan L T R) (n : ℕ) :
    mark n (T n).1 (T n).2 (L n) <+: (T (n+1)).2 := by
  rcases p.2 n with ⟨_,_,h⟩|⟨_,e,_⟩
  · exact h.1
  · rw [e]

theorem Plan.step (p : Plan L T R) (n : ℕ) :
    (T n).2 <+: (T (n+1)).2 ∧ (T n).2.length < (T (n+1)).2.length := by
  have a := p.record n
  refine ⟨(stamp_pre _ _).trans a,lt_of_lt_of_le ?_ a.length_le⟩
  unfold mark
  rw [stamp_len (addr_large _ _ _ _)]
  exact Nat.lt_succ_of_le (addr_large _ _ _ _)

theorem Plan.valid (p : Plan L T R) (n : ℕ) : Legal n (T n).1 (T n).2 := by
  induction n with
  | zero => rw [p.1]; simp [Legal]
  | succ n ih =>
    rcases p.2 n with ⟨_,k,h⟩|⟨_,k,_⟩
    · rw [k]; exact h.2.1
    · rw [k]; exact legal_mark ih _

end

/- Every negative answer remains valid at the limit. The answer tape is exactly the jump. -/
noncomputable section

variable {u b : Tape} {L : ℕ → List Word} {T : ℕ → State} {R : Tape} {n m s : ℕ} {w v : Word}

theorem pre_cyl (p : w <+: v) (h : u ∈ rawCylinder v) : u ∈ rawCylinder w := by
  have k := List.prefix_iff_eq_take.mp p
  rw [← show tapePrefix u v.length = v from h,take_prefix,min_eq_left p.length_le] at k
  exact k.symm

theorem pad_pre (p : w <+: v) {i : ℕ} (h : i < w.length) : pad w i = pad v i :=
  pad_bit (pre_cyl p (pad_mem _)) h

theorem Legal.pre (p : w <+: v) (h : Legal n s v) : Legal n s w := by
  intro i hi
  rw [pad_pre p hi]
  exact h _ (hi.trans_le p.length_le)

theorem Legal.increase {t : ℕ} (h : Legal n s w) (q : s ≤ t) : Legal n t w := by
  intro i hi
  exact (h _ hi).imp_right fun a => a.trans_le (Nat.mul_le_mul_right _ q)

theorem Plan.prefix (p : Plan L T R) (h : n ≤ m) : (T n).2 <+: (T m).2 := by
  induction h with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (p.step _).1

theorem Plan.length (p : Plan L T R) (n : ℕ) : n ≤ (T n).2.length := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => exact Nat.succ_le_of_lt (ih.trans_lt (p.step n).2)

theorem Plan.limit (p : Plan L T R) : ∃ u : Tape, ∀ n, u ∈ rawCylinder (T n).2 := by
  refine ⟨fun i => pad (T (i+1)).2 i,fun n => cyl_of_bit ?_⟩
  intro i hi
  rcases le_total (i+1) n with k|k
  · exact pad_pre (p.prefix k) (p.length (i+1))
  exact (pad_pre (p.prefix k) hi).symm

theorem Plan.scale (p : Plan L T R) (n : ℕ) :
    (T (n+1)).1+1 ≤ 4*((T n).1+1) := by
  rcases p.2 n with ⟨_,h,_⟩|⟨_,h,_⟩ <;> rw [h] <;> omega

theorem Plan.bound (p : Plan L T R) (n : ℕ) : (T n).1+1 ≤ 4^n := by
  induction n with
  | zero => rw [p.1]; exact le_rfl
  | succ n ih =>
    rw [pow_succ']
    exact (p.scale n).trans (Nat.mul_le_mul_left _ ih)

theorem Plan.reserve (p : Plan L T R) (h : n ≤ m) :
    Legal n ((T n).1+1) (T m).2 := by
  suffices ∀ w : Word, Legal m ((T m).1+1) w → Legal n ((T n).1+1) w from
    this _ ((p.valid m).increase (Nat.le_succ _))
  induction h with
  | refl => exact fun _ h => h
  | @step m _ ih =>
    intro w g
    apply ih
    intro i hi
    rcases g i hi with a|a
    · exact .inl a
    right
    have k := a.trans_le (Nat.mul_le_mul_right _ (p.scale m))
    rw [pow_succ,← mul_assoc,mul_assoc 4 ((T m).1+1)] at k
    omega

theorem Plan.halts (p : Plan L T R) (h : ∀ n, u ∈ rawCylinder (T n).2) :
    R = jump u := by
  funext n
  apply Bool.eq_iff_iff.mpr
  rw [jump_diagonal]
  rcases p.2 n with ⟨r,_,_,_,a,q⟩|⟨r,t,no⟩
  · exact ⟨fun _ => ⟨a,(proven_exact (exprAt n) n a).mp (check_sound q (h _))⟩,fun _ => r⟩
  rw [r]
  constructor
  · simp
  rintro ⟨a,f⟩
  apply False.elim
  apply no
  have j := check_complete ((proven_exact _ _ _).mpr f)
  obtain ⟨i,ok,z⟩ := (j.and (eventually_ge_atTop (T (n+1)).2.length)).exists
  have g : tapePrefix u i <+: (T (n+1+i)).2 := by
    rw [List.prefix_iff_eq_take,prefix_length,← show tapePrefix u (T (n+1+i)).2.length =
      (T (n+1+i)).2 from h _,take_prefix,min_eq_left
        ((Nat.le_add_left _ _).trans (p.length _))]
  refine ⟨tapePrefix u i,?_,?_,a,ok⟩
  · change mark n (T n).1 (T n).2 (L n) <+: tapePrefix u i
    rw [List.prefix_iff_eq_take]
    rw [t] at z
    dsimp only at z
    rw [take_prefix,min_eq_left z]
    have y := h (n+1)
    rw [t] at y
    exact (show tapePrefix u (mark n (T n).1 (T n).2 (L n)).length =
      mark n (T n).1 (T n).2 (L n) from y).symm
  have y := (p.reserve (Nat.le_add_right (n+1) i)).pre g
  rw [t] at y
  exact y

theorem forced_trace (e : Red (jump emptyTape) b) (l : Eff b L) :
    ∃ u : Tape, Red (jump u) b ∧ ∀ n, ∃ k < slots n, ∃ d, Read u n k d ∧
      (decode (α:=List Word) d.unpair.1).getD default = L n := by
  obtain ⟨T,R,p,a⟩ := make_plan e l
  obtain ⟨u,h⟩ := p.limit
  rw [p.halts h] at a
  refine ⟨u,eff_nat.mp (a.post (Primrec.dom_bool Bool.toNat)),fun n =>
    ⟨4*(T n).1,?_,_,read_mark (p.valid n) (L n) (pre_cyl (p.record n) (h _)),?_⟩⟩
  · rw [slots,pow_succ']
    exact Nat.mul_lt_mul_of_pos_left (p.bound n) (by decide)
  simp [message]

end

/- There are 4^(n+1) slots in column n. Decode at most one clopen set per slot, rejecting
any set above the cap. The column costs at most 2^(-(n+2)). The tail unions are a uniform
relative test. This proves the reverse inclusion of Yu, Corollary 4.2. -/
noncomputable section

variable {b u : Tape} {A : Type} [Primcodable A] {n k i j : ℕ}

theorem read_unique (a : Read u n k i) (g : Read u n k j) : i = j := by
  rcases lt_trichotomy i j with l|e|l
  · exact ((show true ≠ false by decide) (a.1.symm.trans (g.2 i l))).elim
  · exact e
  exact ((show true ≠ false by decide) (g.1.symm.trans (a.2 j l))).elim

theorem enum_read {N K D : A → ℕ} (h : Eff u N) (k : Eff u K) (d : Eff u D) :
    EnumP u (fun x => Read u (N x) (K x) (D x)) := by
  have t := effPrim u (Primrec.id (α:=A × ℕ))
  have v := (oracle_eff u).comp ((h.comp t.fst).pos (k.comp t.fst) t.snd)
  unfold Read
  exact (EnumP.eq ((oracle_eff u).comp (h.pos k d)) (effPrim _ (Primrec.const true))).and
    (EnumP.all d (EnumP.eq v (effPrim _ (Primrec.const false))))

def dataAt (d : ℕ) := (decode (α:=List Word) d.unpair.1).getD default
def slotSet (u : Tape) (n k : ℕ) : Set Tape :=
  {x | ∃ d, Read u n k d ∧ fairHaar (cells (dataAt d)) ≤ dy (cost n) ∧ x ∈ cells (dataAt d)}
def column (u : Tape) (n : ℕ) := ⋃ k : Fin (slots n), slotSet u n k.val
def traceLevel (u : Tape) (m : ℕ) := ⋃ i, column u (m+i)

theorem slot_mass (u : Tape) (n k : ℕ) : fairHaar (slotSet u n k) ≤ dy (cost n) := by
  rcases (slotSet u n k).eq_empty_or_nonempty with e|⟨_,d,h,p,_⟩
  · simp [e]
  refine (measure_mono ?_).trans p
  rintro y ⟨t,q,_,a⟩
  rwa [read_unique h q]

theorem column_mass (u : Tape) (n : ℕ) : fairHaar (column u n) ≤ dy (n+2) := by
  unfold column
  refine (measure_iUnion_le _).trans ((ENNReal.tsum_le_tsum
    (fun i : Fin (slots n) => slot_mass u n i.val)).trans_eq ?_)
  rw [tsum_fintype,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    cost,dy_add,← mul_assoc,show slots n = 2^(2*(n+1)) by rw [slots,pow_mul]; norm_num,
    price_one,one_mul]

theorem trace_mass (u : Tape) (m : ℕ) :
    fairHaar (traceLevel u m) ≤ fairTestBudget m := by
  unfold traceLevel
  rw [← dy_sum]
  exact (measure_iUnion_le _).trans (ENNReal.tsum_le_tsum fun i => column_mass _ _)

theorem trace_opens (u : Tape) : Opens u (traceLevel u) := by
  let P := fun z : ℕ × Word => ∃ i k d : ℕ, k < slots (z.1+i) ∧ Read u (z.1+i) k d ∧
    fairHaar (cells (dataAt d)) ≤ dy (cost (z.1+i)) ∧ z.2 ∈ dataAt d
  have e : EnumP u P := by
    unfold P
    apply EnumP.exists
    apply EnumP.exists
    apply EnumP.exists
    have t := effPrim u (Primrec.id (α:=(((ℕ × Word) × ℕ) × ℕ) × ℕ))
    have m := t.fst.fst.fst.fst.add t.fst.fst.snd
    have y : Eff u (fun z : (((ℕ × Word) × ℕ) × ℕ) × ℕ => dataAt z.2) := t.snd.unpair.fst.decode
    exact (EnumP.lt t.fst.snd m.slots).and ((enum_read m t.fst.snd t.snd).and
      ((enum_finite_cap y m.cost).and (EnumP.mem t.fst.fst.fst.snd y)))
  obtain ⟨f,hf,g⟩ := open_of_enum e
  refine ⟨f,hf,fun m => ?_⟩
  rw [← g]
  ext x
  simp only [traceLevel,column,mem_iUnion]
  constructor
  · rintro ⟨i,k,d,h,p,v⟩
    obtain ⟨w,hw,a⟩ := (cells_eq _ _).mp v
    exact ⟨w,⟨i,k.val,d,k.isLt,h,p,hw⟩,a⟩
  · rintro ⟨w,⟨i,k,d,l,h,p,hw⟩,a⟩
    exact ⟨i,⟨k,l⟩,d,h,p,(cells_eq _ _).mpr ⟨w,hw,a⟩⟩

theorem yu_converse {x : Tape} (e : Red (jump emptyTape) b) (h : ¬ SR b x) :
    ∃ u, Red (jump u) b ∧ ¬ MartinLofRelative u x := by
  unfold SR at h
  push Not at h
  obtain ⟨f,t,s⟩ := h
  obtain ⟨L,l,p,a⟩ := tiny_pieces e t s
  obtain ⟨u,r,g⟩ := forced_trace e l
  obtain ⟨q,hq,eq⟩ := trace_opens u
  refine ⟨u,r,fun random => ?_⟩
  obtain ⟨m,no⟩ := random q hq (fun n => by rw [← eq]; exact trace_mass _ _)
  obtain ⟨n,le,hx⟩ := a m
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
  obtain ⟨k,s,d,v,y⟩ := g (m+i)
  rw [← eq] at no
  apply no
  apply mem_iUnion.mpr
  refine ⟨i,mem_iUnion.mpr ⟨⟨k,s⟩,d,v,?_⟩⟩
  change dataAt d = L (m+i) at y
  rw [y]
  exact ⟨p _,hx⟩

theorem yu {x : Tape} (e : Red (jump emptyTape) b) :
    SR b x ↔ ∀ u, Red (jump u) b → MartinLofRelative u x := by
  refine ⟨fun h _ t => h.relative t,fun h => ?_⟩
  by_contra nr
  obtain ⟨u,m,no⟩ := yu_converse e nr
  exact no (h u m)

end

/- Apply both randomness results within a single Turing degree and take the actual infimum. -/
noncomputable section

variable {b x : Tape}

theorem omissions (e : Red (jump emptyTape) b)
    (no : ¬ ∃ r ∈ degree x, SR b r) : s_b b (degree x) = 0 := by
  by_cases a : ∃ r ∈ degree x, MLR r
  · obtain ⟨r,hr,h⟩ := a
    obtain ⟨u,k,g⟩ := yu_converse e (fun s : SR b r => no ⟨r,hr,s⟩)
    apply content_zero_of_omission k
    intro y hy m
    exact g (miller_yu m (physicalTapeReducesTo_trans hr.1 hy.2) h)
  exact content_zero_of_omission e (fun r hr h => a ⟨r,hr,h⟩)

theorem representatives (e : Red (jump emptyTape) b)
    (h : ∃ r ∈ degree x, SR b r) :
    (∃ r ∈ degree x, MLR r) ∧ ∀ r ∈ degree x, MLR r → SR b r := by
  obtain ⟨y,hy,p⟩ := h
  refine ⟨⟨y,hy,p.relative e⟩,fun r hr m => (yu e).mpr ?_⟩
  intro u v
  exact miller_yu (p.relative v) (physicalTapeReducesTo_trans hr.1 hy.2) m

/-- InvariantChoice, §8.11.2, Content of a degree (inv:l:schnorr). -/
theorem printed_content_of_degree_8_11_2 (b x : Tape)
    (e : physicalTapeReducesTo (jump emptyTape) b) :
    (s_b b (degree x) = 1 ↔ ∃ r ∈ degree x, SR b r) ∧
    ((¬ ∃ r ∈ degree x, SR b r) → s_b b (degree x) = 0) ∧
    ((∃ r ∈ degree x, SR b r) →
      (∃ r ∈ degree x, MLR r) ∧ ∀ r ∈ degree x, MLR r → SR b r) := by
  refine ⟨⟨?_,?_⟩,omissions e,representatives e⟩
  · intro one
    by_contra no
    exact zero_ne_one ((omissions e no).symm.trans one)
  · rintro ⟨r,hr,h⟩
    exact positive hr h

end

end Content8112

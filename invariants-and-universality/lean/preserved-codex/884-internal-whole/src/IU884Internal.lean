import Mathlib.ModelTheory.Definability

/-!
# §8.8.4. Internal statement and partial transfer

Pinned print InvariantChoice.tex L41–63, L810–815, L1177, L1257–1273.
The statement is Whole M. The final declaration internal_consumer_8_8_4
is a conditional result, not the lemma. Its three unresolved inputs are
MeasureSelector, ColumnComparison and PieceRegularity.
Only Mathlib is imported. All objects discussed below are in a structure
for pure first-order membership, even if its omega is externally ill-founded.
-/

/-! ## Membership -/

/-!
Membership structures for §8.8.4.  No external well-foundedness, transitivity,
standard natural numbers, choice or satisfaction predicate is assumed in M.
Free parameters are elements of the structure.  Both schemas use Realize
in the language whose only symbol is membership.
-/
namespace InvariantsUniversality.Internal884
open FirstOrder FirstOrder.Language
universe u

inductive Relation : ℕ → Type where
  | mem : Relation 2

def lang : Language := ⟨fun _ => Empty, Relation⟩

variable {M : Type u} [lang.Structure M]
def belongs (x y : M) : Prop := Structure.RelMap (L := lang) Relation.mem ![x,y]
scoped infix:50 " ∈ₘ " => belongs

/-- A formula with arbitrary parameters and the indicated free variables. -/
def FO {ι : Type} (p : (ι → M) → Prop) : Prop :=
  ∃ φ : lang.Formula (M ⊕ ι), ∀ e, φ.Realize (Sum.elim id e) ↔ p e

inductive Arg {ι : Type} : ((ι → M) → M) → Prop
  | const (a : M) : Arg (fun _ => a)
  | read (i : ι) : Arg (fun e => e i)

namespace FO
variable {ι : Type} {p q : (ι → M) → Prop} {x y : (ι → M) → M}

theorem mem (hx : Arg x) (hy : Arg y) : FO (fun e => x e ∈ₘ y e) := by
  let r : lang.Relations 2 := Relation.mem
  cases hx with
  | const a =>
    cases hy with
    | const b => exact ⟨r.formula₂ (.var (.inl a)) (.var (.inl b)), fun _ => Formula.realize_rel₂⟩
    | read j => exact ⟨r.formula₂ (.var (.inl a)) (.var (.inr j)), fun _ => Formula.realize_rel₂⟩
  | read i =>
    cases hy with
    | const b => exact ⟨r.formula₂ (.var (.inr i)) (.var (.inl b)), fun _ => Formula.realize_rel₂⟩
    | read j => exact ⟨r.formula₂ (.var (.inr i)) (.var (.inr j)), fun _ => Formula.realize_rel₂⟩

theorem eq (hx : Arg x) (hy : Arg y) : FO (fun e => x e = y e) := by
  cases hx with
  | const a =>
    cases hy with
    | const b => exact ⟨Term.equal (.var (.inl a)) (.var (.inl b)), fun _ => Iff.rfl⟩
    | read j => exact ⟨Term.equal (.var (.inl a)) (.var (.inr j)), fun _ => Iff.rfl⟩
  | read i =>
    cases hy with
    | const b => exact ⟨Term.equal (.var (.inr i)) (.var (.inl b)), fun _ => Iff.rfl⟩
    | read j => exact ⟨Term.equal (.var (.inr i)) (.var (.inr j)), fun _ => Iff.rfl⟩

theorem and (h : FO p) (k : FO q) : FO (fun e => p e ∧ q e) := by
  obtain ⟨f,h⟩ := h
  obtain ⟨g,k⟩ := k
  exact ⟨f ⊓ g, fun e => Formula.realize_inf.trans (and_congr (h e) (k e))⟩

theorem or (h : FO p) (k : FO q) : FO (fun e => p e ∨ q e) := by
  obtain ⟨f,h⟩ := h
  obtain ⟨g,k⟩ := k
  exact ⟨f ⊔ g, fun e => Formula.realize_sup.trans (or_congr (h e) (k e))⟩

theorem imp (h : FO p) (k : FO q) : FO (fun e => p e → q e) := by
  obtain ⟨f,h⟩ := h
  obtain ⟨g,k⟩ := k
  exact ⟨f.imp g, fun e => Formula.realize_imp.trans (imp_congr (h e) (k e))⟩

theorem neg (h : FO p) : FO (fun e => ¬p e) := by
  obtain ⟨f,h⟩ := h
  exact ⟨f.not, fun e => Formula.realize_not.trans (not_congr (h e))⟩

theorem iff (h : FO p) (k : FO q) : FO (fun e => p e ↔ q e) := by
  obtain ⟨f,h⟩ := h
  obtain ⟨g,k⟩ := k
  exact ⟨f.iff g, fun e => Formula.realize_iff.trans (iff_congr (h e) (k e))⟩

abbrev liftEnv (e : ι ⊕ Unit → M) (i : ι) := e (.inl i)
abbrev last (e : ι ⊕ Unit → M) := e (.inr ())
theorem ex {b : (ι → M) → M → Prop}
    (h : FO (fun e => b (liftEnv e) (last e))) : FO (fun e => ∃ x, b e x) := by
  obtain ⟨f,h⟩ := h
  refine ⟨Formula.iExs Unit (f.relabel (Equiv.sumAssoc M ι Unit).symm), fun e => ?_⟩
  rw [Formula.realize_iExs]
  have aux (v : Unit → M) : (f.relabel (Equiv.sumAssoc M ι Unit).symm).Realize
      (Sum.elim (Sum.elim id e) v) ↔ b e (v ()) := by
    rw [Formula.realize_relabel]
    have he : Sum.elim (Sum.elim id e) v ∘ (Equiv.sumAssoc M ι Unit).symm =
        Sum.elim id (Sum.elim e v) := by
      funext z
      rcases z with x|x|x <;> rfl
    rw [he]
    exact h (Sum.elim e v)
  exact ⟨fun ⟨v,hv⟩ => ⟨v (), (aux v).mp hv⟩,
    fun ⟨x,hx⟩ => ⟨fun _ => x, (aux _).mpr hx⟩⟩

theorem all {b : (ι → M) → M → Prop}
    (h : FO (fun e => b (liftEnv e) (last e))) : FO (fun e => ∀ x, b e x) := by
  have hn := neg (ex (b := fun e x => ¬b e x) (neg h))
  simpa only [not_exists, not_not] using hn
end FO

macro "iu884_formula" : tactic => `(tactic|
  repeat' first | apply FO.and | apply FO.or | apply FO.neg | apply FO.iff | apply FO.imp
                | apply FO.ex | apply FO.all | apply FO.mem | apply FO.eq
                | apply Arg.read | apply Arg.const)

def Sub (x y : M) := ∀ z, z ∈ₘ x → z ∈ₘ y
def IsSucc (x y : M) := ∀ z, z ∈ₘ y ↔ z ∈ₘ x ∨ z = x

/-- ZF. The five distinguished operations are definitional extensions.
The infinity witness is the least inductive set. The separation and
replacement schemes are over all formulas with parameters. -/
class ZF (M : Type u) [lang.Structure M] where
  empty : M
  pair : M → M → M
  join : M → M
  power : M → M
  omega : M
  ext : ∀ {x y : M}, (∀ z, z ∈ₘ x ↔ z ∈ₘ y) → x = y
  zero : ∀ x, ¬x ∈ₘ empty
  pair_spec : ∀ {x y z}, z ∈ₘ pair x y ↔ z = x ∨ z = y
  join_spec : ∀ {x z}, z ∈ₘ join x ↔ ∃ y, y ∈ₘ x ∧ z ∈ₘ y
  power_spec : ∀ {x z}, z ∈ₘ power x ↔ Sub z x
  infinity : empty ∈ₘ omega ∧ (∀ x y, x ∈ₘ omega → IsSucc x y → y ∈ₘ omega) ∧
    ∀ a, empty ∈ₘ a → (∀ x y, x ∈ₘ a → IsSucc x y → y ∈ₘ a) → Sub omega a
  foundation : ∀ x, x ≠ empty → ∃ y, y ∈ₘ x ∧ ∀ z, z ∈ₘ y → ¬z ∈ₘ x
  separation : ∀ (a : M) (p : M → Prop), FO (fun e : Unit → M => p (e ())) →
    ∃ b, ∀ x, x ∈ₘ b ↔ x ∈ₘ a ∧ p x
  replacement : ∀ (a : M) (p : M → M → Prop),
    FO (fun e : Bool → M => p (e false) (e true)) →
    (∀ x, x ∈ₘ a → ∃! y, p x y) →
    ∃ b, ∀ y, y ∈ₘ b ↔ ∃ x, x ∈ₘ a ∧ p x y

variable [ZF M]
open ZF
scoped notation "ωₘ" => ZF.omega
scoped notation "∅ₘ" => ZF.empty

def succ (x : M) := join (pair x (pair x x))
theorem mem_succ (x : M) : IsSucc x (succ x) := by
  intro z
  rw [succ, join_spec]
  constructor
  · rintro ⟨y, hy, hz⟩
    rcases pair_spec.mp hy with rfl|rfl
    · exact .inl hz
    · exact .inr ((pair_spec.mp hz).elim id id)
  · rintro (h|h)
    · exact ⟨x,pair_spec.mpr (.inl rfl),h⟩
    · exact ⟨pair x x, pair_spec.mpr (.inr rfl), pair_spec.mpr (.inl h)⟩

theorem mem_irrefl (x : M) : ¬x ∈ₘ x := by
  intro hx
  obtain ⟨z,hz,k⟩ := foundation (pair x x) (fun he =>
    zero x (he ▸ (pair_spec.mpr (.inl rfl) : x ∈ₘ pair x x)))
  have e : z = x := (pair_spec.mp hz).elim id id
  subst z
  exact k x hx hz

omit [ZF M] in
theorem sub_self (x : M) : Sub x x := fun _ h => h
omit [ZF M] in
theorem sub_trans {x y z : M} (h : Sub x y) (k : Sub y z) : Sub x z :=
  fun a ha => k _ (h a ha)
theorem sub_antisymm {x y : M} (h : Sub x y) (k : Sub y x) : x = y :=
  ZF.ext fun a => ⟨h a,k a⟩
theorem empty_sub (x : M) : Sub ∅ₘ x := fun z hz => (zero z hz).elim
theorem zero_nat : (∅ₘ : M) ∈ₘ ωₘ := infinity.1
theorem next_nat {x : M} (hx : x ∈ₘ ωₘ) : succ x ∈ₘ ωₘ :=
  infinity.2.1 x _ hx (mem_succ x)

/-- Induction only for internal formulas, including nonstandard stages. -/
theorem omega_induction (p : M → Prop) (hp : FO (fun e : Unit → M => p (e ())))
    (h0 : p ∅ₘ) (hs : ∀ x, x ∈ₘ ωₘ → p x → p (succ x)) :
    ∀ x, x ∈ₘ ωₘ → p x := by
  obtain ⟨a,ha⟩ := separation ωₘ p hp
  have h := infinity.2.2 a ((ha _).mpr ⟨zero_nat, h0⟩)
  have hc : ∀ x y, x ∈ₘ a → IsSucc x y → y ∈ₘ a := by
    intro x y hx hxy
    have e : y = succ x := ZF.ext fun z => (hxy z).trans (mem_succ x z).symm
    subst y
    obtain ⟨hn,hp'⟩ := (ha _).mp hx
    exact (ha _).mpr ⟨next_nat hn,hs x hn hp'⟩
  exact fun x hx => ((ha x).mp (h hc x hx)).2

theorem nat_sub : ∀ x : M, x ∈ₘ ωₘ → Sub x ωₘ := by
  refine omega_induction (fun x : M => Sub x ωₘ) (by iu884_formula) (empty_sub _) ?_
  intro x hx ih z hz
  rcases (mem_succ x z).mp hz with h|rfl
  · exact ih _ h
  · exact hx

theorem nat_trans : ∀ x : M, x ∈ₘ ωₘ → ∀ y, y ∈ₘ x → Sub y x := by
  refine omega_induction (fun x : M => ∀ y, y ∈ₘ x → Sub y x) (by iu884_formula)
    (fun y h => (zero y h).elim) ?_
  intro x _ ih y hy z hz
  apply (mem_succ x z).mpr
  rcases (mem_succ x y).mp hy with h|rfl
  · exact .inl (ih _ h _ hz)
  · exact .inl hz

theorem nat_cases : ∀ x : M, x ∈ₘ ωₘ → x = ∅ₘ ∨ ∃ y, y ∈ₘ ωₘ ∧ IsSucc y x := by
  refine omega_induction (fun x : M => x = ∅ₘ ∨ ∃ y, y ∈ₘ ωₘ ∧ IsSucc y x)
    (by iu884_formula) (.inl rfl) (fun x hx _ => .inr ⟨x,hx,mem_succ x⟩)

theorem nat_succ_le : ∀ x : M, x ∈ₘ ωₘ → ∀ y, y ∈ₘ x → Sub (succ y) x := by
  intro x hx y hy z hz
  rcases (mem_succ y z).mp hz with h|rfl
  · exact nat_trans x hx _ hy _ h
  · exact hy

theorem nat_top : ∀ x : M, x ∈ₘ ωₘ → ∀ y, y ∈ₘ x → y = ∅ₘ ∨ ∅ₘ ∈ₘ y := by
  suffices h : ∀ y : M, y ∈ₘ ωₘ → y = ∅ₘ ∨ ∅ₘ ∈ₘ y from
    fun x hx y hy => h y (nat_sub x hx y hy)
  refine omega_induction (fun y : M => y = ∅ₘ ∨ ∅ₘ ∈ₘ y) (by iu884_formula) (.inl rfl) ?_
  intro y _ ih
  exact .inr ((mem_succ y _).mpr (ih.elim (fun e => .inr e.symm) Or.inl))

theorem succ_before (x : M) :
    ∀ y : M, y ∈ₘ ωₘ → x ∈ₘ y → succ x ∈ₘ y ∨ succ x = y := by
  refine omega_induction (fun y : M => x ∈ₘ y → succ x ∈ₘ y ∨ succ x = y)
    (by iu884_formula) (fun h => (zero x h).elim) ?_
  intro y _ ih hx
  rcases (mem_succ _ _).mp hx with h|rfl
  · exact .inl ((mem_succ _ _).mpr (ih h))
  · exact .inr rfl

theorem nat_compare (a : M) (ha : a ∈ₘ ωₘ) :
    ∀ b : M, b ∈ₘ ωₘ → a ∈ₘ b ∨ a = b ∨ b ∈ₘ a := by
  refine omega_induction (fun b : M => a ∈ₘ b ∨ a = b ∨ b ∈ₘ a) (by iu884_formula)
    (.inr (nat_top (succ a) (next_nat ha) a ((mem_succ _ _).mpr (.inr rfl)))) ?_
  intro b _ ih
  rcases ih with h|h|h
  · exact .inl ((mem_succ _ _).mpr (.inl h))
  · exact .inl ((mem_succ _ _).mpr (.inr h))
  · exact .inr ((succ_before b a ha h).elim Or.inr (fun e => .inl e.symm))

theorem nat_le {a b : M} (ha : a ∈ₘ ωₘ) (hb : b ∈ₘ ωₘ) :
    Sub a b ↔ ¬b ∈ₘ a := by
  refine ⟨fun h k => mem_irrefl b (h _ k), fun h => ?_⟩
  rcases nat_compare a ha b hb with k|rfl|k
  · exact nat_trans _ hb _ k
  · exact sub_self _
  · exact (h k).elim

def IsPair (x y p : M) := ∀ z, z ∈ₘ p ↔ z = x ∨ z = y
def IsOP (x y p : M) := ∃ a b, IsPair x x a ∧ IsPair x y b ∧ IsPair a b p
def op (x y : M) : M := pair (pair x x) (pair x y)
theorem op_spec {x y p : M} : IsOP x y p ↔ p = op x y := by
  constructor
  · rintro ⟨a,b,h,k,l⟩
    have ha : a = pair x x := ZF.ext fun z => (h z).trans pair_spec.symm
    have hb : b = pair x y := ZF.ext fun z => (k z).trans pair_spec.symm
    subst a b
    exact ZF.ext fun z => (l z).trans pair_spec.symm
  · rintro rfl
    exact ⟨_,_,fun _ => pair_spec,fun _ => pair_spec,fun _ => pair_spec⟩

theorem op_inj {x y a b : M} (h : op x y = op a b) : x = a ∧ y = b := by
  have fst (x y z : M) : (∀ p, p ∈ₘ op x y → z ∈ₘ p) ↔ z = x := by
    constructor
    · intro k
      have q := pair_spec.mp (k (pair x x) (pair_spec.mpr (.inl rfl)))
      exact q.elim id id
    · rintro rfl p hp
      rcases pair_spec.mp hp with rfl | rfl <;> exact pair_spec.mpr (.inl rfl)
  have both (x y z : M) : z ∈ₘ join (op x y) ↔ z = x ∨ z = y := by
    rw [join_spec]
    constructor
    · rintro ⟨p,hp,k⟩
      rcases pair_spec.mp hp with rfl|rfl
      · exact .inl ((pair_spec.mp k).elim id id)
      · exact pair_spec.mp k
    · exact fun hz => ⟨pair x y,pair_spec.mpr (.inr rfl),pair_spec.mpr hz⟩
  have e : x = a := (fst a b x).mp (h ▸ ((fst x y x).mpr rfl))
  subst a
  have h₁ : y = x ∨ y = b := (both x b y).mp (h ▸ ((both x y y).mpr (.inr rfl)))
  have h₂ : b = x ∨ b = y := (both x y b).mp (h.symm ▸ ((both x b b).mpr (.inr rfl)))
  exact ⟨rfl, h₁.elim (fun hy => h₂.elim (fun hb => hy.trans hb.symm) Eq.symm) id⟩

def IsProd (a b c : M) := ∀ p, p ∈ₘ c ↔ ∃ x y, x ∈ₘ a ∧ y ∈ₘ b ∧ IsOP x y p
theorem prod_exists (a b : M) : ∃ c, IsProd a b c := by
  let s := join (pair a b)
  have ha : Sub a s := fun _ h => join_spec.mpr ⟨a,pair_spec.mpr (.inl rfl),h⟩
  have hb : Sub b s := fun _ h => join_spec.mpr ⟨b,pair_spec.mpr (.inr rfl),h⟩
  obtain ⟨c,hc⟩ := separation (power (power s))
    (fun p => ∃ x y, x ∈ₘ a ∧ y ∈ₘ b ∧ IsOP x y p) (by iu884_formula)
  refine ⟨c, fun p => (hc p).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨x,y,hx,hy,h⟩
  rw [op_spec.mp h]
  refine power_spec.mpr fun t ht => power_spec.mpr fun z hz => ?_
  rcases pair_spec.mp ht with rfl|rfl
  · rcases pair_spec.mp hz with rfl|rfl <;> exact ha _ hx
  · rcases pair_spec.mp hz with rfl|rfl
    · exact ha _ hx
    · exact hb _ hy

noncomputable def prod (a b : M) := (prod_exists a b).choose
theorem prod_spec (a b : M) : IsProd a b (prod a b) := (prod_exists a b).choose_spec
theorem op_mem {x y a b : M} : op x y ∈ₘ prod a b ↔ x ∈ₘ a ∧ y ∈ₘ b := by
  rw [prod_spec a b _]
  constructor
  · rintro ⟨u,v,hu,hv,h⟩
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp h)
    exact ⟨hu,hv⟩
  · exact fun h => ⟨x,y,h.1,h.2,op_spec.mpr rfl⟩

theorem prod_elim {p a b : M} (hp : p ∈ₘ prod a b) :
    ∃ x y, x ∈ₘ a ∧ y ∈ₘ b ∧ p = op x y := by
  obtain ⟨x,y,hx,hy,h⟩ := (prod_spec _ _ _).mp hp
  exact ⟨x,y,hx,hy,op_spec.mp h⟩

end InvariantsUniversality.Internal884

/-! ## Arena -/

/-!
A semantic statement of InvariantChoice.tex, lines 41–63, 810–815,
1177 and 1257–1273. Each quantified graph, subset and sequence is an
element of M. Binary tapes are characteristic sets. A degree and an E0
class are their full sets of representatives in the sense of M.
-/

namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M]

def edge (f x y : M) := ∃ p, p ∈ₘ f ∧ IsOP x y p
def Functional (f : M) := ∀ x y z, edge f x y → edge f x z → y = z
def Graph (f a : M) (B : M → Prop) :=
  (∀ p, p ∈ₘ f → ∃ x y, x ∈ₘ a ∧ B y ∧ IsOP x y p) ∧
  (∀ x, x ∈ₘ a → ∃ y, edge f x y) ∧ Functional f
def MapOn (f a b : M) := Graph f a (fun y => y ∈ₘ b)
def Embeds (a b : M) := ∃ f, MapOn f a b ∧ ∀ x y z, edge f x z → edge f y z → x = y
def Bijection (f a b : M) := MapOn f a b ∧
  (∀ x y z, edge f x z → edge f y z → x = y) ∧ ∀ z, z ∈ₘ b → ∃ x, edge f x z

variable [ZF M]
theorem edge_iff {x y f : M} : edge f x y ↔ op x y ∈ₘ f := by
  constructor
  · rintro ⟨p,hp,h⟩
    exact op_spec.mp h ▸ hp
  · exact fun h => ⟨_,h,op_spec.mpr rfl⟩
theorem Graph.typed {x y f a : M} {B : M → Prop} (g : Graph f a B)
    (h : edge f x y) : x ∈ₘ a ∧ B y := by
  obtain ⟨u,v,hu,hv,e⟩ := g.1 _ (edge_iff.mp h)
  obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp e)
  exact ⟨hu,hv⟩

/-- Numerals in M are finite ordinals of M. -/
def num : ℕ → M
  | 0 => ∅ₘ
  | n+1 => succ (num n)
theorem num_nat (n : ℕ) : (num n : M) ∈ₘ ωₘ := by
  induction n with
  | zero => exact zero_nat
  | succ _ ih => exact next_nat ih

def Initial (I : M) := I = ωₘ ∨ I ∈ₘ ωₘ
def FiniteM (a : M) := ∃ n f, n ∈ₘ ωₘ ∧ Bijection f n a
def Tape (x : M) := Sub x ωₘ
def TapeList (I a : M) := Graph a I Tape
def Tail (x y n : M) := ∀ m, m ∈ₘ ωₘ → ¬m ∈ₘ n → (m ∈ₘ x ↔ m ∈ₘ y)
def EZero (x y : M) := ∃ n, n ∈ₘ ωₘ ∧ Tail x y n
def EClass (x c : M) := ∀ y, y ∈ₘ c ↔ Tape y ∧ EZero x y
def Target (c : M) := ∃ x, Tape x ∧ EClass x c

/-! Natural-move AD in M. A history at stage n is a graph on n.
The current move is appended at the end, so turn parity alternates on
the actual internal sequence. A strategy specifies moves at every history,
with the values on the unused parity immaterial. -/

def Even (n : M) := ∃ t, Sub t ωₘ ∧ ∅ₘ ∈ₘ t ∧
  (∀ i j, i ∈ₘ ωₘ → IsSucc i j → (j ∈ₘ t ↔ ¬i ∈ₘ t)) ∧ n ∈ₘ t
def History (h : M) := ∃ n, n ∈ₘ ωₘ ∧ MapOn h n ωₘ
def Strategy (s : M) := (∀ p, p ∈ₘ s → ∃ h m, History h ∧ m ∈ₘ ωₘ ∧ IsOP h m p) ∧
  (∀ h, History h → ∃ m, edge s h m) ∧ Functional s
def Follows (b : Prop) (s r : M) :=
  ∀ n, n ∈ₘ ωₘ → (Even n ↔ b) →
    ∀ h m, MapOn h n ωₘ → Sub h r → edge s h m → edge r n m
def Wins (b : Prop) (A s : M) :=
  Strategy s ∧ ∀ r, MapOn r ωₘ ωₘ → Follows b s r → (r ∈ₘ A ↔ b)
def AD (M : Type u) [lang.Structure M] [ZF M] : Prop :=
  ∀ A : M, (∀ r, r ∈ₘ A → MapOn r ωₘ ωₘ) →
    (∃ s, Wins True A s) ∨ (∃ s, Wins False A s)

/-! Oracle register programs. The program is an internal finite graph
on the labels below l, with instructions (tag,register,yes,no).
0 and 1 halt with the corresponding bit. 2 increments then branches
to yes. 3 decrements a nonzero register and branches to yes, and branches
to no on zero. 4 tests the oracle at the register value. All registers
other than the input start at zero. A trace is an actual internal finite
function on a successor ordinal. -/
def Instruction (v : M) :=
  ∃ t i y n a b, t ∈ₘ num 5 ∧ i ∈ₘ ωₘ ∧ y ∈ₘ ωₘ ∧ n ∈ₘ ωₘ ∧
    IsOP y n a ∧ IsOP i a b ∧ IsOP t b v
def Program (p : M) := ∃ l, l ∈ₘ ωₘ ∧ Graph p l Instruction
def CodeAt (p l t i y n : M) := ∃ v a b, edge p l v ∧ IsOP t b v ∧
  IsOP i a b ∧ IsOP y n a
def Config (c : M) := ∃ l r, l ∈ₘ ωₘ ∧ MapOn r ωₘ ωₘ ∧ IsOP l r c
def Change (r s i v : M) := edge s i v ∧
  ∀ j w, j ≠ i → edge r j w → edge s j w
def Step (p x c d : M) :=
  ∃ l r l' s t i y n v, IsOP l r c ∧ IsOP l' s d ∧ CodeAt p l t i y n ∧ edge r i v ∧
    ((t = num 2 ∧ l' = y ∧ ∃ w, IsSucc v w ∧ Change r s i w) ∨
     (t = num 3 ∧ ((v = ∅ₘ ∧ l' = n ∧ s = r) ∨
       (l' = y ∧ ∃ w, IsSucc w v ∧ Change r s i w))) ∨
     (t = num 4 ∧ s = r ∧ ((v ∈ₘ x ∧ l' = y) ∨ (¬v ∈ₘ x ∧ l' = n))))
def Runs (p x i b : M) :=
  ∃ k j f, k ∈ₘ ωₘ ∧ IsSucc k j ∧ Graph f j Config ∧
    (∃ c r, edge f ∅ₘ c ∧ IsOP ∅ₘ r c ∧ edge r ∅ₘ i ∧
      ∀ a, a ∈ₘ ωₘ → a ≠ ∅ₘ → edge r a ∅ₘ) ∧
    (∀ m n c d, m ∈ₘ k → IsSucc m n → edge f m c → edge f n d → Step p x c d) ∧
    (∃ c l r a y n, edge f k c ∧ IsOP l r c ∧ CodeAt p l b a y n)
def Computes (x y : M) :=
  ∃ p, Program p ∧ ∀ i, i ∈ₘ ωₘ →
    (i ∈ₘ y ∧ Runs p x i (num 1)) ∨ (¬i ∈ₘ y ∧ Runs p x i ∅ₘ)
def DegreeOf (x d : M) :=
  ∀ y, y ∈ₘ d ↔ Tape y ∧ Computes x y ∧ Computes y x
def Degree (d : M) := ∃ x, Tape x ∧ DegreeOf x d
def DegreeTuple (I d : M) := Graph d I Degree
def ArbitraryMap (I F : M) :=
  (∀ p, p ∈ₘ F → ∃ d q, DegreeTuple I d ∧ Target q ∧ IsOP d q p) ∧
  (∀ d, DegreeTuple I d → ∃ q, edge F d q) ∧ Functional F

/-- The graph of n ↦ 2n, by internal recursion. -/
def Double (n y : M) := ∃ d, MapOn d ωₘ ωₘ ∧ edge d ∅ₘ ∅ₘ ∧ edge d n y ∧
  ∀ i j t, i ∈ₘ ωₘ → IsSucc i j → edge d i t → ∃ u v, IsSucc t u ∧ IsSucc u v ∧ edge d j v
def Interleave (a z x : M) := Tape x ∧ ∀ i, i ∈ₘ ωₘ →
  ∃ j k, Double i j ∧ IsSucc j k ∧ (j ∈ₘ x ↔ i ∈ₘ a) ∧ (k ∈ₘ x ↔ i ∈ₘ z)
def Row (z i r : M) := Tape r ∧ ∀ n, n ∈ₘ ωₘ → (n ∈ₘ r ↔ edge z i n)
def Sample (I a z d : M) := DegreeTuple I d ∧ ∀ i, i ∈ₘ I →
  ∃ t r x y, edge a i t ∧ Row z i r ∧ Interleave t r x ∧ DegreeOf x y ∧ edge d i y
def Value (I a F z q : M) := ∃ d, Sample I a z d ∧ edge F d q

/-! Fair product probability by its internal rational cuts. The space of
arrays on C is P(C). Finite cylinders may specify any collection of bit
patterns. Their exact masses are |D|/|P(B)|. Inequality v|D| ≤ u|P(B)|
uses an internal injection. The test uses open outer approximations
by every finite cylinder they contain, the usual compact-open definition
of fair outer measure. Only the zero cut of the complement is needed.
No global measurability or regularity of arbitrary subsets is posited. -/
def Restricts (x B r : M) := ∀ i, i ∈ₘ r ↔ i ∈ₘ x ∧ i ∈ₘ B
def OpenBits (C U : M) := Sub U (power C) ∧ ∀ x, x ∈ₘ U →
  ∃ B r, Sub B C ∧ FiniteM B ∧ Restricts x B r ∧
    ∀ y, Sub y C → Restricts y B r → y ∈ₘ U
def CylinderIn (C B D U : M) := ∀ x, Sub x C →
  (∃ r, r ∈ₘ D ∧ Restricts x B r) → x ∈ₘ U
def OpenBound (C U u v : M) := ∀ B D, Sub B C → FiniteM B → Sub D (power B) →
  CylinderIn C B D U → Embeds (prod v D) (prod u (power B))
def OuterAbove (C : M) (P : M → Prop) (u v : M) :=
  ∃ U, OpenBits C U ∧ (∀ x, Sub x C → P x → x ∈ₘ U) ∧ OpenBound C U u v
def FairNull (C : M) (P : M → Prop) :=
  ∀ k, k ∈ₘ ωₘ → OuterAbove C P (num 1) k
def FairAE (C : M) (P : M → Prop) := FairNull C (fun x => ¬ P x)

/-- The full goal. The event E itself must belong to M. -/
def ConstantLaw (I a F : M) :=
  ∃ q E, Target q ∧ Sub E (power (prod I ωₘ)) ∧
    FairAE (prod I ωₘ) (fun z => z ∈ₘ E) ∧ ∀ z, z ∈ₘ E → Value I a F z q

def Whole (M : Type u) [lang.Structure M] [ZF M] :=
  AD M → ∀ I a F : M, Initial I → TapeList I a → ArbitraryMap I F → ConstantLaw I a F

end InvariantsUniversality.Internal884

/-! ## Sets -/

namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]

theorem sep (a : M) (p : M → Prop) (h : FO (fun e : Unit → M => p (e ()))) :
    ∃ b, Sub b a ∧ ∀ x, x ∈ₘ a → (x ∈ₘ b ↔ p x) := by
  obtain ⟨b,hb⟩ := separation a p h
  exact ⟨b,fun x hx => ((hb x).mp hx).1, fun x hx => (hb x).trans (and_iff_right hx)⟩

theorem cut (a b : M) : ∃ r, Restricts a b r :=
  separation a (fun x => x ∈ₘ b) (by iu884_formula)
noncomputable def cap (a b : M) := (cut a b).choose
theorem mem_cap (a b : M) : Restricts a b (cap a b) := (cut _ _).choose_spec

theorem graph_of {a b : M} (p : M → M → Prop)
    (h : FO (fun e : Bool → M => p (e false) (e true)))
    (ht : ∀ x, x ∈ₘ a → ∃ y, y ∈ₘ b ∧ p x y)
    (hu : ∀ x, x ∈ₘ a → ∀ y z, p x y → p x z → y = z) :
    ∃ f, MapOn f a b ∧ ∀ x y, edge f x y ↔ x ∈ₘ a ∧ p x y := by
  have hq : FO (fun e : Bool → M => ∃ y, p (e false) y ∧ IsOP (e false) y (e true)) := by
    apply FO.ex
    apply FO.and
    · obtain ⟨φ,hφ⟩ := h
      let j : M ⊕ Bool → M ⊕ (Bool ⊕ Unit) := Sum.map id
        (fun i => if i then Sum.inr () else Sum.inl false)
      refine ⟨φ.relabel j, fun e => ?_⟩
      rw [FirstOrder.Language.Formula.realize_relabel]
      let v := fun i : Bool => if i then FO.last e else FO.liftEnv e false
      have he : Sum.elim id e ∘ j = Sum.elim id v := by
        funext z
        rcases z with z|(_|_) <;> rfl
      rw [he]
      exact hφ v
    · iu884_formula
  have hex (x : M) (hx : x ∈ₘ a) : ∃! z, ∃ y, p x y ∧ IsOP x y z := by
    obtain ⟨y,_,hy⟩ := ht x hx
    refine ⟨op x y, ⟨y,hy,op_spec.mpr rfl⟩, ?_⟩
    rintro z ⟨v,hv,hz⟩
    rw [op_spec.mp hz,hu x hx v y hv hy]
  obtain ⟨f,hf⟩ := replacement a _ hq hex
  have he (x y : M) : edge f x y ↔ x ∈ₘ a ∧ p x y := by
    rw [edge_iff, hf]
    constructor
    · rintro ⟨u,hu,v,hv,hz⟩
      obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp hz)
      exact ⟨hu,hv⟩
    · exact fun k => ⟨x,k.1,y,k.2,op_spec.mpr rfl⟩
  refine ⟨f,⟨?_,?_,?_⟩,he⟩
  · intro z hz
    obtain ⟨x,hx,y,hy,k⟩ := (hf _).mp hz
    obtain ⟨v,hv,h⟩ := ht x hx
    exact ⟨x,y,hx,(hu x hx v y h hy ▸ hv : y ∈ₘ b),k⟩
  · intro x hx
    obtain ⟨y,_,hy⟩ := ht x hx
    exact ⟨y,(he _ _).mpr ⟨hx,hy⟩⟩
  · intro x y z hy hz
    exact hu x ((he _ _).mp hy).1 y z ((he _ _).mp hy).2 ((he _ _).mp hz).2

theorem no_empty {x : M} (h : Sub x ∅ₘ) : x = ∅ₘ := sub_antisymm h (empty_sub x)
theorem prod_empty (a : M) : prod ∅ₘ a = ∅ₘ := by
  apply no_empty
  intro z hz
  obtain ⟨x,_,hx,_⟩ := prod_elim hz
  exact (zero x hx).elim

theorem emb_empty (a : M) : Embeds ∅ₘ a := by
  have h (x y : M) : ¬edge ∅ₘ x y := fun e => zero _ (edge_iff.mp e)
  exact ⟨∅ₘ,⟨fun z hz => (zero z hz).elim,fun z hz => (zero z hz).elim,
    fun x y _ e => (h x y e).elim⟩,fun x _ z e => (h x z e).elim⟩

theorem null_false (C : M) {p : M → Prop} (h : ∀ x, Sub x C → ¬p x) :
    FairNull C p := by
  intro k _
  refine ⟨∅ₘ,⟨empty_sub _,fun x hx => (zero x hx).elim⟩,
    fun x hx hp => (h x hx hp).elim,?_⟩
  intro B D hb _ hd hu
  have d : D = ∅ₘ := by
    apply no_empty
    intro z hz
    have hs := power_spec.mp (hd _ hz)
    exact hu z (sub_trans hs hb) ⟨z,hz,fun i => ⟨fun hi => ⟨hi,hs i hi⟩,And.left⟩⟩
  have e : prod k D = ∅ₘ := by
    apply no_empty
    intro z hz
    obtain ⟨_,y,_,hy,_⟩ := prod_elim hz
    exact (zero y (d ▸ hy)).elim
  rw [e]
  exact emb_empty _

theorem empty_tuple {d : M} (h : DegreeTuple ∅ₘ d) : d = ∅ₘ := by
  apply no_empty
  intro z hz
  obtain ⟨x,_,hx,_⟩ := h.1 z hz
  exact (zero x hx).elim

/-- The empty arity is the one-point law in every ZF model, even without AD. -/
theorem printed_empty_internal {a F : M} (h : ArbitraryMap ∅ₘ F) : ConstantLaw ∅ₘ a F := by
  have ht : DegreeTuple (∅ₘ : M) ∅ₘ :=
    ⟨fun x hx => (zero x hx).elim, fun x hx => (zero x hx).elim,
      fun _ _ _ e => (zero _ (edge_iff.mp e)).elim⟩
  obtain ⟨q,hq⟩ := h.2.1 _ ht
  obtain ⟨d,y,_,hy,hop⟩ := h.1 _ (edge_iff.mp hq)
  obtain ⟨_,rfl⟩ := op_inj (op_spec.mp hop)
  refine ⟨_,_,hy,sub_self _,null_false _ (fun z hz e => e (power_spec.mpr hz)),?_⟩
  intro z _
  exact ⟨_,⟨ht,fun x hx => (zero x hx).elim⟩,hq⟩

theorem eclass_exists (x : M) : ∃ q, EClass x q := by
  obtain ⟨q,hq⟩ := separation (power ωₘ) (EZero x) (by iu884_formula)
  exact ⟨q,fun y => (hq _).trans (and_congr_left fun _ => power_spec)⟩

theorem eq_of_eclass {x q r : M} (hx : EClass x q) (hr : EClass x r) : q = r :=
  ZF.ext fun y => (hx y).trans (hr y).symm

theorem eclass_trans {x y z : M} (h : EZero x y) (k : EZero y z) : EZero x z := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,k⟩ := k
  rcases nat_compare a ha b hb with h'|rfl|h'
  · exact ⟨b,hb,fun n hn e => (h n hn (fun t => e (nat_trans _ hb _ h' _ t))).trans (k n hn e)⟩
  · exact ⟨a,ha,fun n hn e => (h n hn e).trans (k n hn e)⟩
  · exact ⟨a,ha,fun n hn e => (h n hn e).trans (k n hn (fun t => e (nat_trans _ ha _ h' _ t)))⟩

theorem same_class {x y q : M} (hq : EClass x q) (hy : y ∈ₘ q) :
    EClass y q := by
  have k := ((hq _).mp hy).2
  have k' : EZero y x := by
    obtain ⟨n,hn,h⟩ := k
    exact ⟨n,hn,fun i hi e => (h i hi e).symm⟩
  exact fun z => (hq _).trans (and_congr_right fun _ => ⟨eclass_trans k',eclass_trans k⟩)

end InvariantsUniversality.Internal884

/-! ## Selector -/

/-!
Nominal interface to the measure arm of §8.2.1.  An internal Borel code
has an internal subset of omega for nodes, an internal well-founded
child relation, and cylinder leaves. Other nodes take the complement
of the union of their children. Empty internal nodes are allowed.
A *single* internal sequence of such codes gives all output bits.
-/
namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]

def Tree (D R : M) := Sub D ωₘ ∧ Sub R (prod D D) ∧
  ∀ A, Sub A D → A ≠ ∅ₘ → ∃ x, x ∈ₘ A ∧ ∀ y, y ∈ₘ A → ¬ edge R y x

def NodeCode (c D R L t : M) :=
  c = op D (op R (op L t)) ∧ Tree D R ∧ t ∈ₘ D ∧ Functional L ∧
  ∀ p, p ∈ₘ L → ∃ x n r, x ∈ₘ D ∧ n ∈ₘ ωₘ ∧ Sub r n ∧
    p = op x (op n r) ∧ ∀ y, ¬edge R y x

def Evaluates (c z : M) (b : Prop) :=
  ∃ D R L t v, NodeCode c D R L t ∧ Sub v D ∧ (t ∈ₘ v ↔ b) ∧
  ∀ x, x ∈ₘ D → (x ∈ₘ v ↔
    (∃ n r, edge L x (op n r) ∧ Restricts z n r) ∨
    ((¬∃ p, edge L x p) ∧ ∀ y, edge R y x → ¬y ∈ₘ v))

/-- A total Borel tape map in the model, represented by an omega-indexed
sequence of Borel codes for the preimages of the one-bit events. -/
def Readout (h codes : M) :=
  Graph h (power ωₘ) Tape ∧ Graph codes ωₘ (fun c => ∃ D R L t, NodeCode c D R L t) ∧
  ∀ x y i c, edge h x y → edge codes i c → Evaluates c x (i ∈ₘ y)

/-- The injection enumerates the requested row bits, leaving unused
coordinates, including the spare row, to the packing construction. -/
def Pull (f z x : M) := ∀ i, i ∈ₘ x ↔ ∃ j, edge f i j ∧ j ∈ₘ z
def Decode (I f z x : M) := Pull f z x ∧ Sub x (prod I ωₘ)
def PackedValue (I a F f z q : M) := ∃ x, Decode I f z x ∧ Value I a F x q
def SelectRelation (I a F f z y : M) :=
  Tape z ∧ Tape y ∧ ∃ q, PackedValue I a F f z q ∧ EClass y q
def Lift (I a F f : M) :=
  ∃ h codes E, Readout h codes ∧ Sub E (power ωₘ) ∧ FairAE ωₘ (fun z => z ∈ₘ E) ∧
    ∀ z y, z ∈ₘ E → edge h z y → SelectRelation I a F f z y

/-- Required selector interface, deliberately a proposition with no instance.
Only this total relation on this very model and input law is requested. -/
def MeasureSelector (M : Type u) [lang.Structure M] [ZF M] : Prop :=
  AD M → ∀ I a F f : M, Initial I → TapeList I a → ArbitraryMap I F →
    MapOn f (prod I ωₘ) ωₘ → (∀ i j k, edge f i k → edge f j k → i = j) →
    (∀ z, Tape z → ∃ y, SelectRelation I a F f z y) → Lift I a F f

theorem readout_value {I a F f h E codes : M} (hc : Readout h codes)
    (hl : ∀ z y, z ∈ₘ E → edge h z y → SelectRelation I a F f z y)
    {z : M} (hz : z ∈ₘ E) (ht : Tape z) :
    ∃ y q, edge h z y ∧ Tape y ∧ PackedValue I a F f z q ∧ EClass y q := by
  obtain ⟨y,hy⟩ := hc.1.2.1 z (power_spec.mpr ht)
  obtain ⟨_,t,q,hq,e⟩ := hl z y hz hy
  exact ⟨y,q,hy,t,hq,e⟩

theorem lift_agreement {I a F f h E : M}
    (hl : ∀ z y, z ∈ₘ E → edge h z y → SelectRelation I a F f z y)
    {z w y t : M} (hz : z ∈ₘ E) (hw : w ∈ₘ E)
    (hy : edge h z y) (ht : edge h w t)
    (hi : ∀ p q, PackedValue I a F f z p → PackedValue I a F f w q → p = q) :
    EZero y t := by
  obtain ⟨_,_,p,hp,ep⟩ := hl z y hz hy
  obtain ⟨_,tt,q,hq,eq⟩ := hl w t hw ht
  have e := hi p q hp hq
  subst q
  exact ((ep t).mp ((eq t).mpr ⟨tt,∅ₘ,zero_nat,fun _ _ _ => Iff.rfl⟩)).2

theorem lift_class {I a F f h E q b : M}
    (hl : ∀ z y, z ∈ₘ E → edge h z y → SelectRelation I a F f z y)
    (hq : EClass b q) (tb : Tape b) {z y : M}
    (hz : z ∈ₘ E) (hy : edge h z y) (he : EZero y b) :
    PackedValue I a F f z q := by
  obtain ⟨_,_,p,hp,h⟩ := hl z y hz hy
  have e := eq_of_eclass (same_class h ((h b).mpr ⟨tb,he⟩)) hq
  exact e ▸ hp
end InvariantsUniversality.Internal884

/-! ## Reindex -/

/-! All reindexings, including reindexings of patterns and their
powersets, are internal graphs constructed using first-order replacement.
No use is made of external cardinal computations on internal finite sets. -/
namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {a b c d e f g x y z : M}

def Injection (f a b : M) := MapOn f a b ∧ ∀ i j k, edge f i k → edge f j k → i = j

omit [ZF M] in
theorem Bijection.inj (h : Bijection f a b) : Injection f a b := ⟨h.1,h.2.1⟩

theorem MapOn.val (h : MapOn f a b) (e : edge f x y) : x ∈ₘ a ∧ y ∈ₘ b :=
  Graph.typed (B := fun t => t ∈ₘ b) h e

theorem identity (a : M) : ∃ f, Bijection f a a := by
  obtain ⟨f,h,k⟩ := graph_of (a:=a) (b:=a) (fun x y => x = y)
    (by iu884_formula) (fun x hx => ⟨x,hx,rfl⟩) (fun _ _ _ _ h e => h.symm.trans e)
  exact ⟨f,h,fun _ _ _ e t => ((k _ _).mp e).2.trans ((k _ _).mp t).2.symm,
    fun z hz => ⟨z,(k _ _).mpr ⟨hz,rfl⟩⟩⟩

theorem Bijection.inv (h : Bijection f a b) :
    ∃ g, Bijection g b a ∧ ∀ i j, edge g j i ↔ edge f i j := by
  obtain ⟨g,m,k⟩ := graph_of (a:=b) (b:=a) (fun x y => edge f y x)
    (by iu884_formula) (fun x hx => by
      obtain ⟨y,hy⟩ := h.2.2 x hx
      exact ⟨y,(h.1.val hy).1,hy⟩) (fun _ _ _ _ => h.2.1 _ _ _)
  have l : ∀ i j, edge g j i ↔ edge f i j :=
    fun i j => (k j i).trans (and_iff_right_of_imp fun t => (h.1.val t).2)
  refine ⟨g,⟨m,fun _ _ _ t u => h.1.2.2 _ _ _ ((l _ _).mp t) ((l _ _).mp u),?_⟩,l⟩
  intro i hi
  obtain ⟨j,hj⟩ := h.1.2.1 _ hi
  exact ⟨j,(l _ _).mpr hj⟩

theorem compose (h : Injection f a b) (k : Injection g b c) :
    ∃ l, Injection l a c ∧ ∀ x z, edge l x z ↔ ∃ y, edge f x y ∧ edge g y z := by
  let R := fun x z => ∃ y, edge f x y ∧ edge g y z
  have ht (x : M) (hx : x ∈ₘ a) : ∃ z, z ∈ₘ c ∧ R x z := by
    obtain ⟨y,hy⟩ := h.1.2.1 _ hx
    obtain ⟨z,hz⟩ := k.1.2.1 _ (h.1.val hy).2
    exact ⟨z,(k.1.val hz).2,y,hy,hz⟩
  have hu (x : M) (_ : x ∈ₘ a) (v w : M) (hv : R x v) (hw : R x w) : v = w := by
    obtain ⟨s,hs,hs'⟩ := hv
    obtain ⟨t,ht,ht'⟩ := hw
    obtain rfl := h.1.2.2 x s t hs ht
    exact k.1.2.2 s v w hs' ht'
  obtain ⟨l,hl,he⟩ := graph_of R (by iu884_formula) ht hu
  have q : ∀ x z, edge l x z ↔ R x z := by
    intro x z
    refine (he _ _).trans (and_iff_right_of_imp ?_)
    rintro ⟨y,hy,_⟩
    exact (h.1.val hy).1
  refine ⟨l,⟨hl,?_⟩,q⟩
  intro x y z hx hy
  obtain ⟨u,hu,hu'⟩ := (q x z).mp hx
  obtain ⟨v,hv,hv'⟩ := (q y z).mp hy
  obtain rfl := k.2 u v z hu' hv'
  exact h.2 _ _ _ hu hv

theorem Bijection.then_bij (h : Bijection f a b) (k : Bijection g b c) :
    ∃ l, Bijection l a c := by
  obtain ⟨l,hl,he⟩ := compose h.inj k.inj
  refine ⟨l,hl.1,hl.2,?_⟩
  intro z hz
  obtain ⟨y,hy⟩ := k.2.2 _ hz
  obtain ⟨x,hx⟩ := h.2.2 _ (k.1.val hy).1
  exact ⟨x,(he x z).mpr ⟨y,hx,hy⟩⟩

theorem Embeds.trans (h : Embeds a b) (k : Embeds b c) : Embeds a c := by
  obtain ⟨f,h⟩ := h
  obtain ⟨g,k⟩ := k
  obtain ⟨l,hl,_⟩ := compose (f:=f) (g:=g) h k
  exact ⟨l,hl⟩

omit [ZF M] in
theorem Bijection.emb (h : Bijection f a b) : Embeds a b := ⟨f,h.inj⟩
theorem Bijection.emb_rev (h : Bijection f a b) : Embeds b a := by
  obtain ⟨_,k,_⟩ := h.inv
  exact k.emb

def MapPair (f g p q : M) := ∃ i j s t, IsOP i j p ∧ IsOP s t q ∧ edge f i s ∧ edge g j t
theorem Embeds.mul (h : Embeds a b) (k : Embeds c d) : Embeds (prod a c) (prod b d) := by
  obtain ⟨f,h,h'⟩ := h
  obtain ⟨g,k,k'⟩ := k
  have ht (p : M) (hp : p ∈ₘ prod a c) : ∃ q, q ∈ₘ prod b d ∧ MapPair f g p q := by
    obtain ⟨x,y,hx,hy,rfl⟩ := prod_elim hp
    obtain ⟨s,hs⟩ := h.2.1 x hx
    obtain ⟨t,ht⟩ := k.2.1 y hy
    exact ⟨op s t,op_mem.mpr ⟨(h.val hs).2,(k.val ht).2⟩,x,y,s,t,
      op_spec.mpr rfl,op_spec.mpr rfl,hs,ht⟩
  have hu (p : M) (_ : p ∈ₘ prod a c) (q r : M)
      (hq : MapPair f g p q) (hr : MapPair f g p r) : q = r := by
    obtain ⟨i,j,s,t,hp,hq,hi,hj⟩ := hq
    obtain ⟨i',j',s',t',hp',hr,hi',hj'⟩ := hr
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp hp).symm.trans (op_spec.mp hp'))
    rw [op_spec.mp hq, op_spec.mp hr,h.2.2 _ _ _ hi hi',k.2.2 _ _ _ hj hj']
  obtain ⟨l,m,v⟩ := graph_of (MapPair f g) (by iu884_formula) ht hu
  refine ⟨l,m,?_⟩
  intro p q r hp hq
  obtain ⟨i,j,s,t,hp,hr,hi,hj⟩ := ((v _ _).mp hp).2
  obtain ⟨i',j',s',t',hq,hr',hi',hj'⟩ := ((v _ _).mp hq).2
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp hr).symm.trans (op_spec.mp hr'))
  rw [op_spec.mp hp,op_spec.mp hq,h' _ _ _ hi hi',k' _ _ _ hj hj']

theorem self_emb (a : M) : Embeds a a := by
  obtain ⟨_,h⟩ := identity a
  exact h.emb

def Image (f x y : M) := ∀ j, j ∈ₘ y ↔ ∃ i, i ∈ₘ x ∧ edge f i j

theorem Injection.image (h : Injection f a b) (_hx : Sub x a) :
    ∃ y, Sub y b ∧ Image f x y := by
  obtain ⟨y,hy⟩ := separation b (fun j => ∃ i, i ∈ₘ x ∧ edge f i j) (by iu884_formula)
  refine ⟨y,fun j e => ((hy j).mp e).1,fun j => (hy j).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨_,_,e⟩
  exact (h.1.val e).2

theorem Injection.pull (h : Injection f a b) (y : M) :
    ∃ x, Sub x a ∧ Pull f y x := by
  obtain ⟨x,hx⟩ := separation a (fun i => ∃ j, edge f i j ∧ j ∈ₘ y) (by iu884_formula)
  refine ⟨x,fun i e => ((hx i).mp e).1,fun i => (hx i).trans (and_iff_right_of_imp ?_)⟩
  rintro ⟨_,e,_⟩
  exact (h.1.val e).1

omit [ZF M] in
theorem Injection.read_image (h : Injection f a b) (u : Image f x y) (t : edge f c d) :
    d ∈ₘ y ↔ c ∈ₘ x := by
  rw [u d]
  constructor
  · rintro ⟨i,hi,k⟩
    exact h.2 i c d k t ▸ hi
  · exact fun l => ⟨c,l,t⟩

omit [ZF M] in
theorem Injection.read_pull (h : Injection f a b) (u : Pull f y x) (t : edge f c d) :
    c ∈ₘ x ↔ d ∈ₘ y := by
  rw [u c]
  constructor
  · rintro ⟨j,k,hj⟩
    exact h.1.2.2 c j d k t ▸ hj
  · exact fun l => ⟨d,t,l⟩

theorem Injection.restrict (h : Injection f a b) (hx : Sub x a) (u : Image f x y) :
    ∃ g, Bijection g x y := by
  have ht (i : M) (hi : i ∈ₘ x) : ∃ j, j ∈ₘ y ∧ edge f i j := by
    obtain ⟨j,k⟩ := h.1.2.1 _ (hx _ hi)
    exact ⟨j,(u j).mpr ⟨i,hi,k⟩,k⟩
  obtain ⟨g,m,v⟩ := graph_of (edge f) (by iu884_formula) ht (fun i _ => h.1.2.2 i)
  refine ⟨g,m,fun i j k e t => h.2 i j k ((v _ _).mp e).2 ((v _ _).mp t).2,?_⟩
  intro j hj
  obtain ⟨i,hi,k⟩ := (u j).mp hj
  exact ⟨i,(v i j).mpr ⟨hi,k⟩⟩

theorem Injection.image_injective (h : Injection f a b) (hx : Sub x a) (hy : Sub y a)
    (u : Image f x z) (v : Image f y z) : x = y := by
  apply ZF.ext
  intro i
  constructor
  · intro hi
    obtain ⟨j,k⟩ := h.1.2.1 _ (hx _ hi)
    exact (h.read_image v k).mp ((h.read_image u k).mpr hi)
  · intro hi
    obtain ⟨j,k⟩ := h.1.2.1 _ (hy _ hi)
    exact (h.read_image u k).mp ((h.read_image v k).mpr hi)

theorem Injection.patterns (h : Injection f a b) (hx : Sub x a) (u : Image f x y) :
    ∃ g, Bijection g (power x) (power y) ∧
      ∀ s t, edge g s t ↔ Sub s x ∧ Image f s t := by
  have ht (s : M) (hs : s ∈ₘ power x) : ∃ t, t ∈ₘ power y ∧ Image f s t := by
    obtain ⟨t,_,k⟩ := h.image (sub_trans (power_spec.mp hs) hx)
    refine ⟨t,power_spec.mpr ?_,k⟩
    intro j hj
    obtain ⟨i,hi,v⟩ := (k j).mp hj
    exact (u j).mpr ⟨i,power_spec.mp hs i hi,v⟩
  obtain ⟨g,m,v⟩ := graph_of (Image f) (by iu884_formula) ht
    (fun _ _ _ _ l r => ZF.ext fun j => (l j).trans (r j).symm)
  refine ⟨g,⟨m,?_,?_⟩,fun s t => (v s t).trans (and_congr_left fun _ => power_spec)⟩
  · intro s t r l k
    obtain ⟨ls,lu⟩ := (v _ _).mp l
    obtain ⟨ks,ku⟩ := (v _ _).mp k
    exact h.image_injective (sub_trans (power_spec.mp ls) hx)
      (sub_trans (power_spec.mp ks) hx) lu ku
  · intro t ht
    obtain ⟨s,_,k⟩ := h.pull t
    have hs : Sub s x := by
      intro i hi
      obtain ⟨j,e,hj⟩ := (k i).mp hi
      exact (h.read_image u e).mp (power_spec.mp ht j hj)
    refine ⟨s,(v s t).mpr ⟨power_spec.mpr hs,?_⟩⟩
    intro j
    constructor
    · intro hj
      obtain ⟨i,_,e⟩ := (u j).mp (power_spec.mp ht _ hj)
      exact ⟨i,(h.read_pull k e).mpr hj,e⟩
    · rintro ⟨i,hi,e⟩
      exact (h.read_pull k e).mp hi

end InvariantsUniversality.Internal884

/-! ## Fair -/

/-! Internal cylinder independence and transport of outer-null ideals.
Both comparisons use images of **internal** finite sets and both
directions of internal injections, with no external counting measure. -/
namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {a b c d e f g x y z B D V U J K : M}

omit [ZF M] in
theorem pull_image {x' y' : M} (h : Injection f a b)
    (i : Image f x x') (p : Pull f y' y) (r : Restricts y x z)
    (k : Image f z c) : Restricts y' x' c := by
  intro j
  constructor
  · intro hj
    obtain ⟨l,hl,he⟩ := (k j).mp hj
    obtain ⟨m,n⟩ := (r l).mp hl
    exact ⟨(h.read_pull p he).mp m,(h.read_image i he).mpr n⟩
  · rintro ⟨m,n⟩
    obtain ⟨l,hl,he⟩ := (i j).mp n
    exact (k j).mpr ⟨l,(r l).mpr ⟨(h.read_pull p he).mpr m,hl⟩,he⟩

omit [ZF M] in
theorem image_pull {x' y' : M} (h : Injection f a b) (hx : Sub x a)
    (i : Image f x x') (p : Pull f y' y) (r : Restricts y' x' c)
    (hz : Sub z x) (k : Image f z c) : Restricts y x z := by
  intro j
  by_cases hj : j ∈ₘ x
  · obtain ⟨l,he⟩ := h.1.2.1 _ (hx _ hj)
    rw [← h.read_image k he,h.read_pull p he,r, h.read_image i he]
  · exact iff_of_false (fun t => hj (hz _ t)) (fun t => hj t.2)

def Cyl (B D x : M) := ∃ r, r ∈ₘ D ∧ Restricts x B r
def WeightLE (B D u v : M) := Embeds (prod v D) (prod u (power B))

theorem Bijection.weight {u v : M} (h : Bijection f (power B) (power J))
    (k : Bijection g D K) : WeightLE B D u v ↔ WeightLE J K u v :=
  ⟨fun m => ((self_emb v).mul k.emb_rev).trans (m.trans ((self_emb u).mul h.emb)),
   fun m => ((self_emb v).mul k.emb).trans (m.trans ((self_emb u).mul h.emb_rev))⟩

theorem FiniteM.image (h : Injection f a b) (hx : Sub x a) (u : Image f x y)
    (l : FiniteM x) : FiniteM y := by
  obtain ⟨n,g,hn,hg⟩ := l
  obtain ⟨_,hk⟩ := h.restrict hx u
  obtain ⟨m,hm⟩ := hg.then_bij hk
  exact ⟨n,m,hn,hm⟩

/-- Exact finite-dimensional independence. Pullback to a larger product
uses only the addressed bits. The cylinder has identical upper rational
comparisons, simultaneously for all internal numerators and denominators. -/
theorem cylinder_independence (h : Injection f a b) (hb : Sub B a) (l : FiniteM B)
    (hd : Sub D (power B)) :
    ∃ J K, Sub J b ∧ FiniteM J ∧ Sub K (power J) ∧
      (∀ x y, Pull f y x → (Cyl B D x ↔ Cyl J K y)) ∧
      ∀ u v, WeightLE B D u v ↔ WeightLE J K u v := by
  obtain ⟨J,hj,i⟩ := h.image hb
  obtain ⟨g,hg,w⟩ := h.patterns hb i
  obtain ⟨K,hk,k⟩ := hg.inj.image hd
  obtain ⟨_,m⟩ := hg.inj.restrict hd k
  refine ⟨J,K,hj,FiniteM.image h hb i l,hk,?_,fun _ _ => hg.weight m⟩
  intro x y t
  constructor
  · rintro ⟨r,hr,e⟩
    obtain ⟨s,hs⟩ := hg.1.2.1 _ (hd _ hr)
    exact ⟨s,(k _).mpr ⟨r,hr,hs⟩,pull_image h i t e ((w _ _).mp hs).2⟩
  · rintro ⟨s,hs,e⟩
    obtain ⟨r,hr,he⟩ := (k _).mp hs
    obtain ⟨sub,im⟩ := (w _ _).mp he
    exact ⟨r,hr,image_pull h hb i t e sub im⟩

theorem Bijection.preimage (h : Bijection f a b) (s : Sub y b) :
    ∃ x, Sub x a ∧ Image f x y ∧ Pull f y x := by
  obtain ⟨x,hx,t⟩ := h.inj.pull y
  refine ⟨x,hx,?_,t⟩
  intro j
  constructor
  · intro hj
    obtain ⟨i,hi⟩ := h.2.2 _ (s _ hj)
    exact ⟨i,(h.inj.read_pull t hi).mpr hj,hi⟩
  · rintro ⟨i,hi,he⟩
    exact (h.inj.read_pull t he).mp hi

omit [ZF M] in
theorem Injection.recover (h : Injection f a b) (s : Sub x a)
    (t : Image f x y) : Pull f y x := by
  intro i
  constructor
  · intro hi
    obtain ⟨j,e⟩ := h.1.2.1 _ (s _ hi)
    exact ⟨j,e,(h.read_image t e).mpr hi⟩
  · rintro ⟨j,e,hj⟩
    exact (h.read_image t e).mp hj

theorem Pull.unique (h : Pull f y x) (k : Pull f y z) : x = z :=
  ZF.ext fun i => (h i).trans (k i).symm

theorem Bijection.forward (h : Bijection f a b) (s : Sub y b)
    (t : Pull f y x) : Image f x y := by
  obtain ⟨_,_,k,e⟩ := h.preimage s
  obtain rfl := t.unique e
  exact k

theorem Bijection.finite_preimage (h : Bijection f a b) (s : Sub y b)
    (t : Pull f y x) (l : FiniteM y) : FiniteM x := by
  obtain ⟨g,k,m⟩ := h.inv
  refine FiniteM.image k.inj s ?_ l
  intro i
  rw [t i]
  exact exists_congr fun j => (and_comm.trans (and_congr_right fun _ => (m _ _).symm))

/-- Image of the actual open cover under reindexing of all bits. -/
def OpenTransfer (f a b U V : M) :=
  Sub V (power b) ∧ ∀ x y, Sub x a → Sub y b → Pull f y x → (x ∈ₘ U ↔ y ∈ₘ V)

theorem Bijection.transport_open (h : Bijection f a b) (hu : OpenBits a U) :
    ∃ V, OpenBits b V ∧ OpenTransfer f a b U V := by
  obtain ⟨V,hv,r⟩ := sep (power b) (fun y => ∃ x, x ∈ₘ U ∧ Pull f y x) (by iu884_formula)
  have tr : OpenTransfer f a b U V := by
    refine ⟨hv,?_⟩
    intro x y _ hy e
    rw [r y (power_spec.mpr hy)]
    exact ⟨fun hx => ⟨x,hx,e⟩,fun ⟨_,hx,t⟩ => t.unique e ▸ hx⟩
  refine ⟨V,⟨hv,?_⟩,tr⟩
  intro y hy
  obtain ⟨x,hx,e⟩ := (r y (hv _ hy)).mp hy
  obtain ⟨B,p,hb,l,hp,w⟩ := hu.2 x hx
  obtain ⟨J,hj,i⟩ := h.inj.image hb
  have hs : Sub p B := fun t ht => ((hp t).mp ht).2
  obtain ⟨q,_,k⟩ := h.inj.image (sub_trans hs hb)
  refine ⟨J,q,hj,FiniteM.image h.inj hb i l,pull_image h.inj i e hp k,?_⟩
  intro z hz hz'
  obtain ⟨u,hu,_,hu'⟩ := h.preimage hz
  exact (tr.2 u z hu hz hu').mp (w u hu (image_pull h.inj hb i hu' hz' hs k))

theorem Bijection.transport_bound {n m : M} (h : Bijection f a b)
    (t : OpenTransfer f a b U V) (k : OpenBound a U n m) : OpenBound b V n m := by
  intro J K hj l hk w
  obtain ⟨B,hb,i,u⟩ := h.preimage hj
  obtain ⟨g,hg,v⟩ := h.inj.patterns hb i
  obtain ⟨D,hd,j,_⟩ := hg.preimage hk
  obtain ⟨_,he⟩ := hg.inj.restrict hd j
  apply (hg.weight he).mp
  apply k B D hb (h.finite_preimage hj u l) hd
  rintro x hx ⟨r,hr,e⟩
  obtain ⟨y,hy,im⟩ := h.inj.image hx
  have p := h.inj.recover hx im
  obtain ⟨s,hs⟩ := hg.1.2.1 _ (hd _ hr)
  exact (t.2 _ _ hx hy p).mpr (w y hy ⟨s,(j _).mpr ⟨r,hr,hs⟩,
    pull_image h.inj i p e ((v _ _).mp hs).2⟩)

theorem Bijection.transport_null {P Q : M → Prop} (h : Bijection f a b)
    (t : ∀ x y, Sub x a → Sub y b → Pull f y x → Q y → P x)
    (p : FairNull a P) : FairNull b Q := by
  intro k hk
  obtain ⟨U,hu,r,l⟩ := p k hk
  obtain ⟨V,hv,tr⟩ := h.transport_open hu
  refine ⟨V,hv,?_,h.transport_bound tr l⟩
  intro y hy hq
  obtain ⟨x,hx,_,u⟩ := h.preimage hy
  exact (tr.2 x y hx hy u).mp (r x hx (t x y hx hy u hq))

/-- Reindexing preserves completed measure-one predicates, including
predicates with no externally measurable graph. -/
theorem Bijection.transport_ae {P Q : M → Prop} (h : Bijection f a b)
    (t : ∀ x y, Sub x a → Sub y b → Pull f y x → (P x ↔ Q y)) :
    FairAE a P ↔ FairAE b Q := by
  refine ⟨h.transport_null (fun x y hx hy he => mt (t _ _ hx hy he).mp),?_⟩
  obtain ⟨g,k,v⟩ := h.inv
  apply k.transport_null
  intro y x hy hx he
  have im : Image f x y := fun j => (he j).trans (exists_congr fun i =>
    (and_congr_left fun _ => v _ _).trans and_comm)
  exact mt (t _ _ hx hy (h.inj.recover hx im)).mpr

end InvariantsUniversality.Internal884

/-! ## Recursion -/

/-! Iteration along the model's possibly nonstandard omega. The least
closed graph is an internal subset of the internal product. -/
namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {x y i j s a d f g : M}

theorem successor_mem (x : M) : x ∈ₘ succ x := (mem_succ _ _).mpr (.inr rfl)
theorem succ_ne_zero (x : M) : succ x ≠ ∅ₘ := fun h => zero x (h ▸ successor_mem x)
theorem succ_eq {x y : M} (h : IsSucc x y) : y = succ x :=
  ZF.ext fun z => (h z).trans (mem_succ _ _).symm
theorem succ_inj (h : succ x = succ y) : x = y := by
  have hx : x ∈ₘ succ y := h ▸ successor_mem x
  have hy : y ∈ₘ succ x := h.symm ▸ successor_mem y
  rcases (mem_succ _ _).mp hx with k|k
  · rcases (mem_succ _ _).mp hy with l|l
    · have ne : pair x y ≠ ∅ₘ := fun t =>
        zero x (t ▸ (pair_spec.mpr (.inl rfl) : x ∈ₘ pair x y))
      obtain ⟨z,hz,hz'⟩ := foundation _ ne
      rcases pair_spec.mp hz with rfl|rfl
      · exact (hz' _ l (pair_spec.mpr (.inr rfl))).elim
      · exact (hz' _ k (pair_spec.mpr (.inl rfl))).elim
    · exact l.symm
  · exact k

def ClosedIter (a s f : M) := edge f ∅ₘ a ∧
  ∀ i j x y, i ∈ₘ ωₘ → IsSucc i j → edge f i x → edge s x y → edge f j y
def Iter (a s f : M) := MapOn f ωₘ ωₘ ∧ ClosedIter a s f

theorem Iter.next (hf : Iter a s f) (hi : i ∈ₘ ωₘ) (k : edge f i x)
    (l : edge s x y) : edge f (succ i) y := hf.2.2 i _ x y hi (mem_succ i) k l

theorem iter_exists (ha : a ∈ₘ ωₘ) (hs : MapOn s ωₘ ωₘ) : ∃ f, Iter a s f := by
  obtain ⟨f,sub,h⟩ := sep (prod (ωₘ : M) ωₘ)
    (fun p => ∀ r, ClosedIter a s r → p ∈ₘ r) (by iu884_formula)
  have typed {j z : M} (t : edge f j z) : j ∈ₘ ωₘ ∧ z ∈ₘ ωₘ :=
    op_mem.mp (sub _ (edge_iff.mp t))
  have min {j z : M} (k : edge f j z) {r : M} (hr : ClosedIter a s r) :
      edge r j z := edge_iff.mpr ((h _ (sub _ (edge_iff.mp k))).mp (edge_iff.mp k) r hr)
  have closed : ClosedIter a s f := by
    refine ⟨edge_iff.mpr ((h _ (op_mem.mpr ⟨zero_nat,ha⟩)).mpr
      (fun _ hr => edge_iff.mp hr.1)),?_⟩
    intro i j x y hi hj hx hy
    exact edge_iff.mpr ((h _ (op_mem.mpr ⟨infinity.2.1 _ _ hi hj,(hs.val hy).2⟩)).mpr
      fun _ hr => edge_iff.mp (hr.2 _ _ _ _ hi hj (min hx hr) hy))
  let P := fun j y => (j = ∅ₘ ∧ y = a) ∨
    ∃ i x, i ∈ₘ ωₘ ∧ IsSucc i j ∧ edge f i x ∧ edge s x y
  obtain ⟨r,hr⟩ := separation f (fun p => ∃ j y, IsOP j y p ∧ P j y) (by iu884_formula)
  have cr : ClosedIter a s r := by
    refine ⟨edge_iff.mpr ((hr _).mpr ⟨edge_iff.mp closed.1,_,_,op_spec.mpr rfl,
      .inl ⟨rfl,rfl⟩⟩),?_⟩
    intro i j x y hi hj hx hy
    have k : edge f i x := edge_iff.mpr (((hr _).mp (edge_iff.mp hx)).1)
    exact edge_iff.mpr ((hr _).mpr ⟨edge_iff.mp (closed.2 _ _ _ _ hi hj k hy),_,_,
      op_spec.mpr rfl,.inr ⟨i,x,hi,hj,k,hy⟩⟩)
  have cases' {j y : M} (e : edge f j y) : P j y := by
    obtain ⟨_,l,z,k,t⟩ := (hr _).mp (edge_iff.mp (min e cr))
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp k)
    exact t
  have zstep {y : M} (k : edge f ∅ₘ y) : y = a := by
    rcases cases' k with ⟨_,hy⟩|⟨i,_,_,hi,_⟩
    · exact hy
    · exact (succ_ne_zero i (succ_eq hi).symm).elim
  have back {i y : M} (k : edge f (succ i) y) :
      ∃ x, edge f i x ∧ edge s x y := by
    rcases cases' k with ⟨h,_⟩|⟨j,x,_,hj,hx,hy⟩
    · exact (succ_ne_zero i h).elim
    · obtain rfl := succ_inj (succ_eq hj)
      exact ⟨x,hx,hy⟩
  have uni : ∀ j, j ∈ₘ ωₘ → ∀ x y, edge f j x → edge f j y → x = y := by
    refine omega_induction (fun j => ∀ x y, edge f j x → edge f j y → x = y)
      (by iu884_formula) (fun _ _ u v => (zstep u).trans (zstep v).symm) ?_
    intro i _ ih x y k l
    obtain ⟨u,h₁,h₂⟩ := back k
    obtain ⟨v,h₃,h₄⟩ := back l
    obtain rfl := ih u v h₁ h₃
    exact hs.2.2 _ _ _ h₂ h₄
  refine ⟨f,⟨?_,?_,fun i _ _ k => uni i (typed k).1 _ _ k⟩,closed⟩
  · exact fun p hp => (prod_spec _ _ p).mp (sub _ hp)
  · refine omega_induction (fun j => ∃ y, edge f j y)
      (by iu884_formula) ⟨a,closed.1⟩ ?_
    rintro i hi ⟨x,hx⟩
    obtain ⟨y,hy⟩ := hs.2.1 _ (typed hx).2
    exact ⟨_,closed.2 _ _ _ _ hi (mem_succ _) hx hy⟩

theorem Iter.agree (hf : Iter a s f) (hg : Iter a s g) (hs : MapOn s ωₘ ωₘ) :
    ∀ i, i ∈ₘ ωₘ → ∀ x, edge f i x → edge g i x := by
  refine omega_induction (fun i => ∀ x, edge f i x → edge g i x) (by iu884_formula) ?_ ?_
  · intro x hx
    rw [hf.1.2.2 _ _ _ hx hf.2.1]
    exact hg.2.1
  intro i hi ih y hy
  obtain ⟨x,hx⟩ := hf.1.2.1 _ hi
  obtain ⟨z,hz⟩ := hs.2.1 _ (hf.1.val hx).2
  rw [hf.1.2.2 _ _ _ hy (hf.next hi hx hz)]
  exact hg.next hi (ih x hx) hz

def Doubler (d : M) := MapOn d ωₘ ωₘ ∧ edge d ∅ₘ ∅ₘ ∧
  ∀ i x, edge d i x → edge d (succ i) (succ (succ x))
theorem double_exists : ∃ d : M, Doubler d := by
  have ht (x : M) (hx : x ∈ₘ ωₘ) : ∃ y, y ∈ₘ ωₘ ∧ ∃ z, IsSucc x z ∧ IsSucc z y :=
    ⟨_,next_nat (next_nat hx),_,mem_succ _,mem_succ _⟩
  have hu (x : M) (_ : x ∈ₘ ωₘ) (y z : M) (l : ∃ t, IsSucc x t ∧ IsSucc t y)
      (r : ∃ t, IsSucc x t ∧ IsSucc t z) : y = z := by
    obtain ⟨u,k,m⟩ := l
    obtain ⟨v,p,q⟩ := r
    rw [succ_eq m,succ_eq q,succ_eq k,succ_eq p]
  obtain ⟨s,hs,h⟩ := graph_of _ (by iu884_formula) ht hu
  obtain ⟨d,hd⟩ := iter_exists zero_nat hs
  exact ⟨d,hd.1,hd.2.1,fun i x k => hd.next (hd.1.val k).1 k
    ((h _ _).mpr ⟨(hd.1.val k).2,_,mem_succ _,mem_succ _⟩)⟩

theorem Doubler.value (h : Doubler d) : edge d i x ↔ Double i x := by
  constructor
  · intro e
    refine ⟨d,h.1,h.2.1,e,?_⟩
    intro u v t _ hv ht
    rw [succ_eq hv]
    exact ⟨_,_,mem_succ _,mem_succ _,h.2.2 u t ht⟩
  rintro ⟨g,hg,z,e,l⟩
  suffices k : ∀ j, j ∈ₘ ωₘ → ∀ y, edge g j y → edge d j y from k i (hg.val e).1 x e
  refine omega_induction (fun j => ∀ y, edge g j y → edge d j y) (by iu884_formula) ?_ ?_
  · intro y hy
    rw [hg.2.2 _ _ _ hy z]
    exact h.2.1
  intro j hj ih y hy
  obtain ⟨u,hu⟩ := hg.2.1 _ hj
  obtain ⟨v,w,hv,hw,hw'⟩ := l j _ _ hj (mem_succ _) hu
  rw [hg.2.2 _ _ _ hy hw',succ_eq hw,succ_eq hv]
  exact h.2.2 _ _ (ih _ hu)

end InvariantsUniversality.Internal884

/-! ## Pairing -/

/-! Internal address coding by the disjoint chains 2^i (2n+1).
The proof of uniqueness uses induction over the internal exponent. -/
namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {x y i j s a d f g n m : M}

theorem Doubler.back (h : Doubler d) (t : edge d (succ i) x) :
    ∃ y, edge d i y ∧ x = succ (succ y) := by
  obtain ⟨y,hy⟩ := h.1.2.1 i (nat_sub _ (h.1.val t).1 _ (successor_mem i))
  exact ⟨_,hy,h.1.2.2 _ _ _ t (h.2.2 _ _ hy)⟩

theorem Doubler.inj (h : Doubler d) : Injection d ωₘ ωₘ := by
  have z {i x : M} (u : edge d ∅ₘ x) (v : edge d (succ i) x) : False := by
    obtain ⟨y,_,e⟩ := h.back v
    exact succ_ne_zero _ (e.symm.trans (h.1.2.2 _ _ _ u h.2.1))
  suffices k : ∀ i, i ∈ₘ ωₘ → ∀ j x, edge d i x → edge d j x → i = j from
    ⟨h.1,fun _ _ _ t => k _ (h.1.val t).1 _ _ t⟩
  refine omega_induction (fun i => ∀ j x, edge d i x → edge d j x → i = j)
    (by iu884_formula) ?_ ?_
  · intro j x u v
    rcases nat_cases j (h.1.val v).1 with rfl|⟨l,_,hl⟩
    · rfl
    · rw [succ_eq hl] at v
      exact (z u v).elim
  intro i _ ih j x u v
  rcases nat_cases j (h.1.val v).1 with rfl|⟨l,_,hl⟩
  · exact (z v u).elim
  rw [succ_eq hl] at v ⊢
  obtain ⟨y,hy,ey⟩ := h.back u
  obtain ⟨w,hw,ew⟩ := h.back v
  obtain rfl := succ_inj (succ_inj (ey.symm.trans ew))
  rw [ih _ _ hy hw]

theorem Doubler.odd (h : Doubler d) (u : edge d i x) : ¬edge d j (succ x) := by
  suffices k : ∀ l, l ∈ₘ ωₘ → ∀ z t r, edge d l z → IsSucc z t → ¬edge d r t from
    k _ (h.1.val u).1 _ _ _ u (mem_succ _)
  refine omega_induction
    (fun l => ∀ z t r, edge d l z → IsSucc z t → ¬edge d r t) (by iu884_formula) ?_ ?_
  · intro z t r v ht w
    rw [succ_eq ht,h.1.2.2 _ _ _ v h.2.1] at w
    rcases nat_cases r (h.1.val w).1 with rfl|⟨l,_,hl⟩
    · exact succ_ne_zero _ (h.1.2.2 _ _ _ w h.2.1)
    rw [succ_eq hl] at w
    obtain ⟨_,_,e⟩ := h.back w
    exact succ_ne_zero _ (succ_inj e).symm
  intro l _ ih z t r v ht w
  rw [succ_eq ht] at w
  rcases nat_cases r (h.1.val w).1 with rfl|⟨k,_,hk⟩
  · exact succ_ne_zero _ (h.1.2.2 _ _ _ w h.2.1)
  rw [succ_eq hk] at w
  obtain ⟨q,hq,eq⟩ := h.back v
  obtain ⟨p,hp,ep⟩ := h.back w
  obtain rfl := succ_inj (eq.symm.trans (succ_inj ep))
  exact ih _ _ _ hq (mem_succ _) hp

theorem Doubler.split (h : Doubler d) : ∀ x, x ∈ₘ ωₘ →
    (∃ i, edge d i x) ∨ (∃ i y, edge d i y ∧ IsSucc y x) := by
  refine omega_induction (fun x => (∃ i, edge d i x) ∨ (∃ i y, edge d i y ∧ IsSucc y x))
    (by iu884_formula) (.inl ⟨_,h.2.1⟩) ?_
  rintro x _ (⟨i,hi⟩|⟨i,y,hi,hy⟩)
  · exact .inr ⟨_,_,hi,mem_succ _⟩
  · rw [succ_eq hy]
    exact .inl ⟨_,h.2.2 _ _ hi⟩

def Address (d i n y : M) := ∃ v w t, edge d n v ∧ IsSucc v w ∧ Iter w d t ∧ edge t i y

theorem address_total (h : Doubler d) (hi : i ∈ₘ ωₘ) (hn : n ∈ₘ ωₘ) :
    ∃ y, y ∈ₘ ωₘ ∧ Address d i n y := by
  obtain ⟨v,hv⟩ := h.1.2.1 n hn
  obtain ⟨t,ht⟩ := iter_exists (next_nat (h.1.val hv).2) h.1
  obtain ⟨y,hy⟩ := ht.1.2.1 i hi
  exact ⟨y,(ht.1.val hy).2,v,_,t,hv,mem_succ _,ht,hy⟩

theorem address_unique (h : Doubler d) (k : Address d i n x) (l : Address d i n y) :
    x = y := by
  obtain ⟨v,w,t,hv,hw,ht,hx⟩ := k
  obtain ⟨v',w',t',hv',hw',ht',hy⟩ := l
  obtain rfl := h.1.2.2 _ _ _ hv hv'
  obtain rfl := (succ_eq hw).trans (succ_eq hw').symm
  exact ht'.1.2.2 _ _ _ (ht.agree ht' h.1 _ (ht.1.val hx).1 _ hx) hy

theorem address_zero (l : Address d ∅ₘ n x) : ∃ v, edge d n v ∧ x = succ v := by
  obtain ⟨v,w,t,hv,hw,ht,hx⟩ := l
  exact ⟨v,hv,(ht.1.2.2 _ _ _ hx ht.2.1).trans (succ_eq hw)⟩

theorem address_back (h : Doubler d) (l : Address d (succ i) n x) :
    ∃ y, Address d i n y ∧ edge d y x := by
  obtain ⟨v,w,t,hv,hw,ht,hx⟩ := l
  have hi := nat_sub _ (ht.1.val hx).1 _ (successor_mem _)
  obtain ⟨y,hy⟩ := ht.1.2.1 i hi
  obtain ⟨z,hz⟩ := h.1.2.1 _ (ht.1.val hy).2
  rw [ht.1.2.2 _ _ _ hx (ht.next hi hy hz)]
  exact ⟨y,⟨v,w,t,hv,hw,ht,hy⟩,hz⟩

theorem address_inj (h : Doubler d) (p : Address d i n x) (q : Address d j m x) :
    i = j ∧ n = m := by
  have typed {i n x : M} (l : Address d i n x) : i ∈ₘ ωₘ := by
    obtain ⟨_,_,_,_,_,ht,hx⟩ := l
    exact (ht.1.val hx).1
  have disj {i n m x : M} (u : Address d ∅ₘ n x) (v : Address d (succ i) m x) : False := by
    obtain ⟨_,k,rfl⟩ := address_zero u
    obtain ⟨_,_,l⟩ := address_back h v
    exact h.odd k l
  suffices k : ∀ r, r ∈ₘ ωₘ → ∀ l n m y, Address d r n y → Address d l m y →
      r = l ∧ n = m from k _ (typed p) _ _ _ _ p q
  refine omega_induction (fun r => ∀ l n m y, Address d r n y → Address d l m y →
      r = l ∧ n = m) (by iu884_formula) ?_ ?_
  · intro l n m y u v
    rcases nat_cases _ (typed v) with rfl|⟨k,_,hk⟩
    · obtain ⟨a,ha,ea⟩ := address_zero u
      obtain ⟨b,hb,eb⟩ := address_zero v
      obtain rfl := succ_inj (ea.symm.trans eb)
      exact ⟨rfl,h.inj.2 _ _ _ ha hb⟩
    rw [succ_eq hk] at v
    exact (disj u v).elim
  intro r _ ih l n m y u v
  rcases nat_cases _ (typed v) with rfl|⟨k,_,hk⟩
  · exact (disj v u).elim
  rw [succ_eq hk] at v ⊢
  obtain ⟨a,ha,ea⟩ := address_back h u
  obtain ⟨b,hb,eb⟩ := address_back h v
  obtain rfl := h.inj.2 _ _ _ ea eb
  obtain ⟨e,t⟩ := ih _ _ _ _ ha hb
  exact ⟨congrArg succ e,t⟩

theorem grid_embedding (ha : Sub a ωₘ) : Embeds (prod a ωₘ) ωₘ := by
  obtain ⟨d,h⟩ := double_exists (M:=M)
  let P := fun z y => ∃ i n, IsOP i n z ∧ Address d i n y
  have ht (p : M) (hp : p ∈ₘ prod a ωₘ) : ∃ y, y ∈ₘ ωₘ ∧ P p y := by
    obtain ⟨i,n,hi,hn,rfl⟩ := prod_elim hp
    obtain ⟨y,hy,k⟩ := address_total h (ha i hi) hn
    exact ⟨y,hy,i,n,op_spec.mpr rfl,k⟩
  have hu (p : M) (_ : p ∈ₘ prod a ωₘ) (x y : M) (k : P p x) (l : P p y) : x = y := by
    obtain ⟨i,n,u,hx⟩ := k
    obtain ⟨j,m,v,hy⟩ := l
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp u).symm.trans (op_spec.mp v))
    exact address_unique h hx hy
  obtain ⟨f,hf,w⟩ := graph_of P (by iu884_formula) ht hu
  refine ⟨f,hf,?_⟩
  intro p q z hp hq
  obtain ⟨i,n,u,k⟩ := ((w _ _).mp hp).2
  obtain ⟨j,m,v,l⟩ := ((w _ _).mp hq).2
  obtain ⟨rfl,rfl⟩ := address_inj h k l
  exact (op_spec.mp u).trans (op_spec.mp v).symm

end InvariantsUniversality.Internal884

/-! ## Packing -/

/-! Choice-free Cantor–Bernstein and joint packing. -/
namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {a b c I f g : M}

def Stable (a f g S : M) :=
  (∀ x, x ∈ₘ a → (¬∃ y, edge g y x) → x ∈ₘ S) ∧
    ∀ x y z, x ∈ₘ S → edge f x y → edge g y z → z ∈ₘ S

theorem internal_bernstein (k : Embeds a b) (l : Embeds b a) : ∃ t, Bijection t a b := by
  obtain ⟨f,hf,hf'⟩ := k
  obtain ⟨g,hg,hg'⟩ := l
  obtain ⟨S,sub,hS⟩ := sep a (fun x => ∀ B, Stable a f g B → x ∈ₘ B) (by iu884_formula)
  have st : Stable a f g S := by
    refine ⟨fun x hx h => (hS _ hx).mpr (fun _ t => t.1 _ hx h),?_⟩
    intro x y z hx hy hz
    exact (hS _ (hg.val hz).2).mpr fun B t =>
      t.2 _ _ _ ((hS _ (sub _ hx)).mp hx B t) hy hz
  have back (y x : M) (k : edge g y x) (h : x ∈ₘ S) : ∃ z, z ∈ₘ S ∧ edge f z y := by
    obtain ⟨T,t⟩ := separation S (fun u => u ≠ x) (by unfold Ne; iu884_formula)
    by_contra e
    have s : Stable a f g T := by
      refine ⟨fun u hu p => (t _).mpr ⟨st.1 _ hu p,fun he => p ⟨y,he.symm ▸ k⟩⟩,?_⟩
      intro u v w hu hv hw
      have hu' := ((t _).mp hu).1
      refine (t _).mpr ⟨st.2 _ _ _ hu' hv hw,?_⟩
      intro he
      subst w
      exact e ⟨u,hu',hg' _ _ _ hw k ▸ hv⟩
    exact ((t x).mp ((hS x (sub _ h)).mp h T s)).2 rfl
  let R := fun x y => (x ∈ₘ S ∧ edge f x y) ∨ (¬x ∈ₘ S ∧ edge g y x)
  have ht (x : M) (hx : x ∈ₘ a) : ∃ y, y ∈ₘ b ∧ R x y := by
    by_cases h : x ∈ₘ S
    · obtain ⟨y,hy⟩ := hf.2.1 _ hx
      exact ⟨y,(hf.val hy).2,.inl ⟨h,hy⟩⟩
    have e : ∃ y, edge g y x := Classical.byContradiction fun e => h (st.1 _ hx e)
    obtain ⟨y,hy⟩ := e
    exact ⟨y,(hg.val hy).1,.inr ⟨h,hy⟩⟩
  have hu (x : M) (_ : x ∈ₘ a) (y z : M) (u : R x y) (v : R x z) : y = z := by
    rcases u with ⟨p,q⟩ | ⟨p,q⟩ <;> rcases v with ⟨s,t⟩|⟨s,t⟩
    · exact hf.2.2 _ _ _ q t
    · exact (s p).elim
    · exact (p s).elim
    · exact hg' _ _ _ q t
  obtain ⟨t,ht',r⟩ := graph_of R (by iu884_formula) ht hu
  refine ⟨t,ht',?_,?_⟩
  · intro x y z u v
    rcases ((r _ _).mp u).2 with ⟨m,n⟩|⟨m,n⟩ <;>
      rcases ((r _ _).mp v).2 with ⟨p,q⟩|⟨p,q⟩
    · exact hf' _ _ _ n q
    · exact (p (st.2 _ _ _ m n q)).elim
    · exact (m (st.2 _ _ _ p q n)).elim
    · exact hg.2.2 _ _ _ n q
  intro y hy
  obtain ⟨x,hx⟩ := hg.2.1 y hy
  by_cases h : x ∈ₘ S
  · obtain ⟨z,hz,k⟩ := back _ _ hx h
    exact ⟨z,(r z y).mpr ⟨sub _ hz,.inl ⟨hz,k⟩⟩⟩
  exact ⟨x,(r x y).mpr ⟨(hg.val hx).2,.inr ⟨h,hx⟩⟩⟩

theorem Initial.sub (h : Initial I) : Sub I ωₘ :=
  h.elim (fun e => e.symm ▸ sub_self ωₘ) (fun k => nat_sub _ k)

theorem product_row (a b x : M) (hx : x ∈ₘ a) : Embeds b (prod a b) := by
  have ht (i : M) (hi : i ∈ₘ b) : ∃ p, p ∈ₘ prod a b ∧ IsOP x i p :=
    ⟨op x i,op_mem.mpr ⟨hx,hi⟩,op_spec.mpr rfl⟩
  obtain ⟨g,hg,v⟩ := graph_of (IsOP x) (by iu884_formula) ht
    (fun _ _ _ _ h k => (op_spec.mp h).trans (op_spec.mp k).symm)
  exact ⟨g,hg,fun i j _ h k => (op_inj ((op_spec.mp ((v _ _).mp h).2).symm.trans
    (op_spec.mp ((v _ _).mp k).2))).2⟩

theorem pack_nonempty (hi : Initial I) (ne : I ≠ ∅ₘ) :
    ∃ f, Bijection f (prod I ωₘ) ωₘ := by
  obtain ⟨x,hx,_⟩ := foundation _ ne
  exact internal_bernstein (grid_embedding hi.sub) (product_row _ _ x hx)

/-- Even for a list of length omega the new row I is available.
Real rows i go to the positive row index i+1. The spare goes to zero. -/
theorem pack_with_spare (hi : Initial I) : ∃ f, Bijection f (prod (succ I) ωₘ) ωₘ := by
  let R := fun i j => (i = I ∧ j = ∅ₘ) ∨ (i ∈ₘ I ∧ IsSucc i j)
  have ht (i : M) (h : i ∈ₘ succ I) : ∃ j, j ∈ₘ ωₘ ∧ R i j := by
    rcases (mem_succ _ _).mp h with k|rfl
    · exact ⟨_,next_nat (hi.sub i k),.inr ⟨k,mem_succ _⟩⟩
    · exact ⟨_,zero_nat,.inl ⟨rfl,rfl⟩⟩
  have hu (i : M) (_ : i ∈ₘ succ I) (y z : M) (u : R i y) (v : R i z) : y = z := by
    rcases u with ⟨e,k⟩|⟨e,k⟩ <;> rcases v with ⟨l,m⟩|⟨l,m⟩
    · exact k.trans m.symm
    · exact (mem_irrefl _ (e ▸ l : I ∈ₘ I)).elim
    · exact (mem_irrefl _ (l ▸ e : I ∈ₘ I)).elim
    · exact (succ_eq k).trans (succ_eq m).symm
  obtain ⟨g,hg,w⟩ := graph_of R (by iu884_formula) ht hu
  have em : Embeds (succ I) ωₘ := by
    refine ⟨g,hg,?_⟩
    intro i j k u v
    rcases ((w _ _).mp u).2 with ⟨e,l⟩|⟨_,l⟩ <;>
      rcases ((w _ _).mp v).2 with ⟨q,r⟩|⟨_,r⟩
    · exact e.trans q.symm
    · exact (succ_ne_zero _ ((succ_eq r).symm.trans l)).elim
    · exact (succ_ne_zero _ ((succ_eq l).symm.trans r)).elim
    · exact succ_inj ((succ_eq l).symm.trans (succ_eq r))
  exact internal_bernstein ((em.mul (self_emb ωₘ)).trans (grid_embedding (sub_self ωₘ)))
    (product_row _ _ I (successor_mem I))

theorem packed_fair (hi : Initial I) :
    ∃ f, Bijection f (prod (succ I) ωₘ) ωₘ ∧
      ∀ P Q : M → Prop,
        (∀ x z, Sub x (prod (succ I) ωₘ) → Tape z → Pull f z x → (P x ↔ Q z)) →
        (FairAE (prod (succ I) ωₘ) P ↔ FairAE ωₘ Q) := by
  obtain ⟨g,hg⟩ := pack_with_spare hi
  exact ⟨g,hg,fun _ _ => hg.transport_ae⟩

/-- No Fubini on a quotient is needed. For a nonempty list a bijective
chart exists directly, so the measure arm can omit the spare row. -/
theorem from_packed (h : Bijection f (prod I ωₘ) ωₘ) {a F q E : M}
    (hq : Target q) (he : FairAE ωₘ (fun z => z ∈ₘ E))
    (hv : ∀ z, Tape z → z ∈ₘ E → PackedValue I a F f z q) :
    ConstantLaw I a F := by
  obtain ⟨D,hd,w⟩ := sep (power (prod I ωₘ))
    (fun x => ∃ z, z ∈ₘ E ∧ Sub z ωₘ ∧ Pull f z x) (by iu884_formula)
  refine ⟨q,D,hq,hd,?_,?_⟩
  · obtain ⟨g,k,r⟩ := h.inv
    apply k.transport_null (P:=fun z => ¬z ∈ₘ E) _ he
    intro z x hz hx ht hn hm
    have im : Image f x z := fun j => (ht j).trans (exists_congr fun i =>
      (and_congr_left fun _ => r _ _).trans and_comm)
    exact hn ((w _ (power_spec.mpr hx)).mpr ⟨z,hm,hz,h.inj.recover hx im⟩)
  intro x hx
  obtain ⟨z,hz,ts,k⟩ := (w x (hd _ hx)).mp hx
  obtain ⟨u,⟨t,_⟩,r⟩ := hv z ts hz
  exact t.unique k ▸ r
end InvariantsUniversality.Internal884

/-! ## Programs -/

namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] {ι : Type}

variable [ZF M]
set_option maxHeartbeats 4000000 in
theorem degree_exists (x : M) : ∃ d, DegreeOf x d := by
  obtain ⟨d,h⟩ := separation (power ωₘ) (fun y => Computes x y ∧ Computes y x)
    (by iu884_formula)
  exact ⟨d,fun y => (h y).trans (and_congr_left fun _ => power_spec)⟩

theorem row_exists (z i : M) : ∃ r, Row z i r := sep ωₘ (edge z i) (by iu884_formula)
theorem row_unique {z i r s : M} (h : Row z i r) (k : Row z i s) : r = s := by
  apply ZF.ext
  intro n
  exact ⟨fun t => (k.2 _ (h.1 _ t)).mpr ((h.2 _ (h.1 _ t)).mp t),
    fun t => (h.2 _ (k.1 _ t)).mpr ((k.2 _ (k.1 _ t)).mp t)⟩

theorem interleave_exists (a r : M) : ∃ x, Interleave a r x := by
  obtain ⟨d,h⟩ := double_exists (M:=M)
  obtain ⟨x,hx,k⟩ := sep ωₘ (fun z => (∃ i, i ∈ₘ a ∧ edge d i z) ∨
    ∃ i j, i ∈ₘ r ∧ edge d i j ∧ IsSucc j z) (by iu884_formula)
  refine ⟨x,hx,?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := h.1.2.1 i hi
  have hn := (h.1.val hj).2
  refine ⟨j,_,h.value.mp hj,mem_succ j,?_,?_⟩
  · rw [k _ hn]
    constructor
    · rintro (⟨l,hl,e⟩ | ⟨l,t,_,e,u⟩)
      · exact h.inj.2 _ _ _ e hj ▸ hl
      · rw [succ_eq u] at hj
        exact (h.odd e hj).elim
    · exact fun t => .inl ⟨i,t,hj⟩
  · rw [k _ (next_nat hn)]
    constructor
    · rintro (⟨l,_,e⟩ | ⟨l,t,hl,e,u⟩)
      · exact (h.odd hj e).elim
      · obtain rfl := succ_inj (succ_eq u)
        exact h.inj.2 _ _ _ e hj ▸ hl
    · exact fun t => .inr ⟨i,j,t,hj,mem_succ j⟩

theorem interleave_unique {a z x y : M} (u : Interleave a z x) (v : Interleave a z y) :
    x = y := by
  obtain ⟨d,h⟩ := double_exists (M:=M)
  have t {i j : M} (k : edge d i j) : (j ∈ₘ x ↔ j ∈ₘ y) ∧
      (succ j ∈ₘ x ↔ succ j ∈ₘ y) := by
    obtain ⟨l,m,hl,hm,hx,hs⟩ := u.2 i (h.1.val k).1
    obtain ⟨l',m',hl',hm',hy,hs'⟩ := v.2 i (h.1.val k).1
    obtain rfl := h.1.2.2 _ _ _ k (h.value.mpr hl)
    obtain rfl := h.1.2.2 _ _ _ k (h.value.mpr hl')
    rw [succ_eq hm] at hs
    rw [succ_eq hm'] at hs'
    exact ⟨hx.trans hy.symm,hs.trans hs'.symm⟩
  apply ZF.ext
  intro j
  by_cases hj : j ∈ₘ ωₘ
  · rcases h.split j hj with ⟨_,k⟩|⟨_,_,k,l⟩
    · exact (t k).1
    · rw [succ_eq l]
      exact (t k).2
  exact iff_of_false (fun e => hj (u.1 j e)) (fun e => hj (v.1 j e))

def LabelAt (a z i y : M) := ∃ t r x,
  edge a i t ∧ Row z i r ∧ Interleave t r x ∧ DegreeOf x y

theorem label_unique {a z i y y' I : M} (ha : TapeList I a)
    (k : LabelAt a z i y) (l : LabelAt a z i y') : y = y' := by
  obtain ⟨t,r,x,ht,hr,hx,hy⟩ := k
  obtain ⟨t',r',x',ht',hr',hx',hy'⟩ := l
  obtain rfl := ha.2.2 _ _ _ ht ht'
  obtain rfl := row_unique hr hr'
  obtain rfl := interleave_unique hx hx'
  exact ZF.ext fun u => (hy u).trans (hy' u).symm

theorem label_total {a I : M} (ha : TapeList I a) (z : M) (i : M) (hi : i ∈ₘ I) :
    ∃ y, y ∈ₘ power (power ωₘ) ∧ LabelAt a z i y := by
  obtain ⟨t,ht⟩ := ha.2.1 i hi
  obtain ⟨r,hr⟩ := row_exists z i
  obtain ⟨x,hx⟩ := interleave_exists t r
  obtain ⟨y,hy⟩ := degree_exists x
  exact ⟨y,power_spec.mpr (fun v h => power_spec.mpr (((hy v).mp h).1)),
    t,r,x,ht,hr,hx,hy⟩

set_option maxHeartbeats 5000000 in
theorem label_formula (a z : M) : FO (fun e : Bool → M => LabelAt a z (e false) (e true)) := by
  iu884_formula

theorem sample_total {I a : M} (ha : TapeList I a) (z : M) : ∃ d, Sample I a z d := by
  obtain ⟨d,hd,e⟩ := graph_of (LabelAt a z) (label_formula _ _) (label_total ha z)
    (fun _ _ _ _ => label_unique ha)
  refine ⟨d,⟨?_,hd.2⟩,?_⟩
  · intro p hp
    obtain ⟨i,y,hi,_,k⟩ := hd.1 p hp
    have hh : edge d i y := ⟨p,hp,k⟩
    obtain ⟨_,_,x,_,_,hx,hy⟩ := ((e _ _).mp hh).2
    exact ⟨i,y,hi,⟨x,hx.1,hy⟩,k⟩
  intro i hi
  obtain ⟨y,hy⟩ := hd.2.1 i hi
  obtain ⟨t,r,x,ht,hr,hx,hv⟩ := ((e _ _).mp hy).2
  exact ⟨t,r,x,y,ht,hr,hx,hv,hy⟩

theorem sample_unique {I a z d d' : M} (ha : TapeList I a)
    (h : Sample I a z d) (k : Sample I a z d') : d = d' := by
  have one {p q : M} (hp : Sample I a z p) (hq : Sample I a z q) : Sub p q := by
    intro v hv
    obtain ⟨i,y,hi,_,he⟩ := hp.1.1 _ hv
    obtain ⟨t,r,x,l,ht,hr,hx,hl,e⟩ := hp.2 i hi
    obtain ⟨t',r',x',l',ht',hr',hx',hl',e'⟩ := hq.2 i hi
    obtain rfl := hp.1.2.2 i y l ⟨v,hv,he⟩ e
    have eq : y = l' := label_unique (z:=z) (i:=i) ha ⟨t,r,x,ht,hr,hx,hl⟩
      ⟨t',r',x',ht',hr',hx',hl'⟩
    rw [op_spec.mp he,eq]
    exact edge_iff.mp e'
  exact sub_antisymm (one h k) (one k h)

/-- The only relation passed to the measure selector is total for every
actual quotient map. The witness point is chosen for just one input. -/
theorem selector_relation_total {I a F f : M} (ha : TapeList I a)
    (hF : ArbitraryMap I F) (hf : Injection f (prod I ωₘ) ωₘ) :
    ∀ z, Tape z → ∃ y, SelectRelation I a F f z y := by
  intro z hz
  obtain ⟨x,hx,k⟩ := hf.pull z
  obtain ⟨d,hd⟩ := sample_total ha x
  obtain ⟨q,hq⟩ := hF.2.1 d hd.1
  obtain ⟨u,t,_,⟨y,hy,ey⟩,e⟩ := hF.1 _ (edge_iff.mp hq)
  obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp e)
  exact ⟨y,hz,hy,q,⟨x,⟨k,hx⟩,d,hd,hq⟩,ey⟩

theorem packed_unique {I a F f z p q : M} (ha : TapeList I a)
    (hF : ArbitraryMap I F) (hp : PackedValue I a F f z p) (hq : PackedValue I a F f z q) :
    p = q := by
  obtain ⟨x,⟨hx,_⟩,d,hd,e⟩ := hp
  obtain ⟨y,⟨hy,_⟩,d',hd',e'⟩ := hq
  obtain rfl := hx.unique hy
  obtain rfl := sample_unique ha hd hd'
  exact hF.2.2 _ _ _ e e'
end InvariantsUniversality.Internal884

/-! ## Energy -/

/-!
Finite signed sums without an Archimedean identification of M's numbers.
The joint coordinates below are (j,k,x,y,z) with independent uniforms
on the two letters and the three full finite cubes. Write a for 1_A.

  T   counts (a(x)-a(y))(a(x)-a(z)) = 1.
  P,N count (a(jx)-a(y))(a(kx)-a(z)) = +1,-1 respectively.
  B   counts a change of a(x) at either j or k.

Dividing by |J|²|cube|³ gives Var(a), the signed difference gives
the centered average's squared norm, and B is the two-letter error.
The finite squared Walsh estimate in IUPrintedStrong884 lines 147–163
has the integer form 16 P ≤ T + 16 N. Here all sums, products and
inequalities are internal sets, products and injections. The transfer
to 16 T ≤ T + 16 B is independent of standardness and works for any
positive multiplier. The Walsh inequality itself is not imported.
-/

namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {T P N B A f J W c : M}

noncomputable def tagged (a b : M) := join (pair (prod (pair ∅ₘ ∅ₘ) a)
  (prod (pair (num 1) (num 1)) b))

theorem tag_cases {x a b : M} : x ∈ₘ tagged a b ↔
    (∃ y, y ∈ₘ a ∧ x = op ∅ₘ y) ∨ (∃ z, z ∈ₘ b ∧ x = op (num 1) z) := by
  rw [tagged,join_spec]
  constructor
  · rintro ⟨v,hv,h⟩
    rcases pair_spec.mp hv with rfl|rfl
    · obtain ⟨i,y,hi,hy,rfl⟩ := prod_elim h
      obtain rfl := (pair_spec.mp hi).elim id id
      exact .inl ⟨y,hy,rfl⟩
    · obtain ⟨i,y,hi,hy,rfl⟩ := prod_elim h
      obtain rfl := (pair_spec.mp hi).elim id id
      exact .inr ⟨y,hy,rfl⟩
  · rintro (⟨y,hy,rfl⟩|⟨z,hz,rfl⟩)
    · exact ⟨_,pair_spec.mpr (.inl rfl),op_mem.mpr ⟨pair_spec.mpr (.inl rfl),hy⟩⟩
    · exact ⟨_,pair_spec.mpr (.inr rfl),op_mem.mpr ⟨pair_spec.mpr (.inl rfl),hz⟩⟩

theorem tag_right {x a b : M} : op (num 1) x ∈ₘ tagged a b ↔ x ∈ₘ b := by
  rw [tag_cases]
  refine ⟨?_,fun h => .inr ⟨x,h,rfl⟩⟩
  rintro (⟨y,_,h⟩|⟨z,hz,h⟩)
  · exact (succ_ne_zero _ (op_inj h).1).elim
  · exact (op_inj h).2.symm ▸ hz

theorem absorb_negative (hn : Sub N B) (hd : ∀ t, t ∈ₘ T → ¬ t ∈ₘ N)
    (ht : ∀ t, t ∈ₘ T → ¬ t ∈ₘ P → t ∈ₘ B)
    (energy : Embeds (prod c P) (tagged T (prod c N))) :
    Embeds (prod c T) (tagged T (prod c B)) := by
  obtain ⟨g,hg,inj⟩ := energy
  let U := prod c P
  let R := fun x y => (x ∈ₘ U ∧ edge g x y) ∨ (¬x ∈ₘ U ∧ IsOP (num 1) x y)
  have inclusion : Sub (tagged T (prod c N)) (tagged T (prod c B)) := by
    intro y hy
    rcases tag_cases.mp hy with h|⟨z,hz,rfl⟩
    · exact tag_cases.mpr (.inl h)
    · obtain ⟨i,t,hi,k,rfl⟩ := prod_elim hz
      exact tag_right.mpr (op_mem.mpr ⟨hi,hn t k⟩)
  have total (x : M) (hx : x ∈ₘ prod c T) : ∃ y, y ∈ₘ tagged T (prod c B) ∧ R x y := by
    by_cases k : x ∈ₘ U
    · obtain ⟨y,hy⟩ := hg.2.1 x k
      exact ⟨y,inclusion _ (hg.val hy).2,.inl ⟨k,hy⟩⟩
    refine ⟨op (num 1) x,tag_right.mpr ?_,.inr ⟨k,op_spec.mpr rfl⟩⟩
    obtain ⟨i,t,hi,m,rfl⟩ := prod_elim hx
    exact op_mem.mpr ⟨hi,ht _ m (fun p => k (op_mem.mpr ⟨hi,p⟩))⟩
  have uniq (x : M) (_ : x ∈ₘ prod c T) (u v : M) (hu : R x u) (hv : R x v) : u = v := by
    rcases hu with ⟨l,m⟩|⟨l,m⟩ <;> rcases hv with ⟨r,s⟩|⟨r,s⟩
    · exact hg.2.2 _ _ _ m s
    · exact (r l).elim
    · exact (l r).elim
    · exact (op_spec.mp m).trans (op_spec.mp s).symm
  have clash {x y z : M} (ky : y ∈ₘ prod c T) (e : edge g x z)
      (o : IsOP (num 1) y z) : False := by
    rw [op_spec.mp o] at e
    have q := tag_right.mp (hg.val e).2
    obtain ⟨_,t,_,m,rfl⟩ := prod_elim ky
    exact hd t m (op_mem.mp q).2
  obtain ⟨f,hf,k⟩ := graph_of R (by iu884_formula) total uniq
  refine ⟨f,hf,?_⟩
  intro x y z hx hy
  obtain ⟨l,l'⟩ := (k _ _).mp hx
  obtain ⟨r,r'⟩ := (k _ _).mp hy
  rcases l' with ⟨_,u⟩|⟨_,u⟩ <;> rcases r' with ⟨_,v⟩|⟨_,v⟩
  · exact inj _ _ _ u v
  · exact (clash r u v).elim
  · exact (clash l v u).elim
  · exact (op_inj ((op_spec.mp u).symm.trans (op_spec.mp v))).2

def Frame (f p x y z u v : M) := ∃ j k a b q r s, IsOP j k a ∧ IsOP y z b ∧
  IsOP x b q ∧ IsOP a q p ∧ IsOP j x r ∧ IsOP k x s ∧ edge f r u ∧ edge f s v

noncomputable def Words (J W : M) := prod (prod J J) (prod W (prod W W))

theorem Frame.unique {p x y z u v x' y' z' u' v' : M} (h : Functional f)
    (a : Frame f p x y z u v) (b : Frame f p x' y' z' u' v') :
    x = x' ∧ y = y' ∧ z = z' ∧ u = u' ∧ v = v' := by
  obtain ⟨j,k,l,m,n,r,s,hj,hk,hl,hm,hn,hr,hs,ht⟩ := a
  obtain ⟨j',k',l',m',n',r',s',hj',hk',hl',hm',hn',hr',hs',ht'⟩ := b
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp hm).symm.trans (op_spec.mp hm'))
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp hj).symm.trans (op_spec.mp hj'))
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp hl).symm.trans (op_spec.mp hl'))
  obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp hk).symm.trans (op_spec.mp hk'))
  obtain rfl := (op_spec.mp hn).trans (op_spec.mp hn').symm
  obtain rfl := (op_spec.mp hr).trans (op_spec.mp hr').symm
  exact ⟨rfl,rfl,rfl,h _ _ _ hs hs',h _ _ _ ht ht'⟩

def Diff (A x y : M) := ¬ (x ∈ₘ A ↔ y ∈ₘ A)
def Centered (A x y z : M) := Diff A x y ∧ Diff A x z
def Pos (A y z u v : M) := Diff A u y ∧ Diff A v z ∧ ¬Diff A u v
def Neg (A y z u v : M) := Diff A u y ∧ Diff A v z ∧ Diff A u v
def Error (A x u v : M) := Diff A x u ∨ Diff A x v

def Table (f J W : M) (P : M → M → M → M → M → Prop) (S : M) :=
  ∀ p, p ∈ₘ S ↔ p ∈ₘ Words J W ∧ ∃ x y z u v, Frame f p x y z u v ∧ P x y z u v

def Moments (f J W A T P N B : M) :=
  Table f J W (fun x y z _ _ => Centered A x y z) T ∧
  Table f J W (fun _ y z u v => Pos A y z u v) P ∧
  Table f J W (fun _ y z u v => Neg A y z u v) N ∧
  Table f J W (fun x _ _ u v => Error A x u v) B

theorem internal_moments (f J W A : M) : ∃ T P N B, Moments f J W A T P N B := by
  obtain ⟨T,t⟩ := separation (Words J W)
    (fun p => ∃ x y z u v, Frame f p x y z u v ∧ Centered A x y z) (by iu884_formula)
  obtain ⟨P,l⟩ := separation (Words J W)
    (fun p => ∃ x y z u v, Frame f p x y z u v ∧ Pos A y z u v) (by iu884_formula)
  obtain ⟨N,r⟩ := separation (Words J W)
    (fun p => ∃ x y z u v, Frame f p x y z u v ∧ Neg A y z u v) (by iu884_formula)
  obtain ⟨B,b⟩ := separation (Words J W)
    (fun p => ∃ x y z u v, Frame f p x y z u v ∧ Error A x u v) (by iu884_formula)
  exact ⟨T,P,N,B,t,l,r,b⟩

/-- The event-variance step, in exact internal cardinal arithmetic.
The code f is the joint move lookup (j,x) ↦ jx on a common finite window.
The result works even when different letters give different permutations. -/
theorem finite_event_variance (h : MapOn f (prod J W) W)
    (m : Moments f J W A T P N B)
    (energy : Embeds (prod c P) (tagged T (prod c N))) :
    Embeds (prod c T) (tagged T (prod c B)) := by
  obtain ⟨t,p,n,b⟩ := m
  refine absorb_negative ?_ ?_ ?_ energy
  · intro i hi
    obtain ⟨k,x,y,z,u,v,e,a⟩ := (n i).mp hi
    refine (b i).mpr ⟨k,x,y,z,u,v,e,?_⟩
    unfold Error Diff
    unfold Neg Diff at a
    tauto
  · intro i hi hn
    obtain ⟨_,x,y,z,u,v,e,a⟩ := (t i).mp hi
    obtain ⟨_,x',y',z',u',v',e',a'⟩ := (n i).mp hn
    obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := Frame.unique h.2.2 e e'
    unfold Centered Diff at a
    unfold Neg Diff at a'
    tauto
  intro i hi hn
  obtain ⟨k,x,y,z,u,v,e,a⟩ := (t i).mp hi
  refine (b i).mpr ⟨k,x,y,z,u,v,e,?_⟩
  by_contra w
  apply hn
  refine (p i).mpr ⟨k,x,y,z,u,v,e,?_⟩
  unfold Centered Diff at a
  unfold Error Diff at w
  unfold Pos Diff
  tauto

end InvariantsUniversality.Internal884

/-! ## Compact -/

/-! Sequential compactness for internally indexed decreasing families,
with the output constructed by separation inside M. No assumption is
made about external compactness of M's Cantor space. -/
namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {R D S x y z i n j : M}

def Agree (n x y : M) := ∀ i, i ∈ₘ n → (i ∈ₘ x ↔ i ∈ₘ y)
def Decreases (R : M) := ∀ i j x, i ∈ₘ ωₘ → j ∈ₘ ωₘ → Sub i j → edge R j x → edge R i x
def Viable (R n x : M) :=
  ∀ j, j ∈ₘ ωₘ → ∃ y, Tape y ∧ edge R j y ∧ Agree n x y

omit [ZF M] in
theorem Agree.symm (h : Agree n x y) : Agree n y x := fun _ k => (h _ k).symm
omit [ZF M] in
theorem Agree.trans (h : Agree n x y) (k : Agree n y z) : Agree n x z :=
  fun _ t => (h _ t).trans (k _ t)
omit [ZF M] in
theorem Agree.mono (h : Agree n x y) (k : Sub i n) : Agree i x y := fun _ t => h _ (k _ t)
theorem Agree.extend (h : Agree n x y) (k : n ∈ₘ x ↔ n ∈ₘ y) : Agree (succ n) x y := by
  intro t ht
  rcases (mem_succ _ _).mp ht with h'|rfl
  · exact h _ h'
  · exact k

theorem Viable.transport (h : Viable R n x) (t : Agree n y x) : Viable R n y := by
  intro i hi
  obtain ⟨z,hz,e,k⟩ := h i hi
  exact ⟨z,hz,e,t.trans k⟩

theorem viable_child (hr : Decreases R) (hn : n ∈ₘ ωₘ) (hx : Tape x)
    (v : Viable R n x) :
    ∃ y, Tape y ∧ Agree n x y ∧ Viable R (succ n) y := by
  obtain ⟨s,hs⟩ := separation ωₘ (fun i => i ∈ₘ x ∨ i = n) (by iu884_formula)
  obtain ⟨t,ht⟩ := separation x (fun i => ¬ i = n) (by iu884_formula)
  have a : Tape s := fun _ h => ((hs _).mp h).1
  have b : Tape t := fun _ h => hx _ (((ht _).mp h).1)
  have ne {i : M} (hi : i ∈ₘ n) : i ≠ n := fun h => mem_irrefl n (h ▸ hi)
  have ks : Agree n x s := by
    intro i hi
    rw [hs,or_iff_left (ne hi),and_iff_right (nat_sub n hn i hi)]
  have kt : Agree n x t := by
    intro i hi
    rw [ht,and_iff_left (ne hi)]
  by_cases h : Viable R (succ n) s
  · exact ⟨s,a,ks,h⟩
  refine ⟨t,b,kt,?_⟩
  unfold Viable at h
  obtain ⟨i,hi⟩ := not_forall.mp h
  have hi' : i ∈ₘ ωₘ := Classical.byContradiction fun e => hi (fun t => (e t).elim)
  intro j hj
  obtain ⟨k,hk,ik,jk⟩ : ∃ k, k ∈ₘ ωₘ ∧ Sub i k ∧ Sub j k := by
    rcases nat_compare i hi' j hj with m|rfl|m
    · exact ⟨j,hj,nat_trans _ hj _ m,sub_self _⟩
    · exact ⟨i,hi',sub_self _,sub_self _⟩
    · exact ⟨i,hi',sub_self _,nat_trans _ hi' _ m⟩
  obtain ⟨z,hz,hz',e⟩ := v k hk
  have nz : ¬ n ∈ₘ z := by
    intro nz
    apply hi
    intro _
    exact ⟨z,hz,hr i k z hi' hk ik hz',(ks.symm.trans e).extend
      (iff_of_true ((hs n).mpr ⟨hn,.inr rfl⟩) nz)⟩
  exact ⟨z,hz,hr j k z hj hk jk hz',(kt.symm.trans e).extend
    (iff_of_false (fun f => ((ht n).mp f).2 rfl) nz)⟩

def Decisions (R D : M) := ∀ n x, n ∈ₘ ωₘ → Tape x →
  (edge D n x ↔ ∃ y, Tape y ∧ Agree n x y ∧ ¬ n ∈ₘ y ∧
    ∃ m, IsSucc n m ∧ Viable R m y)
def Greedy (D n x : M) := ∀ i, i ∈ₘ n → (i ∈ₘ x ↔ ¬ edge D i x)

theorem internal_decisions (R : M) : ∃ D, Decisions R D := by
  obtain ⟨D,k⟩ := separation (prod ωₘ (power ωₘ)) (fun p =>
    ∃ n x, IsOP n x p ∧ ∃ y, Tape y ∧ Agree n x y ∧ ¬ n ∈ₘ y ∧
      ∃ m, IsSucc n m ∧ Viable R m y) (by iu884_formula)
  refine ⟨D,?_⟩
  intro n x hn hx
  rw [edge_iff,k,and_iff_right (op_mem.mpr ⟨hn,power_spec.mpr hx⟩)]
  constructor
  · rintro ⟨i,z,h,q⟩
    obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp h)
    exact q
  · exact fun q => ⟨n,x,op_spec.mpr rfl,q⟩

theorem Decisions.local_iff (hd : Decisions R D) (hn : n ∈ₘ ωₘ)
    (hx : Tape x) (hy : Tape y) (e : Agree n x y) : edge D n x ↔ edge D n y := by
  rw [hd n x hn hx,hd n y hn hy]
  exact ⟨fun ⟨z,hz,k,t⟩ => ⟨z,hz,e.symm.trans k,t⟩,
    fun ⟨z,hz,k,t⟩ => ⟨z,hz,e.trans k,t⟩⟩

theorem greedy_stage (hd : Decisions R D) (hr : Decreases R)
    (ne : ∀ n, n ∈ₘ ωₘ → ∃ x, Tape x ∧ edge R n x) :
    ∀ n, n ∈ₘ ωₘ → ∃ x, Tape x ∧ Viable R n x ∧ Greedy D n x := by
  refine omega_induction (fun n => ∃ x, Tape x ∧ Viable R n x ∧ Greedy D n x)
    (by iu884_formula) ?_ ?_
  · refine ⟨∅ₘ,empty_sub _,?_,fun i hi => (zero _ hi).elim⟩
    intro j hj
    obtain ⟨x,hx,k⟩ := ne j hj
    exact ⟨x,hx,k,fun i hi => (zero _ hi).elim⟩
  rintro n hn ⟨x,hx,v,g⟩
  obtain ⟨y,hy,e,vy,w⟩ : ∃ y, Tape y ∧ Agree n x y ∧ Viable R (succ n) y ∧
      (n ∈ₘ y ↔ ¬ edge D n x) := by
    by_cases t : edge D n x
    · obtain ⟨y,hy,e,l,m,hm,k⟩ := (hd n x hn hx).mp t
      rw [succ_eq hm] at k
      exact ⟨y,hy,e,k,iff_of_false l (fun h => h t)⟩
    obtain ⟨y,hy,e,l⟩ := viable_child hr hn hx v
    have ny : n ∈ₘ y := Classical.byContradiction fun h =>
      t ((hd _ _ hn hx).mpr ⟨y,hy,e,h,_,mem_succ _,l⟩)
    exact ⟨y,hy,e,l,iff_of_true ny t⟩
  refine ⟨y,hy,vy,?_⟩
  intro i hi
  rcases (mem_succ _ _).mp hi with k|rfl
  · exact (e _ k).symm.trans ((g i k).trans (not_congr (hd.local_iff
      (nat_sub n hn _ k) hx hy (e.mono (nat_trans n hn i k)))))
  · exact w.trans (not_congr (hd.local_iff hn hx hy e))

theorem greedy_agree (hd : Decisions R D) (hx : Tape x) (hy : Tape y) :
    ∀ n, n ∈ₘ ωₘ → Greedy D n x → Greedy D n y → Agree n x y := by
  refine omega_induction (fun n => Greedy D n x → Greedy D n y → Agree n x y)
    (by iu884_formula) (fun _ _ i hi => (zero i hi).elim) ?_
  intro n hn ih sx sy
  have e := ih (fun i hi => sx i ((mem_succ _ _).mpr (.inl hi)))
    (fun i hi => sy i ((mem_succ _ _).mpr (.inl hi)))
  exact e.extend ((sx _ (successor_mem n)).trans ((not_congr
    (hd.local_iff hn hx hy e)).trans (sy _ (successor_mem n)).symm))

/-- An internal cluster point for arbitrary internal decreasing nonempty
families of tape sets. In particular, closed sections have common intersection. -/
theorem cluster_point (R : M) (hr : Decreases R)
    (ne : ∀ n, n ∈ₘ ωₘ → ∃ x, Tape x ∧ edge R n x) :
    ∃ b, Tape b ∧ ∀ n, n ∈ₘ ωₘ → Viable R n b := by
  obtain ⟨D,hd⟩ := internal_decisions R
  obtain ⟨b,hb,k⟩ := sep ωₘ (fun i => ∃ m x, IsSucc i m ∧ Tape x ∧
    Greedy D m x ∧ i ∈ₘ x) (by iu884_formula)
  refine ⟨b,hb,?_⟩
  intro n hn
  obtain ⟨x,hx,v,g⟩ := greedy_stage hd hr ne n hn
  apply v.transport
  intro i hi
  have h := nat_sub n hn _ hi
  have gi : Greedy D (succ i) x := fun t ht => g t (nat_succ_le n hn i hi t ht)
  rw [k i h]
  constructor
  · rintro ⟨m,y,hm,hy,k',e⟩
    rw [succ_eq hm] at k'
    exact (greedy_agree hd hy hx _ (next_nat h) k' gi _ (successor_mem i)).mp e
  · exact fun e => ⟨_,x,mem_succ i,hx,gi,e⟩

def PrefixClosed (p : M → Prop) := ∀ x, Tape x → ¬ p x →
  ∃ n, n ∈ₘ ωₘ ∧ ∀ y, Tape y → Agree n x y → ¬p y

theorem nested_intersection (R : M) (hr : Decreases R)
    (ne : ∀ n, n ∈ₘ ωₘ → ∃ x, Tape x ∧ edge R n x)
    (cl : ∀ n, n ∈ₘ ωₘ → PrefixClosed (edge R n)) :
    ∃ x, Tape x ∧ ∀ n, n ∈ₘ ωₘ → edge R n x := by
  obtain ⟨x,hx,h⟩ := cluster_point R hr ne
  refine ⟨x,hx,?_⟩
  intro n hn
  by_contra t
  obtain ⟨i,hi,w⟩ := cl n hn x hx t
  obtain ⟨y,hy,e,k⟩ := h i hi n hn
  exact w y hy k e
end InvariantsUniversality.Internal884

/-! ## Budget -/

/-! Rational capacity certificates for tape events. -/
namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {n m i j U V S R : M}

theorem common_bound (hi : i ∈ₘ ωₘ) (hj : j ∈ₘ ωₘ) :
    ∃ k, k ∈ₘ ωₘ ∧ Sub i k ∧ Sub j k := by
  rcases nat_compare i hi j hj with k|rfl|k
  · exact ⟨j,hj,nat_trans _ hj _ k,sub_self _⟩
  · exact ⟨i,hi,sub_self _,sub_self _⟩
  · exact ⟨i,hi,sub_self _,nat_trans _ hi _ k⟩

theorem bounded_bits (h : FiniteM S) (t : Tape S) : ∃ n, n ∈ₘ ωₘ ∧ Sub S n := by
  obtain ⟨n,f,hn,hf⟩ := h
  have k : ∀ j, j ∈ₘ ωₘ → ∃ l, l ∈ₘ ωₘ ∧ ∀ x y, x ∈ₘ j → edge f x y → y ∈ₘ l := by
    refine omega_induction
      (fun j => ∃ l, l ∈ₘ ωₘ ∧ ∀ x y, x ∈ₘ j → edge f x y → y ∈ₘ l)
      (by iu884_formula) ⟨∅ₘ,zero_nat,fun x _ hx => (zero x hx).elim⟩ ?_
    rintro j _ ⟨l,hl,k⟩
    by_cases hj : j ∈ₘ n
    · obtain ⟨y,hy⟩ := hf.1.2.1 _ hj
      obtain ⟨m,hm,a,b⟩ := common_bound hl (next_nat (t y (hf.1.val hy).2))
      refine ⟨m,hm,?_⟩
      intro x z hx hz
      rcases (mem_succ j x).mp hx with p|rfl
      · exact a _ (k _ _ p hz)
      · rw [hf.1.2.2 _ _ _ hz hy]
        exact b _ (successor_mem _)
    refine ⟨l,hl,?_⟩
    intro x y hx hy
    rcases (mem_succ j x).mp hx with p|rfl
    · exact k _ _ p hy
    · exact (hj (hf.1.val hy).1).elim
  obtain ⟨l,hl,kl⟩ := k n hn
  refine ⟨l,hl,?_⟩
  intro x hx
  obtain ⟨y,hy⟩ := hf.2.2 x hx
  exact kl y x (hf.1.val hy).1 hy

theorem OpenBits.prefix (h : OpenBits ωₘ U) {x : M} (hx : x ∈ₘ U) :
    ∃ n, n ∈ₘ ωₘ ∧ ∀ y, Tape y → Agree n x y → y ∈ₘ U := by
  obtain ⟨B,p,hb,l,r,w⟩ := h.2 x hx
  obtain ⟨n,hn,k⟩ := bounded_bits l hb
  refine ⟨n,hn,fun y hy e => w y hy ?_⟩
  intro i
  rw [r i]
  exact and_congr_left fun hi => e _ (k _ hi)

/-- Relational form, to keep the separation formula in pure membership. -/
def Budget (U k : M) :=
  OpenBits ωₘ U ∧ ∀ B D, Sub B ωₘ → FiniteM B →
    (∀ r, r ∈ₘ D → Sub r B) → CylinderIn ωₘ B D U →
    ∃ F X Y, (∀ t, t ∈ₘ F ↔ Sub t B) ∧ IsProd k D X ∧ IsProd (num 1) F Y ∧ Embeds X Y

theorem budget_iff (U k : M) : Budget U k ↔ OpenBits ωₘ U ∧ OpenBound ωₘ U (num 1) k := by
  constructor
  · rintro ⟨o,h⟩
    refine ⟨o,?_⟩
    intro B D s l p c
    obtain ⟨F,X,Y,w,u,v,e⟩ := h B D s l (fun r h => power_spec.mp (p r h)) c
    have eq : F = power B := ZF.ext fun t => (w t).trans power_spec.symm
    subst F
    have ex : X = prod k D := ZF.ext fun t => (u t).trans (prod_spec _ _ t).symm
    have ey : Y = prod (num 1) (power B) := ZF.ext fun t => (v t).trans (prod_spec _ _ t).symm
    exact ex ▸ ey ▸ e
  · rintro ⟨o,h⟩
    exact ⟨o,fun B D s l p c => ⟨power B,_,_,fun _ => power_spec,prod_spec _ _,
      prod_spec _ _,h B D s l (fun r t => power_spec.mpr (p r t)) c⟩⟩

def Bank (S k : M) := ∀ U, U ∈ₘ S ↔ OpenBits ωₘ U ∧ OpenBound ωₘ U (num 1) k

set_option maxHeartbeats 1500000 in
theorem bank_exists (k : M) : ∃ S, Bank S k := by
  obtain ⟨S,h⟩ := separation (power (power ωₘ)) (fun U => Budget U k) (by iu884_formula)
  refine ⟨S,fun U => ?_⟩
  rw [h,budget_iff]
  exact and_iff_right_of_imp fun t => power_spec.mpr t.1.1

def Thin (S : M) (P : M → Prop) :=
  ∃ U, U ∈ₘ S ∧ ∀ x, Tape x → P x → x ∈ₘ U
theorem thin_iff {k : M} (s : Bank S k) (P : M → Prop) :
    Thin S P ↔ OuterAbove ωₘ P (num 1) k := by
  constructor
  · rintro ⟨u,h,t⟩
    exact ⟨u,((s _).mp h).1,t,((s _).mp h).2⟩
  · rintro ⟨u,h,t,b⟩
    exact ⟨u,(s _).mpr ⟨h,b⟩,t⟩

theorem Thin.mono {P Q : M → Prop} (t : Thin S P)
    (h : ∀ x, Tape x → Q x → P x) : Thin S Q := by
  obtain ⟨u,e,w⟩ := t
  exact ⟨u,e,fun x hx k => w x hx (h x hx k)⟩

def CheapCoverImpossible (S : M) :=
  ∀ U V W, U ∈ₘ S → V ∈ₘ S → W ∈ₘ S →
    ∃ x, Tape x ∧ ¬ x ∈ₘ U ∧ ¬ x ∈ₘ V ∧ ¬ x ∈ₘ W

theorem finite_subcover {U V W : M} (u : OpenBits ωₘ U) (v : OpenBits ωₘ V)
    (w : OpenBits ωₘ W) (h : ∀ x, Tape x → x ∈ₘ U ∨ x ∈ₘ V ∨ x ∈ₘ W) :
    ∃ n, n ∈ₘ ωₘ ∧ ∀ x, Tape x →
      (∀ y, Tape y → Agree n x y → y ∈ₘ U) ∨
      (∀ y, Tape y → Agree n x y → y ∈ₘ V) ∨
      (∀ y, Tape y → Agree n x y → y ∈ₘ W) := by
  let P := fun (n x A : M) => ∀ y, Tape y → Agree n x y → y ∈ₘ A
  let Q := fun n x => P n x U ∨ P n x V ∨ P n x W
  by_contra hn
  obtain ⟨R,hr⟩ := separation (prod ωₘ (power ωₘ)) (fun p => ∃ n x, IsOP n x p ∧ ¬ Q n x)
    (by iu884_formula)
  have defR (n x : M) : edge R n x ↔ (n ∈ₘ ωₘ ∧ Tape x) ∧ ¬ Q n x := by
    rw [edge_iff,hr,op_mem,power_spec]
    apply and_congr_right
    intro _
    constructor
    · rintro ⟨i,y,k,t⟩
      obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp k)
      exact t
    · exact fun t => ⟨_,_,op_spec.mpr rfl,t⟩
  have de : Decreases R := by
    intro i j x hi _ e k
    obtain ⟨⟨_,hx⟩,t⟩ := (defR j x).mp k
    refine (defR _ _).mpr ⟨⟨hi,hx⟩,fun p => t ?_⟩
    have mono (A : M) (m : P i x A) : P j x A :=
      fun y hy h => m y hy (h.mono e)
    exact p.imp (mono U) (Or.imp (mono V) (mono W))
  have ne (n : M) (k : n ∈ₘ ωₘ) : ∃ x, Tape x ∧ edge R n x := by
    by_contra e
    apply hn
    refine ⟨n,k,fun x hx => ?_⟩
    exact Classical.byContradiction (fun t => e ⟨x,hx,(defR _ _).mpr ⟨⟨k,hx⟩,t⟩⟩)
  obtain ⟨x,hx,k⟩ := cluster_point R de ne
  obtain ⟨A,o,s,m⟩ : ∃ A, OpenBits ωₘ A ∧ x ∈ₘ A ∧ (A = U ∨ A = V ∨ A = W) := by
    rcases h x hx with p|p|p
    · exact ⟨U,u,p,.inl rfl⟩
    · exact ⟨V,v,p,.inr (.inl rfl)⟩
    · exact ⟨W,w,p,.inr (.inr rfl)⟩
  obtain ⟨n,t,r⟩ := o.prefix s
  obtain ⟨y,_,e,j⟩ := k n t n t
  have z : P n y A := fun l hl a => r l hl (j.trans a)
  apply ((defR _ _).mp e).2
  rcases m with rfl|rfl|rfl
  · exact .inl z
  · exact .inr (.inl z)
  · exact .inr (.inr z)
end InvariantsUniversality.Internal884

/-! ## Finite -/

/-! Internal finiteness without identifying a model-finite set with an
external Finset. Kuratowski induction works for the nonstandard lengths too. -/
namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {a b c f x S : M}
def Adds (a x b : M) := ∀ y, y ∈ₘ b ↔ y ∈ₘ a ∨ y = x
def InsertClosed (S a : M) :=
  ∀ s x t, s ∈ₘ S → x ∈ₘ a → Adds s x t → t ∈ₘ S
def KFin (a : M) := ∀ S, ∅ₘ ∈ₘ S → InsertClosed S a → a ∈ₘ S

theorem kfin_ind (h : KFin a) (P : M → Prop)
    (d : FO (fun e : Unit → M => P (e ()))) (z : P ∅ₘ)
    (s : ∀ t x u, Sub t a → x ∈ₘ a → Adds t x u → P t → P u) : P a := by
  obtain ⟨S,k⟩ := separation (power a) P d
  have hi : InsertClosed S a := by
    intro t x u ht hx e
    obtain ⟨t',pt⟩ := (k _).mp ht
    refine (k _).mpr ⟨power_spec.mpr ?_,s _ _ _ (power_spec.mp t') hx e pt⟩
    intro y hy
    rcases (e _).mp hy with l|rfl
    · exact power_spec.mp t' _ l
    · exact hx
  exact ((k _).mp (h S ((k _).mpr ⟨power_spec.mpr (empty_sub _),z⟩) hi)).2

def insertM (x a : M) := join (pair a (pair x x))
theorem add_spec (x a : M) : Adds a x (insertM x a) := by
  intro y
  rw [insertM,join_spec]
  constructor
  · rintro ⟨t,h,k⟩
    rcases pair_spec.mp h with rfl|rfl
    · exact .inl k
    · exact .inr ((pair_spec.mp k).elim id id)
  · rintro (h | h)
    · exact ⟨a,pair_spec.mpr (.inl rfl),h⟩
    · exact ⟨pair x x,pair_spec.mpr (.inr rfl),pair_spec.mpr (.inl h)⟩

theorem k_empty : KFin (∅ₘ : M) := fun _ h _ => h
theorem KFin.add (k : KFin a) (h : Adds a x b) : KFin b := by
  intro S z cl
  have t : a ∈ₘ S := k S z fun s y u l m => cl s y u l ((h y).mpr (.inl m))
  exact cl _ _ _ t ((h x).mpr (.inr rfl)) h

theorem k_nat : ∀ n : M, n ∈ₘ ωₘ → KFin n := by
  refine omega_induction KFin (by iu884_formula) k_empty ?_
  exact fun n _ h => h.add (mem_succ n)

def Cup (a b c : M) := ∀ x, x ∈ₘ c ↔ x ∈ₘ a ∨ x ∈ₘ b

theorem KFin.cup (h : KFin a) (k : KFin b) (t : Cup a b c) : KFin c := by
  suffices p : ∀ y, Cup a b y → KFin y from p c t
  refine kfin_ind k (fun s => ∀ y, Cup a s y → KFin y) (by iu884_formula) ?_ ?_
  · intro y v
    have e := ZF.ext fun x => (v x).trans (or_iff_left (zero x))
    exact e.symm ▸ h
  intro s x u _ _ e ih y v
  obtain ⟨q,w⟩ := separation y (fun i => i ∈ₘ a ∨ i ∈ₘ s) (by iu884_formula)
  have l : Cup a s q := by
    intro i
    rw [w,v,e]
    tauto
  apply (ih q l).add (x:=x)
  intro i
  rw [v,e,l]
  tauto

theorem KFin.image (h : KFin a) (g : MapOn f a c) (k : Image f a b) : KFin b := by
  suffices p : ∀ y, Image f a y → KFin y from p b k
  refine kfin_ind h (fun s => ∀ y, Image f s y → KFin y) (by iu884_formula) ?_ ?_
  · intro y v
    have e : y = ∅ₘ := no_empty fun z hz => by
      obtain ⟨i,hi,_⟩ := (v _).mp hz
      exact (zero i hi).elim
    rw [e]
    exact k_empty
  intro s x u _ hx e ih y v
  obtain ⟨z,hz⟩ := g.2.1 x hx
  obtain ⟨q,w⟩ := separation y (fun j => ∃ i, i ∈ₘ s ∧ edge f i j) (by iu884_formula)
  have l : Image f s q := by
    intro j
    rw [w]
    refine and_iff_right_of_imp ?_
    rintro ⟨i,hi,t⟩
    exact (v j).mpr ⟨i,(e i).mpr (.inl hi),t⟩
  apply (ih _ l).add (x:=z)
  intro j
  rw [v,l]
  constructor
  · rintro ⟨i,hi,t⟩
    rcases (e _).mp hi with r|rfl
    · exact .inl ⟨_,r,t⟩
    · exact .inr (g.2.2 _ _ _ t hz)
  · rintro (⟨i,hi,t⟩|rfl)
    · exact ⟨_,(e _).mpr (.inl hi),t⟩
    · exact ⟨_,(e _).mpr (.inr rfl),hz⟩

theorem KFin.power (h : KFin a) : KFin (ZF.power a) := by
  suffices p : ∀ y, (∀ t, t ∈ₘ y ↔ Sub t a) → KFin y from
    p _ (fun _ => power_spec)
  refine kfin_ind h (fun s => ∀ y, (∀ t, t ∈ₘ y ↔ Sub t s) → KFin y)
    (by iu884_formula) ?_ ?_
  · intro y v
    refine k_empty.add (x:=∅ₘ) ?_
    intro t
    rw [v,or_iff_right (zero _)]
    exact ⟨no_empty,fun e => e ▸ sub_self _⟩
  intro s i u _ _ e ih y v
  have hs : KFin (ZF.power s) := ih _ (fun _ => power_spec)
  have ht (t : M) (k : t ∈ₘ ZF.power s) : ∃ z, z ∈ₘ y ∧ Adds t i z := by
    refine ⟨_,(v _).mpr ?_,add_spec i t⟩
    intro j hj
    exact (e _).mpr (((add_spec _ _ _).mp hj).imp (power_spec.mp k j) id)
  obtain ⟨g,hg,m⟩ := graph_of (fun t z => Adds t i z) (by iu884_formula) ht
    (fun _ _ _ _ l r => ZF.ext fun j => (l j).trans (r j).symm)
  obtain ⟨b,hb⟩ := separation y (fun z => ∃ t, t ∈ₘ ZF.power s ∧ edge g t z) (by iu884_formula)
  have im : Image g (ZF.power s) b := by
    intro j
    rw [hb]
    exact and_iff_right_of_imp fun ⟨_,_,t⟩ => (hg.val t).2
  apply hs.cup (hs.image hg im)
  intro t
  rw [v,power_spec]
  constructor
  · intro k
    by_cases hit : i ∈ₘ t
    · obtain ⟨r,q⟩ := separation t (fun z => z ∈ₘ s) (by iu884_formula)
      have hr : r ∈ₘ ZF.power s := power_spec.mpr (fun j l => ((q _).mp l).2)
      refine .inr ((im _).mpr ⟨r,hr,(m _ _).mpr ⟨hr,?_⟩⟩)
      intro j
      rw [q]
      exact ⟨fun l => ((e j).mp (k _ l)).imp (fun p => ⟨l,p⟩) id,
        fun l => l.elim And.left (fun a => a.symm ▸ hit)⟩
    exact .inl fun j l => ((e _).mp (k j l)).resolve_right (fun a => hit (a ▸ l))
  · rintro (l|l)
    · exact fun j k => (e j).mpr (.inl (l _ k))
    exact (v t).mp (((hb _).mp l).1)

theorem KFin.product (h : KFin a) (k : KFin b) : KFin (prod a b) := by
  suffices p : ∀ y, IsProd a b y → KFin y from p _ (prod_spec _ _)
  refine kfin_ind h (fun s => ∀ y, IsProd s b y → KFin y) (by iu884_formula) ?_ ?_
  · intro y v
    have e : y = prod ∅ₘ b := ZF.ext fun t => (v t).trans (prod_spec _ _ t).symm
    rw [e,prod_empty]
    exact k_empty
  intro s i u _ _ e ih y v
  have ht (x : M) (hx : x ∈ₘ b) : ∃ z, z ∈ₘ y ∧ IsOP i x z :=
    ⟨_,(v _).mpr ⟨i,x,(e i).mpr (.inr rfl),hx,op_spec.mpr rfl⟩,op_spec.mpr rfl⟩
  obtain ⟨g,hg,m⟩ := graph_of (IsOP i) (by iu884_formula) ht
    (fun _ _ _ _ l r => (op_spec.mp l).trans (op_spec.mp r).symm)
  obtain ⟨c,hc⟩ := separation y (fun z => ∃ t, t ∈ₘ b ∧ edge g t z) (by iu884_formula)
  have im : Image g b c := by
    intro j
    rw [hc]
    exact and_iff_right_of_imp fun ⟨_,_,t⟩ => (hg.val t).2
  apply (ih _ (prod_spec _ _)).cup (k.image hg im)
  intro t
  constructor
  · intro l
    obtain ⟨j,x,hj,hx,q⟩ := (v _).mp l
    rcases (e _).mp hj with r|rfl
    · exact .inl ((prod_spec _ _ _).mpr ⟨j,x,r,hx,q⟩)
    · exact .inr ((im _).mpr ⟨x,hx,(m _ _).mpr ⟨hx,q⟩⟩)
  · rintro (l|l)
    · obtain ⟨j,x,hj,hx,q⟩ := (prod_spec _ _ _).mp l
      exact (v _).mpr ⟨j,x,(e _).mpr (.inl hj),hx,q⟩
    exact ((hc _).mp l).1

def Dedekind (a : M) := ∀ f, MapOn f a a →
  (∀ i j k, edge f i k → edge f j k → i = j) → ∀ y, y ∈ₘ a → ∃ x, edge f x y

theorem KFin.dedekind (h : KFin a) : Dedekind a := by
  refine kfin_ind h Dedekind (by iu884_formula)
    (fun _ _ _ y hy => (zero y hy).elim) ?_
  intro s i u _ _ e ih
  by_cases hi : i ∈ₘ s
  · have eq : u = s := ZF.ext fun j => (e j).trans
      (or_iff_left_of_imp fun l => l.symm ▸ hi)
    exact eq.symm ▸ ih
  intro f hf inj y hy
  obtain ⟨z,hz⟩ := hf.2.1 _ ((e _).mpr (.inr rfl))
  let R := fun p q => (edge f p q ∧ ¬q = i) ∨ (edge f p i ∧ q = z)
  have ht (p : M) (hp : p ∈ₘ s) : ∃ q, q ∈ₘ s ∧ R p q := by
    obtain ⟨q,hq⟩ := hf.2.1 p ((e _).mpr (.inl hp))
    rcases (e q).mp (hf.val hq).2 with t|rfl
    · exact ⟨q,t,.inl ⟨hq,fun l => hi (l ▸ t)⟩⟩
    exact ⟨z,((e z).mp (hf.val hz).2).resolve_right
      (fun l => hi (inj _ _ _ hq (l ▸ hz) ▸ hp)),.inr ⟨hq,rfl⟩⟩
  have hu (p : M) (_ : p ∈ₘ s) (x y : M) (t : R p x) (r : R p y) : x = y := by
    rcases t with ⟨l,m⟩|⟨l,m⟩ <;> rcases r with ⟨g,v⟩|⟨g,v⟩
    · exact hf.2.2 _ _ _ l g
    · exact (m (hf.2.2 _ _ _ l g)).elim
    · exact (v (hf.2.2 _ _ _ g l)).elim
    · exact m.trans v.symm
  obtain ⟨g,hg,w⟩ := graph_of R (by iu884_formula) ht hu
  have ig (p q r : M) (k : edge g p r) (l : edge g q r) : p = q := by
    obtain ⟨p',m⟩ := (w _ _).mp k
    obtain ⟨q',v⟩ := (w _ _).mp l
    rcases m with ⟨t,_⟩|⟨t,rfl⟩ <;> rcases v with ⟨j,_⟩|⟨j,u⟩
    · exact inj _ _ _ t j
    · exact (hi (inj _ _ _ (u ▸ t) hz ▸ p')).elim
    · exact (hi (inj _ _ _ j hz ▸ q')).elim
    · exact inj _ _ _ t j
  by_cases yz : y = z
  · exact ⟨i,yz.symm ▸ hz⟩
  rcases (e y).mp hy with t|rfl
  · obtain ⟨p,hp⟩ := ih g hg ig y t
    exact ⟨p,(((w _ _).mp hp).2.resolve_right fun e => yz e.2).1⟩
  have z' := ((e z).mp (hf.val hz).2).resolve_right (Ne.symm yz)
  obtain ⟨p,hp⟩ := ih g hg ig z z'
  obtain ⟨p',m⟩ := (w _ _).mp hp
  exact ⟨p,(m.resolve_left fun t => hi (inj _ _ _ t.1 hz ▸ p')).1⟩
end InvariantsUniversality.Internal884

/-! ## Cover -/

namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {U V W S n A : M}

theorem num_lt {i j : ℕ} (h : i < j) : (num i : M) ∈ₘ num j := by
  induction j with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ j ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with k|k
    · exact (mem_succ _ _).mpr (.inl (ih k))
    · exact (mem_succ _ _).mpr (.inr (congrArg num k))

theorem num_ne {i j : ℕ} (h : i < j) : (num i : M) ≠ num j :=
  fun e => mem_irrefl _ (e ▸ (num_lt (M:=M) h : (num i : M) ∈ₘ num j) : (num j : M) ∈ₘ num j)

theorem unit_left (A : M) : Embeds (prod (num 1) A) A := by
  have ht (p : M) (hp : p ∈ₘ prod (num 1) A) : ∃ y, y ∈ₘ A ∧ IsOP ∅ₘ y p := by
    obtain ⟨x,y,hx,hy,rfl⟩ := prod_elim hp
    have k : x = ∅ₘ := ((mem_succ ∅ₘ _).mp hx).resolve_left (zero x)
    subst x
    exact ⟨y,hy,op_spec.mpr rfl⟩
  obtain ⟨g,hg,w⟩ := graph_of (fun p y => IsOP ∅ₘ y p) (by iu884_formula) ht
    (fun _ _ _ _ h k => (op_inj ((op_spec.mp h).symm.trans (op_spec.mp k))).2)
  exact ⟨g,hg,fun _ _ _ h k => (op_spec.mp ((w _ _).mp h).2).trans
    (op_spec.mp ((w _ _).mp k).2).symm⟩

/-- Pigeonhole with no external cardinal comparison: assign the earliest
covering tag. A three-set cover of cost at most 1/4 each would map
four copies injectively into themselves, missing the last copy. -/
theorem three_quarters (ka : KFin A) (ne : ∃ y, y ∈ₘ A)
    (u : Embeds (prod (num 4) U) A) (v : Embeds (prod (num 4) V) A)
    (w : Embeds (prod (num 4) W) A)
    (cover : ∀ y, y ∈ₘ A → y ∈ₘ U ∨ y ∈ₘ V ∨ y ∈ₘ W) : False := by
  obtain ⟨f,hf,if'⟩ := u
  obtain ⟨g,hg,ig⟩ := v
  obtain ⟨k,hk,ik⟩ := w
  let a : M := num 0
  let b : M := num 1
  let c : M := num 2
  let Z := prod (num 4) A
  let L := fun p i t => (i = a ∧ edge f p t) ∨
    (i = b ∧ ¬ (∃ y, edge f p y) ∧ edge g p t) ∨
    (i = c ∧ ¬ (∃ y, edge f p y) ∧ ¬ (∃ y, edge g p y) ∧ edge k p t)
  let R := fun p q => ∃ i t, IsOP i t q ∧ L p i t
  have ht (p : M) (hp : p ∈ₘ Z) : ∃ q, q ∈ₘ Z ∧ R p q := by
    by_cases e : ∃ y, edge f p y
    · obtain ⟨y,hy⟩ := e
      exact ⟨op a y,op_mem.mpr ⟨num_lt (by decide : 0 < 4),(hf.val hy).2⟩,a,y,
        op_spec.mpr rfl,.inl ⟨rfl,hy⟩⟩
    by_cases l : ∃ y, edge g p y
    · obtain ⟨y,hy⟩ := l
      exact ⟨op b y,op_mem.mpr ⟨num_lt (by decide : 1 < 4),(hg.val hy).2⟩,b,y,
        op_spec.mpr rfl,.inr (.inl ⟨rfl,e,hy⟩)⟩
    obtain ⟨j,x,hj,hx,rfl⟩ := prod_elim hp
    have z := ((cover x hx).resolve_left fun m =>
      e (hf.2.1 _ (op_mem.mpr ⟨hj,m⟩))).resolve_left fun m =>
        l (hg.2.1 _ (op_mem.mpr ⟨hj,m⟩))
    obtain ⟨y,hy⟩ := hk.2.1 _ (op_mem.mpr ⟨hj,z⟩)
    exact ⟨op c y,op_mem.mpr ⟨num_lt (by decide : 2 < 4),(hk.val hy).2⟩,c,y,
      op_spec.mpr rfl,.inr (.inr ⟨rfl,e,l,hy⟩)⟩
  have hu (p : M) (_ : p ∈ₘ Z) (x y : M) (r : R p x) (s : R p y) : x = y := by
    obtain ⟨i,t,r,l⟩ := r
    obtain ⟨j,z,s,m⟩ := s
    rw [op_spec.mp r,op_spec.mp s]
    rcases l with ⟨rfl,h⟩|⟨rfl,h,e⟩|⟨rfl,h,e,o⟩ <;>
      rcases m with ⟨rfl,h'⟩|⟨rfl,h',e'⟩|⟨rfl,h',e',o'⟩
    · rw [hf.2.2 _ _ _ h h']
    · exact (h' ⟨_,h⟩).elim
    · exact (h' ⟨_,h⟩).elim
    · exact (h ⟨_,h'⟩).elim
    · rw [hg.2.2 _ _ _ e e']
    · exact (e' ⟨_,e⟩).elim
    · exact (h ⟨_,h'⟩).elim
    · exact (e ⟨_,e'⟩).elim
    · rw [hk.2.2 _ _ _ o o']
  obtain ⟨r,hr,eq⟩ := graph_of R (by iu884_formula) ht hu
  have inj (p q z : M) (e : edge r p z) (l : edge r q z) : p = q := by
    obtain ⟨i,t,m,h⟩ := ((eq _ _).mp e).2
    obtain ⟨j,y,n,k'⟩ := ((eq _ _).mp l).2
    obtain ⟨rfl,rfl⟩ := op_inj ((op_spec.mp m).symm.trans (op_spec.mp n))
    have ab : a ≠ b := num_ne (by decide : 0 < 1)
    have ac : a ≠ c := num_ne (by decide : 0 < 2)
    have bc : b ≠ c := num_ne (by decide : 1 < 2)
    rcases h with ⟨s,u⟩|⟨s,_,u⟩|⟨s,_,_,u⟩ <;>
      rcases k' with ⟨t,v⟩|⟨t,_,v⟩|⟨t,_,_,v⟩
    · exact if' _ _ _ u v
    · exact (ab (s.symm.trans t)).elim
    · exact (ac (s.symm.trans t)).elim
    · exact (ab (t.symm.trans s)).elim
    · exact ig _ _ _ u v
    · exact (bc (s.symm.trans t)).elim
    · exact (ac (t.symm.trans s)).elim
    · exact (bc (t.symm.trans s)).elim
    · exact ik _ _ _ u v
  obtain ⟨x,hx⟩ := ne
  have fin := (k_nat _ (num_nat 4)).product ka
  obtain ⟨p,hp⟩ := fin.dedekind r hr inj (op (num 3) x)
    (op_mem.mpr ⟨num_lt (by decide : 3 < 4),hx⟩)
  obtain ⟨j,y,q,t⟩ := ((eq _ _).mp hp).2
  obtain ⟨e,_⟩ := op_inj (op_spec.mp q)
  rcases t with ⟨h,_⟩|⟨h,_⟩|⟨h,_⟩
  · exact num_ne (by decide : 0 < 3) (e.trans h).symm
  · exact num_ne (by decide : 1 < 3) (e.trans h).symm
  · exact num_ne (by decide : 2 < 3) (e.trans h).symm

def Forced (n x U : M) := ∀ y, Tape y → Agree n x y → y ∈ₘ U

theorem cylinder_cost (hn : n ∈ₘ ωₘ) (h : OpenBound ωₘ U (num 1) (num 4)) :
    ∃ D, Embeds (prod (num 4) D) (power n) ∧
      ∀ x, x ∈ₘ power n → Forced n x U → x ∈ₘ D := by
  obtain ⟨D,s,t⟩ := sep (power n) (fun x => Forced n x U) (by iu884_formula)
  obtain ⟨g,hg⟩ := identity n
  refine ⟨D,Embeds.trans (h n D (nat_sub _ hn) ⟨n,g,hn,hg⟩ s ?_) (unit_left _),
    fun x hx => (t x hx).mpr⟩
  rintro x hx ⟨r,hr,e⟩
  apply (t _ (s _ hr)).mp hr x hx
  intro i hi
  rw [e,and_iff_left hi]

theorem no_cheap_cover (h : Bank S (num 4)) : CheapCoverImpossible S := by
  intro U V W hu hv hw
  obtain ⟨u,k⟩ := (h _).mp hu
  obtain ⟨v,l⟩ := (h _).mp hv
  obtain ⟨w,m⟩ := (h _).mp hw
  by_contra ha
  obtain ⟨n,hn,t⟩ := finite_subcover u v w (fun x hx =>
    Classical.byContradiction fun z => ha ⟨x,hx,fun e => z (.inl e),
      fun e => z (.inr (.inl e)),fun e => z (.inr (.inr e))⟩)
  obtain ⟨_,e,p⟩ := cylinder_cost hn k
  obtain ⟨_,f,q⟩ := cylinder_cost hn l
  obtain ⟨_,g,r⟩ := cylinder_cost hn m
  apply three_quarters (k_nat n hn).power ⟨∅ₘ,power_spec.mpr (empty_sub _)⟩ e f g
  intro x hx
  exact (t x (sub_trans (power_spec.mp hx) (nat_sub n hn))).imp (p x hx)
    (Or.imp (q x hx) (r x hx))

end InvariantsUniversality.Internal884

/-! ## Tail -/

/-! Internal heavy-prefix argument. Only one large closed continuity
piece is used for the limit. A positive class is upgraded using cuts
at *every internal* denominator. No countably complete ambient measure,
choice of external representatives, or external limits enter this step. -/
namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {U V W S K n i b h E C : M}

def Bit (h i z : M) := ∃ y, edge h z y ∧ i ∈ₘ y
def Match (h n i b z : M) :=
  ∀ j, j ∈ₘ i → ¬j ∈ₘ n → (Bit h j z ↔ j ∈ₘ b)
def Eventual (h b z : M) :=
  ∃ n, n ∈ₘ ωₘ ∧ ∀ j, j ∈ₘ ωₘ → ¬j ∈ₘ n → (Bit h j z ↔ j ∈ₘ b)
def ClassEvent (h E b z : M) := z ∈ₘ E ∧ Eventual h b z
def SameSuffix (h n z w : M) :=
  ∀ j, j ∈ₘ ωₘ → ¬j ∈ₘ n → (Bit h j z ↔ Bit h j w)
def Heavy (S : M) (P : M → Prop) := Thin S (fun x => ¬P x)

/-- Pointwise continuity on K in the actual prefix topology. -/
def ContinuousBits (h K : M) := ∀ x, x ∈ₘ K → ∀ i, i ∈ₘ ωₘ →
  ∃ m, m ∈ₘ ωₘ ∧ ∀ y, y ∈ₘ K → Agree m x y → (Bit h i x ↔ Bit h i y)

theorem closed_test (cl : PrefixClosed (fun x => x ∈ₘ K)) (ct : ContinuousBits h K)
    (o : OpenBits ωₘ U) (hi : i ∈ₘ ωₘ) :
    PrefixClosed (fun x => x ∈ₘ K ∧ ¬x ∈ₘ U ∧ Match h n i b x) := by
  intro x hx p
  by_cases k : x ∈ₘ K
  · by_cases u : x ∈ₘ U
    · obtain ⟨j,hj,r⟩ := o.prefix u
      exact ⟨j,hj,fun y hy e w => w.2.1 (r y hy e)⟩
    have e : ¬Match h n i b x := fun w => p ⟨k,u,w⟩
    unfold Match at e
    obtain ⟨j,t⟩ := not_forall.mp e
    have hj : j ∈ₘ i := Classical.byContradiction fun l => t fun q => (l q).elim
    obtain ⟨m,hm,r⟩ := ct x k j (nat_sub _ hi j hj)
    refine ⟨m,hm,?_⟩
    rintro y _ a ⟨l,_,s⟩
    exact t fun v q => (r _ l a).trans (s _ v q)
  obtain ⟨m,hm,r⟩ := cl x hx k
  exact ⟨m,hm,fun _ l a w => r _ l a w.1⟩

end InvariantsUniversality.Internal884

/-! ## Limit -/

/-! Uniform approximation by finite windows on a large closed set. -/
namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {k S T n h E b K U i j : M}

theorem sub_emb {a b : M} (s : Sub a b) : Embeds a b := by
  obtain ⟨f,m,v⟩ := graph_of (a:=a) (b:=b) (fun x y => x = y)
    (by iu884_formula) (fun x hx => ⟨x,s x hx,rfl⟩)
    (fun _ _ _ _ l r => l.symm.trans r)
  exact ⟨f,m,fun _ _ _ x y => ((v _ _).mp x).2.trans ((v _ _).mp y).2.symm⟩

theorem budget_mono (s : Bank S k) (t : Bank T n) (l : Sub n k) : Sub S T := by
  intro u hu
  obtain ⟨o,g⟩ := (s _).mp hu
  exact (t u).mpr ⟨o,fun a d e v p q =>
    ((sub_emb l).mul (self_emb d)).trans (g a d e v p q)⟩

theorem Thin.weaken {P : M → Prop} (h : Thin S P) (s : Sub S T) : Thin T P := by
  obtain ⟨u,k,m⟩ := h
  exact ⟨u,s u k,m⟩

theorem prefix_open (P : M → Prop) (d : FO (fun e : Unit → M => ¬P (e ())))
    (cl : PrefixClosed P) : ∃ U, OpenBits ωₘ U ∧ ∀ x, Tape x → (x ∈ₘ U ↔ ¬ P x) := by
  obtain ⟨A,hA,l⟩ := sep (power ωₘ) (fun x => ¬P x) d
  refine ⟨A,⟨hA,?_⟩,fun _ hx => l _ (power_spec.mpr hx)⟩
  intro x hx
  obtain ⟨m,hm,t⟩ := cl x (power_spec.mp (hA _ hx)) ((l _ (hA _ hx)).mp hx)
  obtain ⟨g,hg⟩ := identity m
  refine ⟨m,cap x m,nat_sub _ hm,⟨m,g,hm,hg⟩,mem_cap x m,?_⟩
  intro y hy e
  refine (l _ (power_spec.mpr hy)).mpr (t y hy ?_)
  intro j hj
  have q := (mem_cap x m j).symm.trans (e j)
  rwa [and_iff_left hj,and_iff_left hj] at q

theorem cylinder_closed {B D : M} (hb : Sub B ωₘ) (f : FiniteM B) :
    PrefixClosed (Cyl B D) := by
  obtain ⟨m,hm,r⟩ := bounded_bits f hb
  intro x _ l
  refine ⟨m,hm,?_⟩
  rintro y _ e ⟨z,hz,k⟩
  apply l
  refine ⟨z,hz,?_⟩
  intro i
  rw [k]
  exact and_congr_left fun hi => (e _ (r _ hi)).symm

def FullSuffix (K h n b x : M) :=
  x ∈ₘ K ∧ ∀ j, j ∈ₘ ωₘ → ¬j ∈ₘ n → (Bit h j x ↔ j ∈ₘ b)

theorem suffix_closed (cl : PrefixClosed (fun x => x ∈ₘ K)) (ct : ContinuousBits h K) :
    PrefixClosed (FullSuffix K h n b) := by
  intro x hx p
  by_cases l : x ∈ₘ K
  · have w : ¬∀ j, j ∈ₘ ωₘ → ¬ j ∈ₘ n → (Bit h j x ↔ j ∈ₘ b) := fun t => p ⟨l,t⟩
    obtain ⟨j,r⟩ := not_forall.mp w
    have hj : j ∈ₘ ωₘ := Classical.byContradiction fun k => r fun e => (k e).elim
    obtain ⟨m,hm,k⟩ := ct _ l _ hj
    exact ⟨m,hm,fun y _ e t => r fun d u => (k _ t.1 e).trans (t.2 j d u)⟩
  obtain ⟨m,hm,k⟩ := cl _ hx l
  exact ⟨m,hm,fun y hy e t => k _ hy e t.1⟩

/-- Internal continuity from above for the concrete tail cylinders: a
finite input test disjoint from the intersection already misses one stage. -/
theorem finite_stage {B D : M} (hb : Sub B ωₘ) (f : FiniteM B)
    (cl : PrefixClosed (fun x => x ∈ₘ K)) (ct : ContinuousBits h K)
    (miss : ∀ x, Tape x → Cyl B D x → ¬FullSuffix K h n b x) :
    ∃ i, i ∈ₘ ωₘ ∧ ∀ x, Tape x → Cyl B D x → ¬(x ∈ₘ K ∧ Match h n i b x) := by
  let Q := fun i x => Cyl B D x ∧ x ∈ₘ K ∧ Match h n i b x
  obtain ⟨R,e⟩ := separation (prod ωₘ (power ωₘ))
    (fun z => ∃ i x, IsOP i x z ∧ Q i x) (by iu884_formula)
  have a (i x : M) (hi : i ∈ₘ ωₘ) (hx : Tape x) : edge R i x ↔ Q i x := by
    rw [edge_iff,e,and_iff_right (op_mem.mpr ⟨hi,power_spec.mpr hx⟩)]
    constructor
    · rintro ⟨l,y,r,q⟩
      obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp r)
      exact q
    · exact fun q => ⟨_,_,op_spec.mpr rfl,q⟩
  have d : Decreases R := by
    intro i j x hi hj s p
    have hx := power_spec.mp (op_mem.mp (((e _).mp (edge_iff.mp p)).1)).2
    obtain ⟨y,z,t⟩ := (a _ _ hj hx).mp p
    exact (a _ _ hi hx).mpr ⟨y,z,fun r hr => t _ (s _ hr)⟩
  have c (i : M) (hi : i ∈ₘ ωₘ) : PrefixClosed (edge R i) := by
    intro x hx l
    by_cases t : Cyl B D x
    · have o : OpenBits ωₘ (∅ₘ : M) := ⟨empty_sub _,fun z hz => (zero z hz).elim⟩
      obtain ⟨m,hm,r⟩ := closed_test (n:=n) (b:=b) cl ct o hi x hx
        (fun p => l ((a _ _ hi hx).mpr ⟨t,p.1,p.2.2⟩))
      refine ⟨m,hm,fun y hy u k => ?_⟩
      obtain ⟨_,t',w⟩ := (a i y hi hy).mp k
      exact r y hy u ⟨t',zero _,w⟩
    obtain ⟨m,hm,r⟩ := cylinder_closed (D:=D) hb f x hx t
    exact ⟨m,hm,fun y hy u k => r y hy u ((a i y hi hy).mp k).1⟩
  by_contra bad
  have ne (i : M) (hi : i ∈ₘ ωₘ) : ∃ x, Tape x ∧ edge R i x := by
    by_contra p
    exact bad ⟨i,hi,fun x hx t l => p ⟨x,hx,(a i x hi hx).mpr ⟨t,l⟩⟩⟩
  obtain ⟨x,hx,t⟩ := nested_intersection R d ne c
  have z := (a _ _ zero_nat hx).mp (t _ zero_nat)
  exact miss x hx z.1 ⟨z.2.1,fun j hj =>
    ((a _ _ (next_nat hj) hx).mp (t _ (next_nat hj))).2.2 _ (successor_mem j)⟩

theorem limit_budget (s : Bank S k)
    (cl : PrefixClosed (fun x => x ∈ₘ K)) (ct : ContinuousBits h K)
    (m : ∀ i, i ∈ₘ ωₘ → Heavy S (fun x => x ∈ₘ K ∧ Match h n i b x)) :
    Heavy S (FullSuffix K h n b) := by
  obtain ⟨U,o,e⟩ := prefix_open (FullSuffix K h n b) (by iu884_formula) (suffix_closed cl ct)
  refine ⟨U,(s _).mpr ⟨o,?_⟩,fun x hx => (e _ hx).mpr⟩
  intro B D hb f a w
  obtain ⟨i,hi,t⟩ := finite_stage hb f cl ct fun x hx v => (e _ hx).mp (w x hx v)
  obtain ⟨V,hv,p⟩ := m i hi
  exact ((s _).mp hv).2 B D hb f a (fun x hx v => p x hx (t x hx v))

/-- A large closed piece of a class at one budget for each denominator.
This is the intermediate conclusion whose upgrade uses overlaps. -/
theorem unique_class_limit {h E : M}
    (cuts : ∀ k, k ∈ₘ ωₘ → Sub (num 4) k → ∀ S, Bank S k →
      ∃ b, Tape b ∧ Heavy S (ClassEvent h E b)) :
    ∃ b U, Tape b ∧ Sub U (power ωₘ) ∧ FairAE ωₘ (fun z => z ∈ₘ U) ∧
      ∀ z, z ∈ₘ U → ClassEvent h E b z := by
  obtain ⟨S,s⟩ := bank_exists (M:=M) (num 4)
  obtain ⟨b,hb,V,v,k⟩ := cuts _ (num_nat 4) (sub_self _) S s
  obtain ⟨U,u,t⟩ := sep (power ωₘ) (ClassEvent h E b) (by iu884_formula)
  refine ⟨b,U,hb,u,?_,fun z hz => (t z (u z hz)).mp hz⟩
  intro l hl
  obtain ⟨m,hm,ml,mc⟩ := common_bound hl (num_nat 4)
  obtain ⟨T,r⟩ := bank_exists m
  obtain ⟨c,hc,W,w,p⟩ := cuts m hm mc T r
  obtain ⟨x,hx,e,q,_⟩ := no_cheap_cover s V W V v (budget_mono r s mc W w) v
  have m₁ : ClassEvent h E b x := Classical.byContradiction fun a => e (k _ hx a)
  have m₂ : ClassEvent h E c x := Classical.byContradiction fun a => q (p _ hx a)
  obtain ⟨i,hi,a⟩ := m₁.2
  obtain ⟨j,hj,d⟩ := m₂.2
  obtain ⟨n,hn,l₁,l₂⟩ := common_bound hi hj
  have cb : Tail c b n := fun z hz o =>
    (d z hz (fun g => o (l₂ _ g))).symm.trans (a z hz (fun g => o (l₁ _ g)))
  have bound := ((r W).mp w).2
  refine ⟨W,((r W).mp w).1,?_,fun B D hb' f a' w' =>
    ((sub_emb ml).mul (self_emb D)).trans (bound B D hb' f a' w')⟩
  intro z hz fz
  apply p _ hz
  rintro ⟨l',i',hi',e'⟩
  obtain ⟨o,ho,oi,on'⟩ := common_bound hi' hn
  exact fz ((t _ (power_spec.mpr hz)).mpr ⟨l',o,ho,fun j hj v' =>
    (e' j hj (fun g => v' (oi _ g))).trans (cb j hj (fun g => v' (on' _ g)))⟩)

end InvariantsUniversality.Internal884

/-! ## Window -/

/-! A finite output window suffices at each stage. This argument does not
require a tail bound for arbitrary events or even for an infinite suffix. -/
namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {k S T n h E b K U i j : M}

def Window (h n i z w : M) :=
  ∀ t, t ∈ₘ i → ¬t ∈ₘ n → (Bit h t z ↔ Bit h t w)
def OnWindow (K h n i : M) (P : M → Prop) :=
  ∀ z w, z ∈ₘ K → w ∈ₘ K → Window h n i z w → P z → P w

def WindowBound (K h n S : M) :=
  ∀ i C, i ∈ₘ ωₘ → Sub C (power ωₘ) → OnWindow K h n i (fun z => z ∈ₘ C) →
    Thin S (fun z => z ∈ₘ K ∧ z ∈ₘ C) ∨ Heavy S (fun z => z ∈ₘ K ∧ z ∈ₘ C)

theorem WindowBound.formula (t : WindowBound K h n S) (kt : Sub K (power ωₘ))
    (hi : i ∈ₘ ωₘ) (P : M → Prop) (p : FO (fun e : Unit → M => P (e ())))
    (d : OnWindow K h n i P) :
    Thin S (fun z => z ∈ₘ K ∧ P z) ∨ Heavy S (fun z => z ∈ₘ K ∧ P z) := by
  obtain ⟨C,l,w⟩ := sep (power ωₘ) P p
  have e (z : M) (hz : z ∈ₘ K) := w z (kt _ hz)
  have q := t i C hi l fun z y hz hy a c =>
    (e _ hy).mpr (d _ _ hz hy a ((e _ hz).mp c))
  have r (z : M) : z ∈ₘ K ∧ z ∈ₘ C ↔ z ∈ₘ K ∧ P z := and_congr_right (e z)
  exact q.imp (fun u => u.mono fun z _ => (r z).mpr)
    (fun u => Thin.mono u fun z _ => mt (r z).mp)

theorem large_meet (nc : CheapCoverImpossible S) {P Q A : M → Prop}
    (hp : Heavy S P) (hq : Heavy S Q) (d : Thin S A ∨ Heavy S A)
    (v : ∀ x, P x → Q x → A x) : Heavy S A := by
  obtain ⟨U,u,l⟩ := hp
  obtain ⟨V,r,m⟩ := hq
  apply d.resolve_left
  rintro ⟨W,w,k⟩
  obtain ⟨x,t,a,b,c⟩ := nc U V W u r w
  exact c (k x t (v x (Classical.byContradiction fun p => a (l _ t p))
    (Classical.byContradiction fun q => b (m _ t q))))

theorem majority_windows (nc : CheapCoverImpossible S) (kt : Sub K (power ωₘ))
    (big : Heavy S (fun z => z ∈ₘ K)) (d : WindowBound K h n S) :
    ∃ b, Tape b ∧ ∀ i, i ∈ₘ ωₘ → Heavy S (fun x => x ∈ₘ K ∧ Match h n i b x) := by
  obtain ⟨b,hb,w⟩ := sep ωₘ (fun i => Heavy S (fun z => z ∈ₘ K ∧ Bit h i z))
    (by iu884_formula)
  have bit (i : M) (hi : i ∈ₘ ωₘ) : Heavy S
      (fun z => ¬i ∈ₘ n → (Bit h i z ↔ i ∈ₘ b)) := by
    by_cases t : i ∈ₘ n
    · exact Thin.mono big fun _ _ l _ => l fun a => (a t).elim
    have q := d.formula kt (next_nat hi) (Bit h i) (by iu884_formula)
      (fun _ _ _ _ he => (he i (successor_mem i) t).mp)
    rw [w i hi]
    by_cases p : Heavy S (fun z => z ∈ₘ K ∧ Bit h i z)
    · exact Thin.mono p fun _ _ l m => l fun _ => iff_of_true m.2 p
    have q' := d.formula kt (next_nat hi) (fun z => ¬Bit h i z) (by iu884_formula)
      (fun _ _ _ _ he => mt (he i (successor_mem i) t).mpr)
    have r := large_meet nc big (Q:=fun z => ¬(z ∈ₘ K ∧ Bit h i z))
      (Thin.mono (q.resolve_right p) fun _ _ m => Classical.byContradiction m)
      q' (fun _ a u => ⟨a,fun v => u ⟨a,v⟩⟩)
    exact Thin.mono r fun _ _ l m => l fun _ => iff_of_false m.2 p
  refine ⟨b,hb,omega_induction (fun i => Heavy S (fun x => x ∈ₘ K ∧ Match h n i b x))
    (by iu884_formula) ?_ ?_⟩
  · exact Thin.mono big fun _ _ l m => l ⟨m,fun j hj => (zero j hj).elim⟩
  intro i hi ih
  have q := d.formula kt (next_nat hi) (Match h n (succ i) b) (by iu884_formula)
    (fun _ _ _ _ he hx j hj u => (he j hj u).symm.trans (hx j hj u))
  apply large_meet nc ih (bit i hi) q
  intro z m p
  refine ⟨m.1,?_⟩
  intro j hj
  rcases (mem_succ _ _).mp hj with v|rfl
  · exact m.2 _ v
  · exact p

theorem window_to_mass (s : Bank S k) (l : Sub (num 4) k)
    (kt : Sub K (power ωₘ)) (ke : Sub K E) (cl : PrefixClosed (fun x => x ∈ₘ K))
    (ct : ContinuousBits h K) (big : Heavy S (fun z => z ∈ₘ K))
    (hn : n ∈ₘ ωₘ) (d : WindowBound K h n S) :
    ∃ b, Tape b ∧ Heavy S (ClassEvent h E b) := by
  obtain ⟨T,r⟩ := bank_exists (M:=M) (num 4)
  have st := budget_mono s r l
  have nc : CheapCoverImpossible S := fun u v w a b c =>
    no_cheap_cover r _ _ _ (st u a) (st v b) (st w c)
  obtain ⟨b,hb,f⟩ := majority_windows nc kt big d
  have q := limit_budget s cl ct f
  exact ⟨b,hb,Thin.mono q fun z _ p t => p ⟨ke z t.1,n,hn,t.2⟩⟩

/-- Explicit outstanding analytic input for the suffix consumer. -/
def ClosedWindows (h E : M) :=
  ∀ k, k ∈ₘ ωₘ → Sub (num 4) k → ∀ S, Bank S k →
    ∃ K n, Sub K (power ωₘ) ∧ Sub K E ∧ PrefixClosed (fun x => x ∈ₘ K) ∧
      ContinuousBits h K ∧ Heavy S (fun z => z ∈ₘ K) ∧ n ∈ₘ ωₘ ∧ WindowBound K h n S

theorem one_internal_class (d : ClosedWindows h E) :
    ∃ b U, Tape b ∧ Sub U (power ωₘ) ∧ FairAE ωₘ (fun z => z ∈ₘ U) ∧
      ∀ z, z ∈ₘ U → ClassEvent h E b z := by
  apply unique_class_limit
  intro k hk l S s
  obtain ⟨_,_,kt,ke,cl,ct,big,hn,v⟩ := d k hk l S s
  exact window_to_mass s l kt ke cl ct big hn v

theorem consume_lift {I a F f codes : M} (hf : Bijection f (prod I ωₘ) ωₘ)
    (hc : Readout h codes)
    (hl : ∀ z y, z ∈ₘ E → edge h z y → SelectRelation I a F f z y)
    (d : ClosedWindows h E) : ConstantLaw I a F := by
  obtain ⟨b,V,hb,_,fv,r⟩ := one_internal_class d
  obtain ⟨q,hq⟩ := eclass_exists b
  apply from_packed hf (q:=q) ⟨b,hb,hq⟩ fv
  intro z hz e
  obtain ⟨ez,i,hi,t⟩ := r z e
  obtain ⟨y,hy⟩ := hc.1.2.1 z (power_spec.mpr hz)
  apply lift_class hl hq hb ez hy
  refine ⟨i,hi,?_⟩
  intro j hj w
  have b' : j ∈ₘ y ↔ Bit h j z := by
    refine ⟨fun l => ⟨y,hy,l⟩,?_⟩
    rintro ⟨p,k,l⟩
    exact hc.1.2.2 _ _ _ k hy ▸ l
  exact b'.trans (t j hj w)
end InvariantsUniversality.Internal884

/-! ## Uniform -/


/-! Moving to a common finite cylinder on a large closed continuity piece.
Every finite tuple of output bits depends on one internal input prefix.
Likewise a locally bounded suffix threshold has an internal uniform bound. -/
namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {K h E i j n m A R S U : M}

theorem uniform_finite_prefix (kt : Sub K (power ωₘ))
    (cl : PrefixClosed (fun x => x ∈ₘ K))
    (ct : ContinuousBits h K) {i : M} (hi : i ∈ₘ ωₘ) :
    ∃ m, m ∈ₘ ωₘ ∧ ∀ x y, x ∈ₘ K → y ∈ₘ K → Agree m x y → (Bit h i x ↔ Bit h i y) := by
  let bad := fun l x => x ∈ₘ K ∧ ∃ y, y ∈ₘ K ∧ Agree l x y ∧ ¬ (Bit h i x ↔ Bit h i y)
  obtain ⟨D,d⟩ := separation (prod ωₘ K)
    (fun z => ∃ n x, IsOP n x z ∧ bad n x) (by iu884_formula)
  have e (m x : M) : edge D m x ↔ m ∈ₘ ωₘ ∧ bad m x := by
    rw [edge_iff,d,op_mem]
    constructor
    · rintro ⟨⟨t,_⟩,l,y,a,b⟩
      obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp a)
      exact ⟨t,b⟩
    · exact fun p => ⟨⟨p.1,p.2.1⟩,_,_,op_spec.mpr rfl,p.2⟩
  have de : Decreases D := by
    intro u v x hu _ s r
    obtain ⟨_,l,y,a,b,c⟩ := (e _ _).mp r
    exact (e _ _).mpr ⟨hu,l,y,a,b.mono s,c⟩
  by_contra p
  have ne (m : M) (hm : m ∈ₘ ωₘ) : ∃ x, Tape x ∧ edge D m x := by
    by_contra q
    apply p
    refine ⟨m,hm,fun x y hx hy a => ?_⟩
    exact Classical.byContradiction fun r => q ⟨x,power_spec.mp (kt _ hx),
      (e _ _).mpr ⟨hm,hx,y,hy,a,r⟩⟩
  obtain ⟨z,hz,v⟩ := cluster_point D de ne
  have zK : z ∈ₘ K := by
    by_contra u
    obtain ⟨m,hm,w⟩ := cl z hz u
    obtain ⟨y,hy,k,l⟩ := v m hm m hm
    exact w _ hy l ((e _ _).mp k).2.1
  obtain ⟨m,hm,a⟩ := ct z zK i hi
  obtain ⟨x,_,r,l⟩ := v m hm m hm
  obtain ⟨_,xK,y,yK,t,f⟩ := (e _ _).mp r
  exact f ((a _ xK l).symm.trans (a _ yK (l.trans t)))

theorem finite_read (kt : Sub K (power ωₘ)) (cl : PrefixClosed (fun x => x ∈ₘ K))
    (ct : ContinuousBits h K) :
    ∀ i, i ∈ₘ ωₘ → ∃ m, m ∈ₘ ωₘ ∧ ∀ x y, x ∈ₘ K → y ∈ₘ K → Agree m x y →
      ∀ t, t ∈ₘ i → (Bit h t x ↔ Bit h t y) := by
  refine omega_induction (fun i => ∃ m, m ∈ₘ ωₘ ∧ ∀ x y, x ∈ₘ K → y ∈ₘ K → Agree m x y →
      ∀ t, t ∈ₘ i → (Bit h t x ↔ Bit h t y))
    (by iu884_formula) ⟨∅ₘ,zero_nat,fun _ _ _ _ _ t l => (zero t l).elim⟩ ?_
  rintro i hi ⟨m,hm,v⟩
  obtain ⟨j,hj,r⟩ := uniform_finite_prefix kt cl ct hi
  obtain ⟨l,hl,ml,jl⟩ := common_bound hm hj
  refine ⟨l,hl,?_⟩
  intro x y hx hy e t u
  rcases (mem_succ _ _).mp u with s|rfl
  · exact v _ _ hx hy (e.mono ml) _ s
  · exact r _ _ hx hy (e.mono jl)

/-- R lists the actual directed generator edges on the packed tapes.
Local bounds are obtained on a continuity piece for the mismatch cutoff.
No choice of an external sequence of cutoffs is used. -/
def LocalBound (K h R : M) :=
  ∀ x, x ∈ₘ K → ∃ m n, m ∈ₘ ωₘ ∧ n ∈ₘ ωₘ ∧
  ∀ z y, z ∈ₘ K → y ∈ₘ K → Agree m x z → edge R z y → SameSuffix h n z y

theorem uniform_suffix (kt : Sub K (power ωₘ)) (cl : PrefixClosed (fun x => x ∈ₘ K))
    (q : LocalBound K h R) :
    ∃ n, n ∈ₘ ωₘ ∧ ∀ x y, x ∈ₘ K → y ∈ₘ K → edge R x y → SameSuffix h n x y := by
  let bad := fun n x => ∃ y, y ∈ₘ K ∧ edge R x y ∧ ¬SameSuffix h n x y
  obtain ⟨D,d⟩ := separation (prod ωₘ K)
    (fun z => ∃ n x, IsOP n x z ∧ bad n x) (by iu884_formula)
  have e (m x : M) : edge D m x ↔ m ∈ₘ ωₘ ∧ x ∈ₘ K ∧ bad m x := by
    rw [edge_iff,d,op_mem]
    constructor
    · rintro ⟨⟨t,l⟩,i,y,a,b⟩
      obtain ⟨rfl,rfl⟩ := op_inj (op_spec.mp a)
      exact ⟨t,l,b⟩
    · exact fun p => ⟨⟨p.1,p.2.1⟩,_,_,op_spec.mpr rfl,p.2.2⟩
  have de : Decreases D := by
    intro u v x hu _ s r
    obtain ⟨_,l,y,a,b,c⟩ := (e _ _).mp r
    exact (e _ _).mpr ⟨hu,l,y,a,b,fun m => c fun j hj t => m j hj (fun z => t (s j z))⟩
  by_contra p
  have ne (m : M) (hm : m ∈ₘ ωₘ) : ∃ x, Tape x ∧ edge D m x := by
    by_contra t
    apply p
    refine ⟨m,hm,fun x y hx hy a => ?_⟩
    exact Classical.byContradiction fun r => t ⟨x,power_spec.mp (kt _ hx),
      (e _ _).mpr ⟨hm,hx,y,hy,a,r⟩⟩
  obtain ⟨z,hz,v⟩ := cluster_point D de ne
  have zK : z ∈ₘ K := by
    by_contra u
    obtain ⟨m,hm,w⟩ := cl z hz u
    obtain ⟨y,hy,k,l⟩ := v m hm m hm
    exact w _ hy l ((e _ _).mp k).2.1
  obtain ⟨m,n,hm,hn,a⟩ := q z zK
  obtain ⟨x,_,r,l⟩ := v m hm n hn
  obtain ⟨_,xK,y,yK,t,f⟩ := (e _ _).mp r
  exact f (a x y xK yK l t)

/-- The finite-coordinate permutation used when a letter sends the
old window B to J. In general these windows differ. -/
theorem finite_word_permutation {f B : M} (hf : Bijection f ωₘ ωₘ)
    (hb : Sub B ωₘ) (l : FiniteM B) :
    ∃ J r, Sub J ωₘ ∧ FiniteM J ∧ Bijection r (power J) (power B) ∧
      ∀ x y, Pull f y x → edge r (cap y J) (cap x B) := by
  obtain ⟨J,hj,w⟩ := hf.inj.image hb
  obtain ⟨g,hg,v⟩ := hf.inj.patterns hb w
  obtain ⟨r,hr,e⟩ := hg.inv
  refine ⟨J,r,hj,FiniteM.image hf.inj hb w l,hr,?_⟩
  intro x y q
  rw [e,v]
  refine ⟨fun i hi => ((mem_cap _ _ _).mp hi).2,?_⟩
  intro j
  rw [mem_cap]
  constructor
  · rintro ⟨hy,k⟩
    obtain ⟨i,hi,t⟩ := (w j).mp k
    exact ⟨i,(mem_cap _ _ _).mpr ⟨(hf.inj.read_pull q t).mpr hy,hi⟩,t⟩
  rintro ⟨i,hi,t⟩
  obtain ⟨xi,bi⟩ := (mem_cap _ _ _).mp hi
  exact ⟨(hf.inj.read_pull q t).mp xi,(w j).mpr ⟨i,bi,t⟩⟩
end InvariantsUniversality.Internal884

/-! ## Transitions -/

/-! The transition from internal finite tests to completed events.
The numerical requirement is stated on finite collections of bit
patterns. The hypotheses in this file are obligations, not results. -/
namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {K h E i j n m A R S U D k : M}

theorem cyl_iff {x : M} : Cyl n D x ↔ cap x n ∈ₘ D := by
  constructor
  · rintro ⟨r,hr,t⟩
    have e : r = cap x n := ZF.ext fun l => (t l).trans (mem_cap _ _ _).symm
    exact e ▸ hr
  · exact fun e => ⟨_,e,mem_cap _ _⟩

theorem cyl_same {x y : M} (e : Agree n x y) : Cyl n D x ↔ Cyl n D y := by
  have c : cap x n = cap y n := ZF.ext fun l => (mem_cap _ _ _).trans
    ((and_congr_left fun hl => e _ hl).trans (mem_cap _ _ _).symm)
  rw [cyl_iff,c,cyl_iff]

theorem cylinder_on_closed_set (kt : Sub K (power ωₘ))
    (cl : PrefixClosed (fun x => x ∈ₘ K)) (ct : ContinuousBits h K)
    (hi : i ∈ₘ ωₘ) (p : OnWindow K h n i (fun z => z ∈ₘ A)) :
    ∃ m D, m ∈ₘ ωₘ ∧ Sub D (power m) ∧ ∀ z, z ∈ₘ K → (Cyl m D z ↔ z ∈ₘ A) := by
  obtain ⟨l,hl,v⟩ := finite_read kt cl ct i hi
  obtain ⟨T,t,c⟩ := sep (power l)
    (fun r => ∃ y, y ∈ₘ K ∧ y ∈ₘ A ∧ Restricts y l r) (by iu884_formula)
  refine ⟨l,T,hl,t,?_⟩
  intro z hz
  constructor
  · rintro ⟨r,hr,e⟩
    obtain ⟨y,hy,m,k⟩ := (c _ (t _ hr)).mp hr
    have a : Agree l y z := by
      intro j hj
      have q := (k j).symm.trans (e j)
      rwa [and_iff_left hj,and_iff_left hj] at q
    exact p y z hy hz (fun j hj _ => v y z hy hz a j hj) m
  · intro m
    apply cyl_iff.mpr
    exact (c _ (power_spec.mpr (fun j hj => ((mem_cap z l j).mp hj).2))).mpr
      ⟨z,hz,m,mem_cap z l⟩

/-- No finite subcylinder of the complement of the indicated closed
set can exceed the given fraction. -/
def BoundedTests (k : M) (P : M → Prop) := ∀ B L, Sub B ωₘ → FiniteM B →
  Sub L (power B) → (∀ x, Tape x → Cyl B L x → ¬P x) → WeightLE B L (num 1) k

theorem bounded_to_heavy (s : Bank S k) (P : M → Prop)
    (p : FO (fun e : Unit → M => ¬P (e ()))) (cl : PrefixClosed P)
    (a : BoundedTests k P) : Heavy S P := by
  obtain ⟨U,o,t⟩ := prefix_open P p cl
  exact ⟨U,(s _).mpr ⟨o,fun B L b v w g =>
    a B L b v w (fun x hx r => (t x hx).mp (g x hx r))⟩,
    fun _ hx => (t _ hx).mpr⟩

theorem clopen_trace (cl : PrefixClosed (fun x => x ∈ₘ K))
    (hn : n ∈ₘ ωₘ) (P : M → Prop)
    (e : ∀ x y, Agree n x y → (P x ↔ P y)) :
    PrefixClosed (fun x => x ∈ₘ K ∧ P x) := by
  intro x hx l
  by_cases u : x ∈ₘ K
  · exact ⟨n,hn,fun y _ a w => l ⟨u,(e x y a).mpr w.2⟩⟩
  obtain ⟨m,hm,t⟩ := cl x hx u
  exact ⟨m,hm,fun _ hy a w => t _ hy a w.1⟩

/-- Outstanding numerical comparison. All tested masses are finite
pattern counts. K is where the approximation and all agreements hold.
R is the union of the directed generator graphs. -/
def FiniteComparison (K R k : M) :=
  ∀ m D, m ∈ₘ ωₘ → Sub D (power m) →
    (∀ x y, x ∈ₘ K → y ∈ₘ K → edge R x y → (Cyl m D x ↔ Cyl m D y)) →
      BoundedTests k (fun x => x ∈ₘ K ∧ Cyl m D x) ∨
      BoundedTests k (fun x => x ∈ₘ K ∧ ¬Cyl m D x)

theorem finite_to_windows (s : Bank S k) (kt : Sub K (power ωₘ))
    (cl : PrefixClosed (fun x => x ∈ₘ K)) (ct : ContinuousBits h K)
    (g : FiniteComparison K R k)
    (q : ∀ x y, x ∈ₘ K → y ∈ₘ K → edge R x y → SameSuffix h n x y) :
    WindowBound K h n S := by
  intro i C hi _ t
  obtain ⟨m,D,hm,u,e⟩ := cylinder_on_closed_set kt cl ct hi t
  have inv (x y : M) (hx : x ∈ₘ K) (hy : y ∈ₘ K) (r : edge R x y) :
      Cyl m D x ↔ Cyl m D y := by
    have a : Window h n i x y := fun j hj => q x y hx hy r _ (nat_sub _ hi _ hj)
    rw [e x hx,e y hy]
    exact ⟨t _ _ hx hy a,t _ _ hy hx (fun _ hj p => (a _ hj p).symm)⟩
  rcases g _ _ hm u inv with l|l
  · have w := bounded_to_heavy s (fun x => x ∈ₘ K ∧ Cyl m D x) (by iu884_formula)
      (clopen_trace cl hm _ (fun _ _ a => cyl_same a)) l
    exact .inr (Thin.mono w fun z _ f m => f ⟨m.1,(e z m.1).mp m.2⟩)
  · have w := bounded_to_heavy s (fun x => x ∈ₘ K ∧ ¬Cyl m D x) (by iu884_formula)
      (clopen_trace cl hm _ (fun _ _ a => not_congr (cyl_same a))) l
    exact .inl (Thin.mono w fun z _ f m => m.2 ((e z f.1).mpr f.2))

/-- Remaining data per internal denominator. The finite comparison and
large-piece regularity have to hold on the same K. -/
def Approximation (h E : M) :=
  ∀ k, k ∈ₘ ωₘ → Sub (num 4) k → ∀ S, Bank S k →
    ∃ K R, Sub K (power ωₘ) ∧ Sub K E ∧ PrefixClosed (fun x => x ∈ₘ K) ∧
      ContinuousBits h K ∧ Heavy S (fun x => x ∈ₘ K) ∧ LocalBound K h R ∧
      FiniteComparison K R k

theorem approximation_to_windows (a : Approximation h E) : ClosedWindows h E := by
  intro k hk l S s
  obtain ⟨K,R,kt,ke,cl,ct,big,p,r⟩ := a k hk l S s
  obtain ⟨n,hn,t⟩ := uniform_suffix kt cl p
  exact ⟨K,n,kt,ke,cl,ct,big,hn,finite_to_windows s kt cl ct r t⟩

/-- Required bridge on this same model, never an axiom of the model. -/
def EnergyRegularity (M : Type u) [lang.Structure M] [ZF M] : Prop :=
  AD M → ∀ I a F f h codes E : M,
    Initial I → TapeList I a → ArbitraryMap I F → Bijection f (prod I ωₘ) ωₘ →
    Readout h codes → Sub E (power ωₘ) → FairAE ωₘ (fun z => z ∈ₘ E) →
    (∀ z y, z ∈ₘ E → edge h z y → SelectRelation I a F f z y) → Approximation h E

/-- Conditional consumer for §8.8.4. This is not a proof of Whole from ZF. -/
theorem reduction (M : Type u) [lang.Structure M] [ZF M]
    (sel : MeasureSelector M) (analytic : EnergyRegularity M) : Whole M := by
  intro ad I a F hi ha hF
  by_cases empty : I = ∅ₘ
  · subst I
    exact printed_empty_internal hF
  obtain ⟨f,hf⟩ := pack_nonempty hi empty
  obtain ⟨h,codes,E,hc,sub,e,k⟩ := sel ad I a F f hi ha hF hf.1 hf.2.1
    (selector_relation_total ha hF hf.inj)
  exact consume_lift hf hc k (approximation_to_windows
    (analytic ad I a F f h codes E hi ha hF hf hc sub e k))
end InvariantsUniversality.Internal884

/-! ## Cutoff -/

/-! The suffix threshold is an internal graph derived from the given
lift and finitely many degree-preserving moves. -/
namespace InvariantsUniversality.Internal884
open ZF
universe u
variable {M : Type u} [lang.Structure M] [ZF M]
variable {I a F f h codes E p R K L n : M}

def Moves (p R : M) := Graph p (num 64) (fun r => Bijection r ωₘ ωₘ) ∧
  ∀ z w, edge R z w ↔ Tape z ∧ Tape w ∧
    ∃ j r, j ∈ₘ num 64 ∧ edge p j r ∧ Pull r z w

/-- A property of joined degrees before applying any output map. -/
def PreservesDegrees (I a f R : M) :=
  ∀ z w x y, edge R z w → Decode I f z x → Decode I f w y →
    ∀ i, i ∈ₘ I → ∀ u v, LabelAt a x i u → LabelAt a y i v → u = v

theorem sample_preserved (s : PreservesDegrees I a f R)
    {z w x y d e : M} (r : edge R z w) (hx : Decode I f z x) (hy : Decode I f w y)
    (u : Sample I a x d) (v : Sample I a y e) : d = e := by
  have same (i : M) (hi : i ∈ₘ I) (b c : M) (l : edge d i b) (k : edge e i c) :
      b = c := by
    obtain ⟨t₁,r₁,x₁,y₁,h₁,h₂,h₃,h₄,h₅⟩ := u.2 i hi
    obtain ⟨t₂,r₂,x₂,y₂,k₁,k₂,k₃,k₄,k₅⟩ := v.2 i hi
    rw [u.1.2.2 i b y₁ l h₅,v.1.2.2 i c y₂ k k₅]
    exact s z w x y r hx hy i hi _ _ ⟨t₁,r₁,x₁,h₁,h₂,h₃,h₄⟩
      ⟨t₂,r₂,x₂,k₁,k₂,k₃,k₄⟩
  apply ZF.ext
  intro m
  constructor
  · intro t
    obtain ⟨i,b,hi,_,q⟩ := u.1.1 m t
    obtain ⟨c,k⟩ := v.1.2.1 i hi
    rw [op_spec.mp q,same i hi b c ⟨m,t,q⟩ k]
    exact edge_iff.mp k
  · intro t
    obtain ⟨i,c,hi,_,q⟩ := v.1.1 m t
    obtain ⟨b,k⟩ := u.1.2.1 i hi
    rw [op_spec.mp q,←same i hi b c k ⟨m,t,q⟩]
    exact edge_iff.mp k

theorem move_agreement (s : PreservesDegrees I a f R)
    (hF : ArbitraryMap I F) (hc : Readout h codes) (et : Sub E (power ωₘ))
    (hl : ∀ z y, z ∈ₘ E → edge h z y → SelectRelation I a F f z y)
    {z w : M} (hz : z ∈ₘ E) (hw : w ∈ₘ E) (r : edge R z w) :
    ∃ n, n ∈ₘ ωₘ ∧ SameSuffix h n z w := by
  obtain ⟨y,hy⟩ := hc.1.2.1 z (et _ hz)
  obtain ⟨t,ht⟩ := hc.1.2.1 w (et _ hw)
  have e : EZero y t := by
    apply lift_agreement hl hz hw hy ht
    rintro u v ⟨x,hx,d,hd,du⟩ ⟨x',hx',d',hd',dv⟩
    obtain rfl := sample_preserved s r hx hx' hd hd'
    exact hF.2.2 _ _ _ du dv
  obtain ⟨n,hn,k⟩ := e
  refine ⟨n,hn,?_⟩
  intro i hi l
  constructor
  · rintro ⟨p,u,q⟩
    exact ⟨t,ht,(k i hi l).mp (hc.1.2.2 _ _ _ u hy ▸ q)⟩
  · rintro ⟨p,u,q⟩
    exact ⟨y,hy,(k i hi l).mpr (hc.1.2.2 _ _ _ u ht ▸ q)⟩

def Settled (h E R x n : M) :=
  ∀ y, y ∈ₘ E → edge R x y → SameSuffix h n x y

theorem finite_threshold (m : Moves p R) (et : Sub E (power ωₘ))
    (t : ∀ z w, z ∈ₘ E → w ∈ₘ E → edge R z w → ∃ n, n ∈ₘ ωₘ ∧ SameSuffix h n z w)
    (x : M) (hx : x ∈ₘ E) : ∃ n, n ∈ₘ ωₘ ∧ Settled h E R x n := by
  let P := fun l n => ∀ j r y, j ∈ₘ l → edge p j r → y ∈ₘ E →
    Pull r x y → SameSuffix h n x y
  have a : ∀ l, l ∈ₘ ωₘ → ∃ n, n ∈ₘ ωₘ ∧ P l n := by
    refine omega_induction (fun l => ∃ n, n ∈ₘ ωₘ ∧ P l n)
      (by iu884_formula) ⟨∅ₘ,zero_nat,fun j _ _ k => (zero j k).elim⟩ ?_
    rintro i _ ⟨n,hn,u⟩
    by_cases e : ∃ r y, edge p i r ∧ y ∈ₘ E ∧ Pull r x y
    · obtain ⟨r,y,k,l,q⟩ := e
      have v : edge R x y := (m.2 _ _).mpr ⟨power_spec.mp (et _ hx),power_spec.mp (et _ l),
        i,r,(Graph.typed (B:=fun f => Bijection f ωₘ ωₘ) m.1 k).1,k,q⟩
      obtain ⟨j,hj,z⟩ := t x y hx l v
      obtain ⟨d,hd,nd,jd⟩ := common_bound hn hj
      refine ⟨d,hd,?_⟩
      intro j' r' y' a b c d' s hs f'
      rcases (mem_succ _ _).mp a with a|rfl
      · exact u _ _ _ a b c d' s hs (fun w => f' (nd _ w))
      obtain rfl := m.1.2.2 _ _ _ k b
      obtain rfl := q.unique d'
      exact z s hs (fun w => f' (jd _ w))
    refine ⟨n,hn,?_⟩
    intro j r y a b c d
    rcases (mem_succ _ _).mp a with a|rfl
    · exact u _ _ _ a b c d
    exact (e ⟨_,_,b,c,d⟩).elim
  obtain ⟨n,hn,u⟩ := a _ (num_nat 64)
  refine ⟨n,hn,?_⟩
  intro y hy r
  obtain ⟨_,_,_,_,k,l,q⟩ := (m.2 _ _).mp r
  exact u _ _ _ k l hy q

def FirstThreshold (h E R x n : M) := n ∈ₘ ωₘ ∧ Settled h E R x n ∧
  ∀ j, j ∈ₘ n → ¬Settled h E R x j

theorem threshold_graph (m : Moves p R) (s : PreservesDegrees I a f R)
    (hF : ArbitraryMap I F) (hc : Readout h codes) (et : Sub E (power ωₘ))
    (hl : ∀ z y, z ∈ₘ E → edge h z y → SelectRelation I a F f z y) :
    ∃ L, MapOn L E ωₘ ∧ ∀ x n, edge L x n ↔ x ∈ₘ E ∧ FirstThreshold h E R x n := by
  have total (x : M) (hx : x ∈ₘ E) : ∃ n, n ∈ₘ ωₘ ∧ FirstThreshold h E R x n := by
    obtain ⟨n,hn,v⟩ := finite_threshold m et (fun _ _ => move_agreement s hF hc et hl) _ hx
    obtain ⟨T,t⟩ := separation ωₘ (Settled h E R x) (by iu884_formula)
    have ne : T ≠ ∅ₘ := fun e => zero n (e ▸ ((t n).mpr ⟨hn,v⟩))
    obtain ⟨j,hj,w⟩ := foundation T ne
    obtain ⟨k,l⟩ := (t _).mp hj
    exact ⟨j,k,k,l,fun i hi e => w _ hi ((t _).mpr ⟨nat_sub j k i hi,e⟩)⟩
  apply graph_of _ (by iu884_formula) total
  intro x _ i j a b
  rcases nat_compare i a.1 j b.1 with k|k|k
  · exact (b.2.2 _ k a.2.1).elim
  · exact k
  · exact (a.2.2 _ k b.2.1).elim

def DiscreteOn (K L : M) :=
  ∀ x, x ∈ₘ K → ∀ n, edge L x n → ∃ m, m ∈ₘ ωₘ ∧
    ∀ z, z ∈ₘ K → Agree m x z → edge L z n

theorem cutoff_continuity (ke : Sub K E) (l : MapOn L E ωₘ)
    (e : ∀ x n, edge L x n ↔ x ∈ₘ E ∧ FirstThreshold h E R x n)
    (ct : DiscreteOn K L) : LocalBound K h R := by
  intro x hx
  obtain ⟨n,hn⟩ := l.2.1 _ (ke _ hx)
  obtain ⟨m,hm,q⟩ := ct x hx n hn
  exact ⟨m,n,hm,(l.val hn).2,fun z y hz hy a r =>
    ((e _ _).mp (q z hz a)).2.2.1 _ (ke y hy) r⟩

end InvariantsUniversality.Internal884

/-! ## Checkpoint -/

/-! Exact boundary of the checked results. Nothing in this file asserts
the existence of a model, the missing column comparison, the regularity
theorem or the selector. All three obligations are explicit. -/
namespace InvariantsUniversality.Internal884
open ZF
universe u

/-- Required internal quantitative consequence of the signed column
construction. The witness is a family of sixty-four actual permutations
of the model's omega. The final implication is a finite test comparison
after discarding an open set of cost at most 1/d. -/
def ColumnComparison (M : Type u) [lang.Structure M] [ZF M] : Prop :=
  ∀ I a f : M, Initial I → TapeList I a → Bijection f (prod I ωₘ) ωₘ →
  ∃ p R, Moves p R ∧ PreservesDegrees I a f R ∧
    ∀ k, k ∈ₘ ωₘ → Sub (num 4) k →
      ∃ d, d ∈ₘ ωₘ ∧ Sub k d ∧
      ∀ K, Sub K (power ωₘ) → PrefixClosed (fun x => x ∈ₘ K) →
        OuterAbove ωₘ (fun z => ¬z ∈ₘ K) (num 1) d → FiniteComparison K R k

/-- The only remaining continuity requirement here concerns the selected
tape bits and the integer-valued threshold on the same conull domain. -/
def PieceRegularity (M : Type u) [lang.Structure M] [ZF M] : Prop :=
  AD M → ∀ h codes E R L : M, Readout h codes → Sub E (power ωₘ) →
    FairAE ωₘ (fun z => z ∈ₘ E) → MapOn L E ωₘ →
    (∀ x n, edge L x n ↔ x ∈ₘ E ∧ FirstThreshold h E R x n) →
    ∀ d, d ∈ₘ ωₘ → ∃ K, Sub K E ∧ PrefixClosed (fun x => x ∈ₘ K) ∧
      ContinuousBits h K ∧ DiscreteOn K L ∧
      OuterAbove ωₘ (fun z => ¬z ∈ₘ K) (num 1) d

theorem assemble_estimates (M : Type u) [lang.Structure M] [ZF M]
    (gap : ColumnComparison M) (regular : PieceRegularity M) :
    EnergyRegularity M := by
  intro ad I a F f h codes E hi ha hF hf hc et he hl
  obtain ⟨p,R,m,s,t⟩ := gap I a f hi ha hf
  obtain ⟨L,l,w⟩ := threshold_graph m s hF hc et hl
  intro k hk four S bank
  obtain ⟨d,hd,kd,bound⟩ := t k hk four
  obtain ⟨K,ke,cl,ct,u,v⟩ := regular ad h codes E R L hc et he l w d hd
  have kt := sub_trans ke et
  obtain ⟨T,r⟩ := bank_exists d
  exact ⟨K,R,kt,ke,cl,ct,((thin_iff r _).mpr v).weaken (budget_mono r bank kd),
    cutoff_continuity ke l w u,bound K kt cl v⟩

/-- A conditional reduction only. Whole M itself has no selector,
regularity, energy or other theorem-shaped argument. -/
theorem internal_consumer_8_8_4 (M : Type u) [lang.Structure M] [ZF M]
    (sel : MeasureSelector M) (gap : ColumnComparison M) (regular : PieceRegularity M) :
    AD M → ∀ I a F : M, Initial I → TapeList I a → ArbitraryMap I F →
      ∃ q E, Target q ∧ Sub E (power (prod I ωₘ)) ∧
        FairAE (prod I ωₘ) (fun z => z ∈ₘ E) ∧
        ∀ z, z ∈ₘ E → Value I a F z q :=
  reduction M sel (assemble_estimates M gap regular)

end InvariantsUniversality.Internal884

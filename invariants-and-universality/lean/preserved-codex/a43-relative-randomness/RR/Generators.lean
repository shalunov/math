import RR.Common
import RR.Compiler
open MeasureTheory Set
open scoped Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.ClassHitTests (rawXor rawXor_translate_cont)
open InvariantsUniversality.InvariantChoice.FiniteHead
open InvariantsUniversality.InvariantChoice.FiniteSlices
namespace RR.Generators

/-- Code a copy of the complement of the column a. -/
def expand (a n : ℕ) :=
  Nat.pair (if n.unpair.1 < a then n.unpair.1 else n.unpair.1 + 1) n.unpair.2
def shrink (a n : ℕ) :=
  Nat.pair (if n.unpair.1 < a then n.unpair.1 else n.unpair.1 - 1) n.unpair.2

theorem skip (a n : ℕ) : (expand a n).unpair.1 ≠ a := by
  simp only [expand,Nat.unpair_pair]
  split <;> omega

theorem shrink_expand (a n : ℕ) : shrink a (expand a n) = n := by
  simp only [expand,shrink,Nat.unpair_pair]
  conv_rhs => rw [← Nat.pair_unpair n]
  congr 1
  split_ifs <;> omega

theorem expand_shrink {a n : ℕ} (h : n.unpair.1 ≠ a) : expand a (shrink a n) = n := by
  simp only [expand,shrink,Nat.unpair_pair]
  conv_rhs => rw [← Nat.pair_unpair n]
  congr 1
  split_ifs <;> omega

def shift (a b n : ℕ) :=
  if n.unpair.1 = a then expand b n.unpair.2 else Nat.pair b (shrink a n)

theorem undo (a b n : ℕ) : shift b a (shift a b n) = n := by
  by_cases h : n.unpair.1 = a
  · simp only [shift,h,ite_true,skip,ite_false,shrink_expand]
    rw [← h,Nat.pair_unpair]
  simp [shift,h,expand_shrink h]

theorem up {a b n : ℕ} (ha : 3 ≤ a) (hb : 3 ≤ b) (h : n.unpair.1 ≠ a) :
    n < shift a b n ∧ (shift a b n).unpair.1 = b := by
  rw [shift,ite_eq_right h,Nat.unpair_pair]
  refine ⟨?_,rfl⟩
  conv_lhs => rw [← expand_shrink h]
  generalize shrink a n = m
  unfold expand
  split
  · rw [Nat.pair_unpair]
    have := Nat.add_le_pair b m
    omega
  rename_i z
  have q := Nat.max_sq_add_min_le_pair m.unpair.1 m.unpair.2
  rw [Nat.pair_unpair] at q
  have w : 3 ≤ max m.unpair.1 m.unpair.2 :=
    ha.trans ((le_of_not_gt z).trans (le_max_left _ _))
  have v : max m.unpair.1 m.unpair.2 + 2 ≤ m := by
    rw [sq] at q
    have := Nat.mul_le_mul_right (max m.unpair.1 m.unpair.2) w
    omega
  have y : max (m.unpair.1 + 1) m.unpair.2 + 1 ≤ max b m := by omega
  exact (Nat.pair_lt_max_add_one_sq _ _).trans_le
    ((Nat.pow_le_pow_left y 2).trans ((Nat.le_add_right _ _).trans (Nat.max_sq_add_min_le_pair _ _)))

theorem shift_pr (a b : ℕ) : Primrec (shift a b) := by
  have l : Primrec (fun n : ℕ => n.unpair.1) := Primrec.fst.comp Primrec.unpair
  have r : Primrec (fun n : ℕ => n.unpair.2) := Primrec.snd.comp Primrec.unpair
  have x : Primrec (expand b) :=
    Primrec₂.natPair.comp (Primrec.ite (Primrec.nat_lt.comp l (.const b)) l
      (Primrec.nat_add.comp l (.const 1))) r
  have y : Primrec (shrink a) :=
    Primrec₂.natPair.comp (Primrec.ite (Primrec.nat_lt.comp l (.const a)) l
      (Primrec.nat_sub.comp l (.const 1))) r
  exact Primrec.ite (Primrec.eq.comp l (.const a)) (x.comp r)
    (Primrec₂.natPair.comp (.const b) y)

def recode (p : ℕ → ℕ) (x : Tape) : Tape := fun k => x (p k)
theorem meas (p : ℕ → ℕ) : Measurable (recode p) :=
  Measurable.of_eval fun i => measurable_pi_apply (p i)
theorem preserves (p q : ℕ → ℕ) (h : ∀ n, q (p n) = n) :
    MeasurePreserving (recode p) fairHaar fairHaar := by
  refine ⟨meas p,?_⟩
  apply finite_flip_probability_eq_fairHaar
  intro g _
  have e : rawXor g ∘ recode p = recode p ∘ rawXor (recode q g) := by
    funext x i
    simp [rawXor,recode,h]
  have v : fairHaar.map (rawXor (recode q g)) = fairHaar :=
    InvariantsUniversality.JPCube.fairHaar_translate _
  rw [Measure.map_map (rawXor_translate_cont _).measurable (meas p),e,
    ← Measure.map_map (meas p) (rawXor_translate_cont _).measurable,v]

theorem le {p : ℕ → ℕ} (h : Primrec p) (x : Tape) : ActualTuringLe (recode p x) x := by
  have z : ActualTotalRecursiveIn (tapeOracle x) (tapeNat x) := ActualTuringLe.refl _
  exact z.comp (Compiler.prim h _)

theorem same {p q : ℕ → ℕ} (u : Primrec p) (v : Primrec q) (h : ∀ n, p (q n) = n)
    (x : Tape) : actualDegree x = actualDegree (recode p x) := by
  refine (actualDegree_eq_iff _ _).mpr ⟨?_,le u x⟩
  have e : recode q (recode p x) = x := funext fun i => congrArg x (h i)
  have k := le v (recode p x)
  rwa [e] at k

end RR.Generators

namespace RR.Generators

abbrev Letter (n : ℕ) := Fin n × Bool
def inv {n : ℕ} (s : Letter n) : Letter n := (s.1,!s.2)
def col {n : ℕ} (s : Letter n) := 3 + 2*s.1.val + s.2.toNat
theorem col_bound {n : ℕ} (s : Letter n) : 3 ≤ col s := by unfold col; omega
theorem col_inj {n : ℕ} : Function.Injective (@col n) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ e
  cases x <;> cases y <;> simp [col] at e ⊢ <;> omega
theorem inv_inv {n : ℕ} (s : Letter n) : inv (inv s) = s := by simp [inv]

variable {n : ℕ}
def roll (s : Letter n) : ℕ → ℕ := shift (col (inv s)) (col s)
def index (side : Bool) (s : Letter n) (k : ℕ) :=
  if side then Nat.pair k.unpair.1 (roll s k.unpair.2)
  else Nat.pair (roll s k.unpair.1) k.unpair.2
def action (side : Bool) (s : Letter n) : Tape → Tape := recode (index side s)

theorem index_inv (side : Bool) (s : Letter n) (k : ℕ) :
    index side (inv s) (index side s k) = k := by
  cases side <;> simp [index,roll,inv_inv,undo]
theorem index_pr (side : Bool) (s : Letter n) : Primrec (index side s) := by
  have l := Primrec.fst.comp Primrec.unpair
  have r := Primrec.snd.comp Primrec.unpair
  have v : Primrec (roll s) := shift_pr _ _
  cases side
  · exact Primrec₂.natPair.comp (v.comp l) r
  exact Primrec₂.natPair.comp l (v.comp r)
theorem action_inv (side : Bool) (s : Letter n) (x : Tape) :
    action side (inv s) (action side s x) = x := by
  funext i
  exact congrArg x (by simpa only [inv_inv] using index_inv side (inv s) i)
theorem action_degree (side : Bool) (s : Letter n) (x : Tape) :
    actualDegree x = actualDegree (action side s x) :=
  same (index_pr side s) (index_pr side (inv s)) (by simpa only [inv_inv] using index_inv side (inv s)) x
theorem action_preserving (side : Bool) (s : Letter n) :
    MeasurePreserving (action side s) fairHaar fairHaar :=
  preserves _ _ (index_inv side s)
theorem action_comm {m : ℕ} (s : Letter n) (i : Letter m) (x : Tape) :
    action false s (action true i x) = action true i (action false s x) := by
  funext k
  simp [action,recode,index]

def make (n m : ℕ) (d : n*2 = 2^18) (e : m*2 = 2^36) :
    Prune.Shifts (Letter n) (Letter m) where
  P := action false
  R := action true
  back := fun s => action false (inv s)
  undo := fun i => action true (inv i)
  invP := action_inv false
  invR := action_inv true
  comm := action_comm
  p := action_preserving false
  r := action_preserving true
  b := fun s => action_preserving false (inv s)
  t := fun i => action_preserving true (inv i)
  sameP := action_degree false
  sameR := action_degree true
  sameT := fun i => action_degree true (inv i)
  d := by simpa only [Letter,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using d
  e := by simpa only [Letter,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using e

def shifts := make (2^17) (2^35) (by norm_num) (by norm_num)

end RR.Generators

import CohenWords.Rule
open Set MeasureTheory
open scoped ENNReal Classical
open InvariantsUniversality.JPCube (fairHaar)
open InvariantsUniversality.Chapter8.RawBudgetGame (Tape Word tapePrefix prefix_length rawCylinder)
open InvariantsUniversality.Chapter8.MissingMass (join split_join)
open InvariantsUniversality.Chapter8.DegreeObstructions
open InvariantsUniversality.Chapter8.YuRawCone8114
open InvariantsUniversality.Chapter8.YuRawCone8114.Numerical
open InvariantsUniversality.InvariantChoice.FiniteSlices
open InvariantsUniversality.InvariantChoice.RelativeRandomness
open InvariantsUniversality.CompactIncompatibility.TreeLower.OracleArithmetic
open RR.Enum
open Filter
noncomputable section
namespace CohenWords
local notation "R" => ActualTotalRecursiveIn
local notation "D" => ActualDegrees
local notation "δ" => actualDegree
local infixl:65 " ⊔ₜ " => fun x y => join (x,y)
local infix:50 " ≤ₜ " => ActualTuringLe
set_option maxHeartbeats 550000
set_option maxRecDepth 4400
variable {A B G Z V S W T X Y : Tape}

open Letter

/-- The local clauses involve only the two assertions from Theorem 3.1,
at the relevant strict prefixes. A solitary fair step needs neither clause. -/
def LocalClauses (A : Tape) : List Letter → Prop
  | [] => True
  | C::w => CatFull A w ∧ LocalClauses A w
  | [L] => True
  | L::j::w => MixFull A w ∧ LocalClauses A (j::w)

def Parsed (A : Tape) (w : List Letter) (xs : List Tape) :=
  Path (δ A) (δ (bank A xs)) (cuts A w xs) ∧
    (w.head? = some L → Has (δ A) (δ (bank A xs)))

theorem parsed_cat {w : List Letter}
    (h : Full w (Parsed A w)) (f : CatFull A w) (alt : alternating (C::w)) :
    Full (C::w) (Parsed A (C::w)) := by
  apply ((h.inter (sized w)).inter f).mono
  rintro xs ⟨⟨⟨p,k⟩,u⟩,g⟩
  have y : bank A xs = A ∨ Has (δ A) (δ (bank A xs)) := by
    cases w with
    | nil => rw [List.length_nil,List.length_eq_zero_iff] at u; subst xs; exact .inl rfl
    | cons j w =>
      cases j with
      | C => exact (alt.1 rfl).elim
      | L => exact .inr (k rfl)
  apply (g.and (category_strict _)).mono
  rintro t ⟨a,b⟩
  exact ⟨.more (fresh (bank_above _ _) b) (cat_step a b y) p,by simp⟩

theorem parsed_one (A : Tape) : Full [L] (Parsed A [L]) := by
  apply (martinLofRelative_conull A).mono
  intro t m
  exact ⟨.more (fresh (.refl A) (ml_strict m)) (fair_step (.refl A) m (.inl rfl)) .stop,
    fun _ => ⟨_,qualifies (.refl A) m⟩⟩

theorem parsed_fair {w : List Letter}
    (h : Full (C::w) (Parsed A (C::w))) (f : MixFull A w) :
    Full (L::C::w) (Parsed A (L::C::w)) := by
  simp only [Full] at h ⊢
  apply (h.inter f).mono
  rintro xs ⟨u,v⟩
  apply ((u.and v).and (category_strict _)).mono
  rintro g ⟨⟨p,q⟩,s⟩
  have b := bank_above A (g::xs)
  apply (q.and (martinLofRelative_conull (bank A (g::xs)))).mono
  rintro t ⟨z,m⟩
  have k := z _ (.refl _) (fun l => s ((below_r _ _).trans l))
  exact ⟨.more (fresh b (ml_strict m)) (fair_step b m (.inr k)) p.1,
    fun _ => ⟨_,qualifies b m⟩⟩

theorem parsed {w : List Letter} (a : alternating w) (h : LocalClauses A w) :
    Full w (Parsed A w) := by
  induction w with
  | nil => exact ⟨.stop,by simp⟩
  | cons i w ih =>
    cases i with
    | C =>
      have u : alternating w := by cases w with
        | nil => trivial
        | cons => exact a.2
      exact parsed_cat (ih u h.2) h.1 a
    | L =>
      cases w with
      | nil => exact parsed_one _
      | cons j w =>
        cases j with
        | L => exact (a.1 rfl).elim
        | C => exact parsed_fair (ih a.2 h.2) h.1

theorem letters (A : Tape) (w : List Letter) (xs : List Tape) (e : xs.length = w.length) :
    (cuts A w xs).map Prod.fst = w := by
  induction w generalizing xs with
  | nil => cases xs <;> simp [cuts]
  | cons i w ih =>
    cases xs with
    | nil => simp at e
    | cons x xs => simp [cuts,ih xs (Nat.succ.inj e)]

/-- Corollary 3.2 from the two local fullness statements, only at the
prefixes where they are used. There is one rule, with no word argument. -/
theorem decode_full (A : Tape) (w : List Letter) (a : alternating w)
    (h : LocalClauses A w) :
    Full w (fun xs =>
      decode (δ A) (δ (bank A xs)) = (cuts A w xs).reverse ∧
      (decode (δ A) (δ (bank A xs))).map Prod.fst = w.reverse) := by
  apply ((parsed a h).inter (sized w)).mono
  rintro xs ⟨p,e⟩
  rw [decode_eq p.1,List.map_reverse,letters A w xs e]
  exact ⟨rfl,rfl⟩

theorem decode_one (A : Tape) :
    ∀ᵐ t ∂fairHaar, decode (δ A) (δ (A ⊔ₜ t)) = [(L,δ A)] := by
  have h := parsed_one A
  simp only [Full,Sample] at h
  refine h.mono fun t g => ?_
  have u := decode_eq g.1
  simp only [bank,cuts,List.reverse_cons,List.reverse_nil,List.nil_append] at u
  exact u

end CohenWords
